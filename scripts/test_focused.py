"""Regression tests for the selection, proof boundaries and input classifications."""
import json
import re
import unittest
from unittest.mock import patch

import displays

import focused
import corrected


class FocusedReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = (focused.ROOT / "FocusedComparison.lean").read_text()
        cls.source = (focused.ROOT / "paper/current/UV.tex").read_bytes().decode()
        cls.groups, cls.selected = focused.entry_points(cls.index)
        cls.anchors = focused.claims.current_anchors(cls.source)
        cls.guide = (focused.ROOT / "docs/named-review.md").read_text()
        cls.named = json.loads((focused.ROOT / "verification-expanded.json").read_text())
        data = json.loads((focused.ROOT / "claims-expanded.json").read_text())
        cls.equations = {r["label"]: r for r in data["equation_checks"]}
        rows = json.loads((focused.ROOT / "verification-displays.json").read_text())["reviews"]
        cls.displays = {r["id"]: {**r, **rows.get(r["id"], {})} for r in displays.extract(cls.source)}

    def test_real_current_review(self):
        focused.check_guide(self.index, self.guide, self.source, self.groups, self.named)
        details, names = focused.compare(self.source, self.groups, self.selected,
                                         self.named, self.equations, self.displays)
        self.assertEqual(len(details), 39)
        self.assertLess(self.selected, names)

    def test_direct_reference_missing(self):
        equations = self.equations.copy()
        del equations["eq:dualrev-uvheat-ground"]
        with self.assertRaisesRegex(SystemExit, "missing mapping"):
            focused.compare(self.source, self.groups, self.selected, self.named,
                            equations, self.displays)

    def test_guide_links_must_match_the_index(self):
        for target, reason in [("paper/current/UV.tex", "statement link"),
                               ("FocusedComparison.lean", "type link")]:
            damaged = re.sub(re.escape(target) + r"#L\d+-L\d+", target + "#L1-L1", self.guide, 1)
            with self.subTest(target=target), self.assertRaisesRegex(SystemExit, reason):
                focused.check_guide(self.index, damaged, self.source, self.groups, self.named)

    def test_additional_checks_must_belong_to_the_right_result(self):
        damaged = self.index.replace("-- Step 3.", "-- Step 39.", 1)
        with self.assertRaisesRegex(SystemExit, "supplementary mapping"):
            focused.check_guide(damaged, self.guide, self.source, self.groups, self.named)

    def test_selection_cannot_move_to_an_easier_statement(self):
        alt = self.index.replace("prop:horizontal-magnetic-word-uv", "prop:visit-cycle-uv")
        with self.assertRaisesRegex(SystemExit, "changed selection"):
            focused.entry_points(alt)

    def test_type_checks_match_printed_names(self):
        with self.assertRaisesRegex(SystemExit, "printed types"):
            focused.entry_points(self.index.replace("#check ", "#check Other.", 1))

    def test_passages_end_with_their_own_proof(self):
        for k in self.groups:
            first, last, text = focused.passage(self.source, k, self.anchors[k][1])
            self.assertIn(self.anchors[k][1], text)
            self.assertTrue(first <= self.anchors[k][0] <= last)
            if k == "prop:ward-normal-graphs-uv":
                self.assertIn("eq:upgrade-paired-root-bound-uv", text)
                self.assertNotIn(r"\paragraph{Summing the charged circle", text)
            else:
                self.assertEqual(text.count(r"\begin{proof}"), 1)
                self.assertTrue(text.endswith(r"\end{proof}"))

    def test_source_edit_cannot_change_ranges(self):
        with self.assertRaisesRegex(SystemExit, "changed UV.tex"):
            focused.compare(self.source + "\n", {}, set(), {}, {}, {})

    def test_verified_requires_a_proof(self):
        for status, refs in [("partial", ["UV.x"]), ("verified", []),
                             ("disproved", ["UV.x"]), ("definition_or_hypothesis", [])]:
            with self.subTest(status=status), self.assertRaisesRegex(SystemExit, "missing proof"):
                focused.evidence("result", {"result": {"status": status, "lean": refs, "scope": "s"}})

    def test_input_cannot_be_counted_as_a_theorem(self):
        for key in focused.INPUTS:
            with self.subTest(key=key), self.assertRaisesRegex(SystemExit, "input classification"):
                focused.evidence(key, {key: {"status": "verified", "lean": ["UV.x"], "scope": "s"}})

    def test_verdict_evidence_stays_in_its_lean_project(self):
        rows = [
            {"kind": "definition", "status": "definition"},
            {"kind": "assumption", "status": "assumption"},
            {"kind": "lemma", "label": "open", "status": "partial", "lean": ["UV.step"]},
            {"kind": "lemma", "label": "proved", "status": "verified", "lean": ["UV.main"],
             "lean_projects": {"jordan": ["UV.other"]}},
            {"kind": "proposition", "label": "refuted", "status": "disproved",
             "lean": ["UV.main", "UV.witness"], "counterexample": "UV.witness"},
        ]
        self.assertEqual(focused.verdict_references(rows),
                         {"root": {"UV.main", "UV.witness"}, "jordan": {"UV.other"}})
        totals = focused.named_verdicts(rows)
        self.assertEqual((totals["total"], totals["verified"]), (3, 1))
        self.assertEqual(totals["disproved"], ["refuted"])
        self.assertEqual(totals["awaiting_verdict"], ["open"])

    def test_verdict_requires_a_witness_in_the_same_record(self):
        row = {"kind": "theorem", "status": "disproved", "label": "bad",
               "lean": ["UV.step"], "counterexample": "UV.witness"}
        other = {"kind": "theorem", "status": "verified", "label": "other",
                 "lean": ["UV.witness"]}
        with self.assertRaisesRegex(SystemExit, "missing counterexample"):
            focused.verdict_references([other, row])

    def test_reserved_root_cannot_be_a_companion(self):
        row = {"kind": "theorem", "status": "verified", "label": "bad",
               "lean": [], "lean_projects": {"root": ["UV.witness"]}}
        with self.assertRaisesRegex(SystemExit, "reserved project name"):
            focused.verdict_references([row])

    def test_no_proved_verdict_without_references(self):
        row = {"kind": "theorem", "status": "verified", "label": "bad", "lean": []}
        with self.assertRaisesRegex(SystemExit, "no evidence"):
            focused.verdict_references([row])

    @patch("focused.subprocess.run")
    def test_distinct_toolchains_do_not_share_imports(self, run):
        for project, root in [("root", focused.ROOT), ("jordan", focused.claims.PROJECT_DIRS["jordan"])]:
            with self.subTest(project=project):
                focused.check_compiled({"UV.onlyHere"}, project)
                call = run.call_args
                self.assertEqual(call.kwargs["cwd"], root)
                self.assertEqual(call.args[0][:3], ["lake", "env", "lean"])
                self.assertIn("UV.onlyHere", call.kwargs["input"])
                self.assertIn("some .thm", call.kwargs["input"])
                self.assertTrue(call.kwargs["check"])
        with self.assertRaisesRegex(SystemExit, "no theorem names"):
            focused.check_compiled(set(), "jordan")

    def test_references_are_lean_strings(self):
        program = focused.proof_check({'UV.x"\n#check False'})
        self.assertNotIn("\n#check False", program)
        self.assertIn("some .thm", program)


class FormulaReferenceTests(unittest.TestCase):
    def test_resolution_and_provenance(self):
        eq = {"label": "eq:x", "status": "verified", "lean": ["UV.F"], "proof_project": "jordan"}
        display = {"id": "unnumbered-005", "status": "partial", "lean": ["UV.G"]}
        extra = {"id": "unnumbered-006", "status": "verified", "lean": ["UV.F"], "project": "jordan"}
        catalogue = {"root": {"UV.G"}, "jordan": {"UV.F"}}
        mixed = {**display, "lean": ["UV.G", "UV.Definition"]}
        r, support = focused.formula_references([eq], [mixed, extra], catalogue)
        self.assertEqual(support, {"root": {"UV.Definition"}, "jordan": set()})
        self.assertEqual(r, {"root": {"UV.G"}, "jordan": {"UV.F"}})
        self.assertEqual(display["status"], "partial")
        for change in [{"lean": []}, {"lean": ["UV.Definition"]}, {"lean": ["UV.F", "UV.F"]}, {"project": "nonexistent"}]:
            with self.subTest(change=change), self.assertRaises(SystemExit):
                focused.formula_references([eq], [{**display, **change}], catalogue)
        with self.assertRaises(SystemExit):
            focused.formula_references([eq, eq], [], catalogue)


class CorrectedReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((focused.ROOT / "claims-expanded.json").read_text())
        cls.rows, cls.anchors = corrected.check(cls.data)
        cls.replacements = {k: (focused.ROOT / "paper/corrected" /
                               (spec["file"] + ".tex")).read_text().rstrip()
                            for k, spec in corrected.SPECS.items()}
        cls.new = {**cls.anchors, **{k: (1, v) for k, v in cls.replacements.items()}}

    def test_formula_qualifications(self):
        folder = focused.ROOT / "paper/corrected"
        raw = (folder / "transfer.tex").read_bytes()
        rough = self.replacements["cor:rough-curvature-uv"]
        equations = json.loads((focused.ROOT / "verification-equations.json").read_text())
        other = json.loads((focused.ROOT / "verification-displays.json").read_text())["reviews"]
        args = [self.anchors, raw, rough, equations, other]
        good = raw.decode() + rough
        self.assertIn("UV.VariationFinish.transfer_iff_corner",
                      corrected.check_qualifications(*args, good))
        for text in (rough, raw.decode(), good + good, good.replace("two-sided", "one-sided")):
            with self.subTest(text=text[:40]), self.assertRaises(SystemExit):
                corrected.check_qualifications(*args, text)
        with self.assertRaises(SystemExit):
            corrected.check_qualifications(self.anchors, raw + b" ", rough, equations, other)
        for key in corrected.QUALIFICATIONS:
            record = (equations if key.startswith("eq:") else other)[key]
            before = record.copy()
            for edit in ({"status": "verified"}, {"lean": []}):
                record.update(edit)
                with self.subTest(label=key, field=list(edit)), self.assertRaises(SystemExit):
                    corrected.check_qualifications(*args, good)
                record.update(before)

    def test_two_corrections_only(self):
        self.assertEqual(len(self.rows), 199)
        self.assertEqual(sum(r["status"] == "verified" for r in self.rows), 197)
        corrected.compare(self.anchors, self.replacements, self.new)
        with self.assertRaisesRegex(SystemExit, "two replacements"):
            corrected.compare(self.anchors, self.replacements, self.anchors)
        missing = dict(self.new)
        del missing[next(iter(missing))]
        with self.assertRaisesRegex(SystemExit, "label set"):
            corrected.compare(self.anchors, self.replacements, missing)
        for k in [next(k for k in self.new if k.startswith("eq:")), *self.replacements]:
            with self.subTest(label=k), self.assertRaises(SystemExit):
                corrected.compare(self.anchors, self.replacements, {**self.new, k: (1, "changed")})

    def test_digest_and_counterexample(self):
        for k in corrected.SPECS:
            with self.subTest(label=k), self.assertRaisesRegex(SystemExit, "changed correction"):
                corrected.check_text(k, (self.replacements[k] + " \n").encode())
            for changes in ({"status": "verified"}, {"counterexample": "UV.anyOtherProof"}):
                rows = [r if r["label"] != k else {**r, **changes} for r in self.data["claims"]]
                with self.subTest(key=k), self.assertRaisesRegex(SystemExit, "counterexample"):
                    corrected.verified_rows({"claims": rows}, self.anchors)

    def test_no_credit_for_open_or_unsupported_results(self):
        row = next(r for r in self.rows if r["status"] == "verified")
        for changes in ({"status": "partial"}, {"lean": [], "lean_projects": {}},
                        {"status": "assumption", "kind": "assumption"}):
            rows = [r if r is not row else {**r, **changes} for r in self.data["claims"]]
            with self.subTest(changed=list(changes)), self.assertRaises(SystemExit):
                corrected.verified_rows({"claims": rows}, self.anchors)



class DecemberEditionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import edition
        cls.ed = edition
        cls.base = edition.claims.current_anchors((edition.ROOT / "paper/current/UV.tex").read_text())
        cls.source = (edition.ROOT / edition.TEX).read_text()
        cls.anchors = edition.labeled(cls.base, cls.source)
        cls.notes = json.loads(edition.REVIEWS.read_text())

    def test_edits_are_local_and_exact(self):
        k = "eq:locking"
        original = self.anchors[k][1]
        wrong = original.replace(*reversed(self.ed.CHANGES[k]))
        self.assertNotEqual(original, wrong)
        with self.assertRaisesRegex(SystemExit, "unreviewed change at eq:locking"):
            self.ed.labeled(self.base, self.source.replace(original, wrong, 1))

    def test_missing_transfer_context_fails(self):
        block = (self.ed.ROOT / "paper/corrected/transfer.tex").read_text()
        changed = self.source.replace(block, "%\n".join(block.split("\n", 1)), 1)
        self.assertNotEqual(changed, self.source)
        with self.assertRaisesRegex(SystemExit, "transfer hypotheses"):
            self.ed.labeled(self.base, changed)

    def test_edition_proof_names_are_required(self):
        for refs in ([], ["UV.Missing"], ["UV.OK", "UV.OK"]):
            with self.subTest(refs=refs), self.assertRaises(SystemExit):
                self.ed.check_refs(refs, {"UV.OK"}, "example")

    def test_progress_only_extends_open_occurrences(self):
        def run(key="eq:x", source=self.ed.SHA, **changes):
            eqs = [dict(label="eq:x", status="unmapped", lean=[]),
                   dict(label="eq:y", status="definition_or_hypothesis", lean=[])]
            rows = [dict(id="d", status="partial", lean=["UV.Old"]),
                    dict(id="ext", status="external_dependency", lean=[]),
                    dict(id="v", status="verified", lean=["UV.Old"])]
            note = dict(was="unmapped", status="verified", scope="Finite sections.", lean=["UV.New"])
            note.update(changes)
            refs = self.ed.apply_progress(eqs, rows, {"UV.Old", "UV.New"},
                                          dict(source_sha256=source, reviews={key: note}))
            return eqs, rows, refs

        eqs, rows, refs = run()
        self.assertEqual(eqs[0]["prior_status"], "unmapped")
        self.assertEqual(eqs[0]["status"], "verified")
        self.assertEqual(rows[0]["status"], "partial")
        self.assertEqual(refs, {"UV.New"})
        self.assertEqual(run("d", was="partial")[1][0]["status"], "verified")
        for kwargs in (dict(source="bad"), dict(key="absent"), dict(key="eq:y"),
                       dict(key="v"), dict(key="ext"), dict(lean=[]), dict(lean=["UV.Missing"]),
                       dict(key="d", was="partial", lean=["UV.Old"]), dict(scope=" "),
                       dict(was="partial"), dict(status="definition_or_hypothesis")):
            with self.subTest(kwargs=kwargs), self.assertRaises(SystemExit):
                run(**kwargs)
        with self.assertRaises(SystemExit):
            json.loads('{"d": {}, "d": {}}', object_pairs_hook=self.ed.unique_object)

    def test_ordered_displays_and_partial_boundary(self):
        expanded = json.loads((self.ed.ROOT / "claims-expanded.json").read_text())
        prior = self.ed.current_displays.check(expanded)
        names = set(self.ed.audit.theorem_names())
        rows = displays.extract(self.source)
        self.ed.align(prior, rows, self.notes, names)
        self.assertEqual((rows[159]["previous"], rows[159]["status"]), (138, "verified"))
        self.assertEqual((rows[708]["previous"], rows[708]["status"]), (667, "partial"))
        self.assertEqual(prior[137]["status"], "partial")
        rows[0]["tex"] += "x"
        with self.assertRaisesRegex(SystemExit, "no longer matches"):
            self.ed.align(prior, rows, self.notes, names)


if __name__ == "__main__":
    unittest.main()
