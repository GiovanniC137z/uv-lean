#!/usr/bin/env python3
"""Regression checks for source-provenance and false-completeness failures.

Every mutation is made in a temporary inventory copy. The actual manuscript,
proof sources and delivered ledgers are never changed by these checks.
"""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import audit
import claims
import completeness
import current_displays
import displays
import equations

ROOT = Path(__file__).resolve().parents[1]


class NamespaceAuditGuards(unittest.TestCase):
    """Consolidated proof files must retain every public proof root."""

    def test_cached_parsing_observes_content_and_kind(self):
        text = "namespace UV.A\ntheorem ok : True := by trivial\ndef n : Nat := 0\nend UV.A\n"
        names = audit.source_theorem_names(text, "A.lean")
        names.clear()
        self.assertEqual(audit.source_theorem_names(text, "A.lean"), ["UV.A.ok"])
        self.assertEqual(
            audit.source_declaration_names(text, "A.lean", ("theorem", "lemma", "def")),
            ["UV.A.ok", "UV.A.n"])
        with self.assertRaisesRegex(SystemExit, "placeholder"):
            audit.source_theorem_names(text.replace("by trivial", "by sorry"), "A.lean")

    def test_reopened_and_nested_namespaces(self):
        source = """
noncomputable section First
namespace UV.Radial
theorem first : True := by trivial
namespace Heat
theorem second : True := by trivial
end Heat
private theorem helper : True := by trivial
end UV.Radial
end First
namespace UV.Radial
@[simp] theorem third : True := by trivial
end UV.Radial
"""
        self.assertEqual(audit.source_theorem_names(source),
                         ["UV.Radial.first", "UV.Radial.Heat.second", "UV.Radial.third"])

    def test_comments_do_not_add_roots(self):
        source = """/- namespace UV.Fake /- theorem nested -/ -/
namespace UV.Real
-- theorem absent : False := by sorry
theorem present : True := by trivial
end UV.Real
"""
        self.assertEqual(audit.source_theorem_names(source), ["UV.Real.present"])

    def test_equation_definitions_use_the_same_scope_stack(self):
        source = """namespace UV.First
def value : Nat := 1
end UV.First
namespace UV.Second
abbrev value := Nat
private def hidden : Nat := 2
end UV.Second
"""
        self.assertEqual(audit.source_declaration_names(source, kinds=("def", "abbrev")),
                         ["UV.First.value", "UV.Second.value"])

    def test_duplicate_reopened_name_rejected(self):
        source = "namespace UV.Test\ntheorem a : True := by trivial\nend UV.Test\n"
        with self.assertRaisesRegex(SystemExit, "Duplicate source theorem"):
            audit.source_theorem_names(source + source)

    def test_public_proof_outside_uv_rejected(self):
        with self.assertRaisesRegex(SystemExit, "outside UV"):
            audit.source_theorem_names("namespace Other\ntheorem a : True := by trivial\nend Other\n")

    def test_mismatched_scope_rejected(self):
        with self.assertRaisesRegex(SystemExit, "Mismatched scope"):
            audit.source_theorem_names("namespace UV.One\nend UV.Two\n")

    def test_placeholders_and_kernel_skipping_rejected(self):
        for text in ["theorem a : False := by sorry", "axiom a : False",
                     "set_option debug.skipKernelTC true"]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(SystemExit, "Forbidden proof"):
                    audit.source_theorem_names("namespace UV.Test\n" + text + "\nend UV.Test\n")


class CoverageGuards(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="uv-coverage-guards-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        (self.root / "paper").mkdir()
        for relative in ["paper/UV.tex", "verification.json", "equation-coverage.json",
                         "display-coverage.json"]:
            shutil.copyfile(ROOT / relative, self.root / relative)
        for relative in ["UV", "jordan"]:
            (self.root / relative).symlink_to(ROOT / relative, target_is_directory=True)
        for module in [claims, equations, displays]:
            setting = patch.object(module, "ROOT", self.root)
            setting.start()
            self.addCleanup(setting.stop)

    def mutate(self, name, change):
        path = self.root / name
        data = json.loads(path.read_text())
        change(data)
        path.write_text(json.dumps(data))

    def test_actual_inventories_are_valid(self):
        self.assertEqual(len(claims.extract()["claims"]), 48)
        self.assertEqual(len(equations.check()["equations"]), 326)
        self.assertEqual(len(displays.check()["displays"]), 138)

    def test_result_cannot_be_reclassified_as_assumption(self):
        target = next(c["label"] for c in claims.extract()["claims"] if c["kind"] == "theorem")
        self.mutate("verification.json", lambda d: d[target].update(status="assumption"))
        with self.assertRaisesRegex(SystemExit, "cannot be reclassified as an input"):
            claims.extract()

    def test_assumption_cannot_be_counted_as_proved(self):
        target = next(c["label"] for c in claims.extract()["claims"] if c["kind"] == "assumption")
        self.mutate("verification.json", lambda d: d[target].update(status="verified"))
        with self.assertRaisesRegex(SystemExit, "input cannot be counted as a proved result"):
            claims.extract()

    def test_disproved_status_requires_a_cited_counterexample(self):
        target = next(c["label"] for c in claims.extract()["claims"] if c["kind"] == "theorem")
        self.mutate("verification.json", lambda d: d[target].update(status="disproved"))
        with self.assertRaisesRegex(SystemExit, "requires a cited counterexample"):
            claims.extract()

    def test_counterexample_is_a_verdict_and_blocks_affirmative_completion(self):
        original = {"label": "prop:example", "kind": "proposition", "status": "disproved"}
        given = {"label": "ass:given", "kind": "assumption", "status": "assumption"}
        out = io.StringIO()
        with (patch("sys.argv", ["completeness.py"]),
              patch.object(completeness, "extract", side_effect=[
                  {"claims": [given]}, {"claims": [original, given], "equation_checks": []}]),
              patch.object(completeness, "current_index"),
              patch.object(completeness, "check_current_displays", return_value=[
                  {"id": "unnumbered-001", "status": "unreviewed"}]),
              patch.object(completeness, "current_anchors", return_value={}),
              patch.object(completeness, "check_equations", return_value={"equations": [], "adjacent_findings": []}),
              patch.object(completeness, "check_displays", return_value={"displays": []}),
              redirect_stdout(out), self.assertRaisesRegex(SystemExit, "INCOMPLETE")):
            completeness.main()
        report = json.loads(out.getvalue())
        self.assertFalse(report["tracked_scope_complete"])
        verdicts = report["named_verdicts"]["expanded"]
        self.assertEqual(verdicts["total"], 1)
        self.assertEqual(verdicts["verified"], 0)
        self.assertTrue(verdicts["all_have_verdict"])
        self.assertFalse(verdicts["all_proved_as_stated"])
        self.assertEqual(verdicts["disproved"], ["prop:example"])
        self.assertEqual(report["unresolved"]["expanded_named_results"], ["prop:example"])

        self.assertEqual(report["unresolved"]["expanded_displays_unreviewed"], ["unnumbered-001"])

    def test_input_is_context_bound_and_cannot_replace_proof(self):
        item = {"eq:x": {"section_sha256": "hash", "scope": "Definition"}}
        for digest, proofs, prior in [
            ("other", {}, {}), ("hash", item, {}),
            ("hash", {}, {"eq:x": {"classification": "covered"}})
        ]:
            with self.assertRaises(SystemExit):
                list(claims.input_rows(item, {"eq:x": 1}, {"eq:x": digest}, proofs, prior))

    def test_display_needs_individual_evidence(self):
        row = {"id": "d", "tex": "x", "environment": "display", "line_range": [2, 4]}
        self.assertEqual(current_displays.review(row, None, {}, {}, {}, set())["status"], "unreviewed")
        for note in [{"archive_id": "p"}, {"conclusion_of": "t", "scope": "Conclusion"},
                     {"status": "verified", "lean": [], "scope": "Empty"}]:
            with self.assertRaises(SystemExit):
                current_displays.review(row, note, {"p": {"tex": "y"}}, {"t": {"status": "partial"}},
                                        {}, set())

    def test_notes_cannot_override_original_environment_kind(self):
        target = next(c["label"] for c in claims.extract()["claims"] if c["kind"] == "theorem")
        self.mutate("verification.json", lambda d: d[target].update(kind="assumption"))
        with self.assertRaisesRegex(SystemExit, "may not override source provenance"):
            claims.extract()

    def test_unresolved_external_equation_cannot_be_disguised_as_input(self):
        def change(data):
            row = data["adjacent_findings"][0]
            row["external_dependency"] = True
            row["classification"] = "definition_or_hypothesis"
        self.mutate("equation-coverage.json", change)
        with self.assertRaisesRegex(SystemExit, "External proof obligation cannot be counted"):
            equations.check()

    def test_unresolved_external_display_cannot_be_disguised_as_covered(self):
        def change(data):
            row = next(r for r in data["displays"] if r["classification"] == "covered")
            row["external_dependency"] = True
        self.mutate("display-coverage.json", change)
        with self.assertRaisesRegex(SystemExit, "External display obligation cannot be counted"):
            displays.check()

    def test_archive_equation_requires_same_local_premises_in_all_editions(self):
        label = "eq:result"
        source = r"\section{Test}" + "\n" + r"For unit vectors, \begin{equation} x=1 \label{eq:result}\end{equation}"
        original = claims.equation_section_hashes(source)
        changed = claims.equation_section_hashes(source.replace("unit", "arbitrary"))
        row = {"classification": "covered", "lean_references": ["UV.example"],
               "justification": "Identity on a unit vector."}
        with self.assertRaisesRegex(SystemExit, "changed manuscript section"):
            claims.reviewed_archive_equation(label, original[label], [original, original, changed], {label: row})
        row["classification"] = "definition_or_hypothesis"
        result = claims.reviewed_archive_equation(label, original[label], [original] * 3, {label: row})
        self.assertEqual(result["status"], "definition_or_hypothesis")
        row["external_dependency"] = True
        with self.assertRaisesRegex(SystemExit, "open proof obligation"):
            claims.reviewed_archive_equation(label, original[label], [original] * 3, {label: row})

    def test_omitted_display_is_rejected(self):
        self.mutate("display-coverage.json", lambda d: d["displays"].pop())
        with self.assertRaisesRegex(SystemExit, "every unnumbered display exactly once"):
            displays.check()

    def test_formula_text_change_is_rejected(self):
        self.mutate("display-coverage.json", lambda d: d["displays"][0].update(tex="0 = 1"))
        with self.assertRaisesRegex(SystemExit, "every unnumbered display exactly once"):
            displays.check()

    def test_covered_display_requires_a_public_proof(self):
        def change(data):
            row = next(r for r in data["displays"] if r["classification"] == "covered")
            row["lean_references"] = []
        self.mutate("display-coverage.json", change)
        with self.assertRaisesRegex(SystemExit, "no public UV proof reference"):
            displays.check()

    def test_companion_reference_cannot_use_the_root_environment(self):
        def change(data):
            row = next(r for r in data["displays"] if r.get("proof_project") == "jordan")
            row["proof_project"] = "root"
        self.mutate("display-coverage.json", change)
        with self.assertRaisesRegex(SystemExit, "Unknown UV declarations"):
            displays.check()


if __name__ == "__main__":
    unittest.main(verbosity=2)
