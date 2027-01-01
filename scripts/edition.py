#!/usr/bin/env python3
"""Crosswalk the uploaded December 30 manuscript to both compiled proof projects."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import re

import audit
import check_edition_pdf as pdf
import claims
import corrected
import current_displays
import displays

ROOT = claims.ROOT
TEX = "paper/UV-25815937.tex"
SHA = "a8afc267989a1ffd0bad444222f336ff5b0c4338b36a464e5bb430fd26981c96"
INDEX = ROOT / "docs/edition-index.md"
REVIEWS = ROOT / "verification-25815937.json"
PROGRESS = ROOT / "verification-25815937-progress.json"
# Literal, single, label-specific changes. Never rewrite E, signs or units globally.
CHANGES = {
    "eq:locking": (r"Q_{\bb}X_{\rm GT}=0", r"Q_{\bb}X_{{\rm GT},\bb}=0"),
    "prop:spex-photon-uv": ("in squared energy", "in squared carrier frequency"),
    "thm:bulk-magnetic-uv": (
        "energy spectral representation. Both \\(e_*\\) and the momentum\n"
        "neighborhood are independent of the chosen subsequence.",
        "spectral representation in squared carrier frequency. Both \\(e_*\\)\n"
        "and the momentum neighborhood are independent of the subsequence."),
    "prop:closure-uv-radial-light": ("In units of the limiting speed on the selected carrier",
                                     r"In units $\hbar=\cGTmag=1$ on this carrier"),
    "prop:upgrade-charged-poles-uv": ("At positive rest energy",
                                      "At zero spatial momentum and real $z>0$,"),
    "eq:next-pauli-mass-derivative-uv": (r"\pi^2 E^2\beta_v", r"\pi^2 \omega_*^2\beta_v"),
    "prop:native-relative-density-uv": ("in the external energy and momentum shifts",
                                        "in the external frequency and spatial momentum shifts"),
}
# Additional checks at the exact revised variables. The original proofs remain required.
PLANE = "UV.SectorPlane.Plane."
BRIDGES = {
    "eq:locking": [PLANE + "transverse_embed", PLANE + "embed_centered_of_locked"],
    "eq:polish-geomomentum-generator": [PLANE + "clock_energy_frequency", PLANE + "positive_shell_readout"],
    "eq:physical-inclusive-pair-uv": [PLANE + "shellGeoMomentum_spec", PLANE + "natural_unit_shell_roots"],
    "eq:scalar-line-coefficient": [PLANE + k for k in (
        "signed_pole_projection", "epsilonVector_direction", "epsilonVector_norm",
        "running_unit_from_aligned", "no_continuous_running_unit", "pole_denominator_literal"
    )] + ["UV.SectorPlane.paired_sector_pole"],
    "prop:spex-photon-uv": [PLANE + "transfer_gap_calibration", "UV.RevisionSpectrum.sampled_photon_spectral_rigidity"],
    "thm:bulk-magnetic-uv": [PLANE + "transfer_gap_calibration", "UV.MagneticObstruction.three_frequencies"],
    "prop:closure-uv-radial-light": ["UV.RadialLight.unit_speed_radial_light"],
    "prop:upgrade-charged-poles-uv": [PLANE + "charged_rest_vectorial_weights"],
    "eq:next-pauli-mass-derivative-uv": ["UV.Edition.pauli_mass_derivative", "UV.PauliCut.shifted_density_derivative"],
    "prop:native-relative-density-uv": ["UV.SectorPlane.RelativeOrbit.native_relative"],
}


def require(ok, message):
    if not ok:
        raise SystemExit(f"UV edition check failed: {message}")


def labeled(base, text):
    revised = claims.current_anchors(text)
    require(base.keys() == revised.keys() and len(revised) == 961, "label set")
    replacements = {}
    for k, spec in corrected.SPECS.items():
        path = ROOT / "paper/corrected" / (spec["file"] + ".tex")
        replacements[k] = corrected.check_text(k, path.read_bytes())
    for k, (_, original) in base.items():
        expected = replacements.get(k, original)
        if k in CHANGES:
            before, after = CHANGES[k]
            require(original.count(before) == 1, f"ambiguous edit at {k}")
            expected = original.replace(before, after)
        require(revised[k][1] == expected, f"unreviewed change at {k}")
    # Use the earlier, strict comparator only on its own edition. Check the
    # revised qualification passages verbatim, including all surrounding premises.
    corrected.formula_comparison(base, text)
    block = text.split(r"\paragraph{Index of the 199 proved results}", 1)[-1].split(r"\endgroup", 1)[0]
    results = [k for k, (_, body) in revised.items()
               if body.startswith(tuple(r"\begin{" + env + "}" for env in
                                        ("lemma", "theorem", "proposition", "corollary")))]
    require(len(results) == 199 and re.findall(r"\\ref\{([^}]+)\}", block) == results,
            "Appendix E result list or order")
    return revised


def check_refs(refs, names, key):
    cited = claims.theorem_references(refs, key)
    require(cited and cited <= names, f"missing proof for {key} {sorted(cited - names)}")
    return cited


def align(previous, new, notes, names):
    """Walk both sequences monotonically. No fuzzy matches or duplicate reuse."""
    require((len(previous), len(new), len(notes)) == (1117, 1165, 59), "display inventory")
    pos, same, evidence = 0, 0, set()
    for i, row in enumerate(new, 1):
        key = str(i)
        note = notes.get(key)
        old = previous[pos] if pos < len(previous) else None
        paired = note is None or "previous" in note
        if paired:
            require(old and old["id"] == f"unnumbered-{pos+1:03d}", f"old display {pos+1}")
            pos += 1
            row["previous"] = pos
            anchor = old["source_anchor"]
            if 1115 <= pos <= 1117 and anchor == "sec:lean-status-index":
                anchor = "sec:lean-pass3"  # Earlier-source proof supplement
            require(row["source_anchor"] == anchor, f"changed display context at {i}")
            identical = all(row[k] == old[k] for k in ("environment", "tex"))
            require(identical == (note is None), f"display {i} no longer matches the review")
            if note is not None:
                require(note["previous"] == pos, f"wrong predecessor for {i}")
            else:
                same += 1
        if note is None or "status" not in note:
            require(paired, f"cannot inherit display {i}")
            row.update(status=old["status"], lean=old["lean"], project=old.get("project", "root"))
            if note:
                require(set(note) in ({"previous", "scope"}, {"previous", "scope", "additional"}),
                        f"unknown review field at {i}")
                if "additional" in note:
                    extra = check_refs(note["additional"], names, key)
                    evidence.update(extra)
                    row["lean"] = sorted(set(row["lean"]) | extra)
        else:
            require(set(note) - {"previous"} == {"status", "lean", "scope"}, f"review fields at {i}")
            status, refs = note["status"], note["lean"]
            if status in {"verified", "partial"}:
                evidence.update(check_refs(refs, names, key))
            else:
                require(status == "definition_or_hypothesis" and refs == [], f"bad input at {i}")
            row.update(status=status, lean=refs)
        if note:
            require(note["scope"].strip(), f"empty scope at {i}")
            row["review"] = note["scope"]
        if row.get("previous") == 138:
            require(i == 160 and row["source_anchor"] == "cor:rough-curvature-uv"
                    and row["status"] == "partial", "angular bound has moved")
            row.update(status="verified", lean=sorted(corrected.QUALIFICATIONS["unnumbered-138"]),
                       review="The corrected corollary requires measurable radial representatives.")
    require(pos == len(previous) and same == 1106, "unmatched historical display")
    return evidence


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate progress key {key}")
        result[key] = value
    return result


def apply_progress(equations, displays, names, data):
    """Apply reviewed proofs only after checking the unchanged baseline inventories."""
    require(set(data) == {"source_sha256", "reviews"} and data["source_sha256"] == SHA,
            "wrong progress source")
    reviews = data["reviews"]
    require(isinstance(reviews, dict) and reviews, "expected edition reviews")
    eligible = {r["label"]: r for r in equations if r["status"] in {"partial", "unmapped"}}
    eligible.update({r["id"]: r for r in displays if r["status"] in {"partial", "unreviewed"}})
    evidence = set()
    for key, note in reviews.items():
        require(key in eligible, f"unknown or ineligible occurrence {key}")
        row = eligible[key]
        require(isinstance(note, dict) and set(note) == {"was", "status", "lean", "scope"}
                and note["was"] == row["status"] and note["status"] == "verified",
                f"invalid transition at {key}")
        require(isinstance(note["scope"], str) and note["scope"].strip(), f"missing scope at {key}")
        refs = check_refs(note["lean"], names, key)
        require(refs.difference(row["lean"]), f"no additional proof at {key}")
        evidence.update(refs)
    for key, note in reviews.items():
        eligible[key].update(prior_status=note["was"], status=note["status"],
                             review=note["scope"], lean=note["lean"])
    return evidence


def edition(expanded, previous):
    raw = (ROOT / TEX).read_bytes()
    require(sha256(raw).hexdigest() == SHA, "unrecognized TeX edition")
    text = raw.decode()
    source = (ROOT / "paper/current/UV.tex").read_bytes()
    require(sha256(source).hexdigest() == claims.CURRENT_SHA, "comparison source")
    base = claims.current_anchors(source.decode())
    actual = labeled(base, text)
    pages = json.loads((ROOT / "paper/UV-25815937-pages.json").read_text())
    digest = sha256(json.dumps(pages, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(pages.keys() == actual.keys() and digest == pdf.MAP_SHA, "PDF page map")
    notes = json.loads(REVIEWS.read_text())
    new = displays.extract(text)
    names = set(audit.theorem_names())
    evidence = align(previous, new, notes, names)
    for k, refs in BRIDGES.items():
        evidence.update(check_refs(refs, names, k))
    evidence.update(corrected.proof_names())
    evidence.update(corrected.formula_comparison(base, text))
    require(evidence <= names, "missing corrected theorem")
    before = claims.equation_section_hashes(source.decode())
    after = claims.equation_section_hashes(text)
    checks = {r["label"]: r for r in expanded["equation_checks"]}
    require(set(after) == set(before) and len(after) == 758, "equation sections")
    for k, r in checks.items():
        if "archive_section_sha256" in r:
            require(after[k] == r["archive_section_sha256"], f"changed archival premises at {k}")
    rows = []
    for original in expanded["claims"] + expanded["equation_checks"]:
        r = original.copy()
        k = r["label"]
        if k in corrected.SPECS:
            r = dict(label=k, kind=r["kind"], lean=list(corrected.SPECS[k]["proofs"]),
                     status="verified", lean_projects={})
        if k in corrected.QUALIFICATIONS:
            r = dict(r, status="verified", lean=sorted(corrected.QUALIFICATIONS[k]))
        if k in CHANGES:
            require(r["status"] == "verified", f"unverified notation change at {k}")
        rows.append(r)
    rows.extend(dict(label=k, lean=[], status="unmapped") for k in after if k not in checks)
    require(len(rows) == len(actual) and {r["label"] for r in rows} == actual.keys(), "coverage")
    for r in rows:
        k = r["label"]
        line, body = actual[k]
        start = line - body.split(r"\label{" + k + "}", 1)[0].count("\n")
        r.update(line_range=[start, start + body.count("\n")], number=pages[k][0], page=pages[k][1],
                 changed_context=k in after and before[k] != after[k])
    named = [r for r in rows if "kind" in r]
    equations = sorted((r for r in rows if "kind" not in r), key=lambda r: r["line_range"])
    require(Counter(r["status"] for r in named) == {"verified":199, "assumption":3, "definition":1},
            "named count")
    require(counts(equations) == {"verified": 570, "definition_or_hypothesis": 129,
                                  "partial": 29, "unmapped": 30}, "equation inventory")
    require(counts(new) == {"verified": 754, "definition_or_hypothesis": 270,
                            "partial": 87, "unreviewed": 52, "external_dependency": 2},
            "display inventory")
    progress = json.loads(PROGRESS.read_text(), object_pairs_hook=unique_object)
    evidence.update(apply_progress(equations, new, names, progress))
    return named, equations, new, evidence


def counts(rows):
    return Counter(r["status"] for r in rows)


def summary(rows):
    terms = {"definition_or_hypothesis": "definitions or hypotheses",
             "assumption": "assumptions", "external_dependency": "external dependencies"}
    return " · ".join(f"{n:,} {terms.get(status, status)}"
                      for status, n in counts(rows).most_common())


def source_link(row):
    first, last = row["line_range"]
    label = row.get("label") or row["id"]
    return f"[{label}](../{TEX}#L{first}-L{last})"


def outputs(named, equations, new, evidence):
    """Keep source locations and the earlier proof scopes independently navigable."""
    files = {}
    for path in sorted((ROOT / "UV").glob("*.lean")):
        for name in audit.source_theorem_names(path.read_text(), path.name):
            files[name] = path.name

    def proofs(refs):
        return ", ".join(f"[`{k}`](../UV/{files[k]})" for k in sorted(refs))

    def inherited(row, doc, first):
        label = row["label"]
        if "prior_status" in row:
            scope = row["review"].replace("|", "\\|").replace("\n", " ")
            return scope + " " + proofs(row["lean"])
        if label in corrected.SPECS or label in corrected.QUALIFICATIONS:
            return "[Revised hypotheses](corrections.md) · " + proofs(row["lean"])
        if row["status"] == "unmapped":
            return "No individual review"
        src = f"[Scope]({doc}.md?plain=1#L{first})"
        name = next((n for n in row["lean"] if n in files), None)
        if name:
            src += f" · [First root proof](../UV/{files[name]})"
        if label in CHANGES:
            src += " · revised notation"
        if label in BRIDGES:
            src += " · " + proofs(BRIDGES[label])
        return src

    def table(rows, title, doc, first):
        lines = [f"## {title}", "", summary(rows), "",
                 "Printed numbers and pages refer to the supplied PDF. The label links to the revised TeX. "
                 "Scope links retain the earlier review. Additional links identify proofs for the revised conventions.", "",
                 "| No. | Page | Source | Status | Evidence |", "| --- | ---: | --- | --- | --- |"]
        for row in rows:
            remark = " · context changed" if row["changed_context"] else ""
            detail = inherited(row, doc, first)
            if row.get("prior_status", row["status"]) != "unmapped":
                first += 1
            lines.append(f"| {row['number']} | {row['page']} | {source_link(row)} | "
                         f"{row['status']}{remark} | {detail} |")
        return lines

    nav = ("[Edition and notation](edition.md) · [Named results](edition-index.md) · "
           "[Labeled equations](edition-equations.md) · [Unnumbered displays](edition-displays.md)")
    intro = ["# December 30 manuscript", "", nav, "",
             "Each inventory counts occurrences. A display can also be part of a named theorem. "
             "A verified entry applies under the hypotheses of its cited formalization.", "",
             f"**Named environments** · {summary(named)}", "",
             f"**Labeled equations** · {summary(equations)}", "",
             f"**Unnumbered displays** · {summary(new)}", "",
             f"The edition review cites {len(evidence)} distinct root theorems, including previously "
             "proved results. The earlier proof catalogs remain required.", ""]
    eq_index = ["# Labeled equations in the December 30 manuscript", "", nav, "",
                f"For {sum(r['changed_context'] for r in equations)} equations the surrounding text "
                "between headings changed. These flags identify context for review. A matching "
                "equation does not certify revised prose or extend a proof to weaker hypotheses.", ""]
    display_index = ["# Unnumbered displays in the December 30 manuscript", "", nav, "",
                     summary(new), "",
                     "Numbers refer to occurrences in this edition. The earlier number links to its original "
                     "scope. A dash indicates an inserted display. Display 160 uses the revised measurable "
                     "radial hypothesis. The earlier partial verdict for 138 remains on record.", "",
                     "| Revised source | Earlier no. | Status | Scope or evidence |",
                     "| --- | --- | --- | --- |"]
    for row in new:
        old = row.get("previous")
        earlier = f"[{old}](displays-expanded.md?plain=1#L{old+10})" if old else "—"
        scope = row.get("review", "").replace("|", "\\|").replace("\n", " ")
        if scope and row["lean"]:
            scope += " " + proofs([k for k in row["lean"] if k in files])
        if not scope:
            scope = "See earlier scope" if row["status"] != "unreviewed" else "Awaiting review"
        display_index.append(f"| {source_link(row)} | {earlier} | {row['status']} | {scope} |")
    return {
        INDEX: "\n".join(intro + table(named, "Named environments", "claims-expanded", 15)) + "\n",
        INDEX.with_name("edition-equations.md"): "\n".join(
            eq_index + table(equations, "Equations", "equations-expanded", 7)) + "\n",
        INDEX.with_name("edition-displays.md"): "\n".join(display_index) + "\n",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--list-open", action="store_true")
    args = parser.parse_args()
    data = json.loads((ROOT / "claims-expanded.json").read_text())
    corrected.check(data)
    checked = edition(data, current_displays.check(data))
    for path, expected in outputs(*checked).items():
        require(path.exists() and path.read_text() == expected,
                f"stale {path.name}, run python3 scripts/claims.py --write")
    remaining = []
    for title, rows in zip(("Named", "Equations", "Displays"), checked[:3]):
        print(f"{title} ({len(rows)})  {summary(rows)}")
        remaining.extend(r for r in rows if r["status"] not in {
            "verified", "definition_or_hypothesis", "assumption", "definition"})
    if args.list_open:
        for r in remaining:
            print(r.get("label") or r["id"], r["status"], TEX, *r["line_range"])
    if args.require_complete and remaining:
        raise SystemExit(f"{len(remaining)} occurrences need proof, review or external results.")


if __name__ == "__main__":
    main()
