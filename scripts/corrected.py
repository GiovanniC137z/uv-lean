#!/usr/bin/env python3
"""Check the 199 corrected statements without rewriting any historical verdict.

Use --tex to compare the 203 named environments and 758 labeled equations of
a candidate manuscript with the two replacements and the pinned source.
"""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess

import audit
import claims

ROOT = claims.ROOT
SPECS = {
    "prop:visit-cycle-uv": {
        "file": "visit-cycle",
        "sha256": "2e6695a17c61fa8ed95ec9c173f8fdda91061839e1620f9ac65d3944941b2614",
        "witness": "UV.CountableVisitArrows.visit_cycle_counterexample",
        "module": "VisitDeterminant",
        "proofs": ("UV.VisitCycle.finite_arrow_determinant",),
    },
    "cor:rough-curvature-uv": {
        "file": "rough-curvature",
        "sha256": "074bdbcc6b86b9099a6c186c502473ed35e0e3851b5ce234c11dd0bf5bcea197",
        "witness": "UV.RoughCurvature.rough_two_vertex_absolute_heat_nonmeasurable",
        "module": "RoughCurvatureCorrected",
        "proofs": ("UV.RoughCurvatureAE.rough_curvature_corrected",
                   "UV.RoughCurvatureAE.zero_mean_one_insertion",
                   "UV.RoughCurvatureAE.bare_curvature_actual_diverges"),
    },
}
CONTRACT = ROOT / "CorrectedComparison.lean"


def require(ok, message):
    if not ok:
        raise SystemExit(f"Corrected statements: {message}")


def proof_names():
    return {name for spec in SPECS.values() for name in spec["proofs"]}


def check_text(label, raw):
    require(sha256(raw).hexdigest() == SPECS[label]["sha256"], f"changed correction at {label}")
    anchors = claims.current_anchors(raw.decode())
    require(set(anchors) == {label} and raw == (anchors[label][1] + "\n").encode(),
            f"expected just one full statement for {label}")
    return anchors[label][1]


def compare(anchors, replacements, candidate):
    """Check every complete labeled statement, including the four inputs."""
    require(set(candidate) == set(anchors), "changed label set")
    changed = {k for k in anchors if anchors[k][1] != candidate[k][1]}
    require(changed == set(SPECS), f"expected just two replacements, found {sorted(changed)}")
    for k in changed:
        require(candidate[k][1] == replacements[k], f"incorrect replacement of {k}")


def verified_rows(expanded, anchors):
    """Inputs stay separate. Every inherited conclusion must keep its evidence."""
    rows = expanded["claims"]
    require(len(rows) == 203 and len({r["label"] for r in rows}) == len(rows),
            "changed named inventory")
    require({r["label"] for r in rows} == {k for k in anchors if not k.startswith("eq:")},
            "different source labels")
    inputs = Counter()
    result = []
    for r in rows:
        k = r["label"]
        if r["kind"] in {"definition", "assumption"}:
            require(r["kind"] == r["status"] and k not in SPECS, f"misclassified input {k}")
            inputs[r["kind"]] += 1
            continue
        evidence = claims.theorem_references(r["lean"], k)
        for project, refs in r["lean_projects"].items():
            require(project in claims.PROJECT_DIRS and refs, f"unknown proof project at {k}")
            evidence |= claims.theorem_references(refs, k)
        require(evidence and r["scope"].strip(), f"missing evidence at {k}")
        if k in SPECS:
            require(r["status"] == "disproved" and r.get("counterexample") == SPECS[k]["witness"]
                    and r["counterexample"] in evidence, f"lost historical counterexample at {k}")
        else:
            require(r["status"] == "verified" and not r.get("counterexample"),
                    f"unproved inherited claim at {k}")
        result.append(r)
    require(inputs == {"assumption": 3, "definition": 1} and len(result) == 199,
            "expected 199 results plus three assumptions and one definition")
    return result


def check(expanded, candidate=None):
    raw = (ROOT / "paper/current/UV.tex").read_bytes()
    require(sha256(raw).hexdigest() == claims.CURRENT_SHA, "source digest mismatch")
    anchors = claims.current_anchors(raw.decode())
    require(len(anchors) == 961, "changed source count")
    rows = verified_rows(expanded, anchors)
    replacements = {}
    contract = CONTRACT.read_text().splitlines()
    for key, spec in SPECS.items():
        path = ROOT / "paper/corrected" / (spec["file"] + ".tex")
        replacements[key] = check_text(key, path.read_bytes())
        source = ROOT / "UV" / (spec["module"] + ".lean")
        local = set(audit.source_theorem_names(source.read_text(), source.name))
        require(set(spec["proofs"]) <= local, f"missing local proof at {key}")
        for name in (*spec["proofs"], spec["witness"]):
            require(f"#print axioms {name}" in contract, f"missing contract citation {name}")
    # Reparse the composite to catch unbalanced environments or extra labels.
    text = raw.decode()
    for key, body in replacements.items():
        before = anchors[key][1]
        require(text.count(before) == 1, f"ambiguous replacement {key}")
        text = text.replace(before, body)
    compare(anchors, replacements, claims.current_anchors(text))
    if candidate is not None:
        compare(anchors, replacements, claims.current_anchors(candidate.read_text()))
    return rows, anchors


def markdown(rows, anchors):
    lines = [
        "# The 199 named results after correction", "",
        f"**{len(rows)} of {len(rows)} named results have Lean proofs under their stated hypotheses.** "
        f"{len(rows) - len(SPECS)} statements are unchanged. Two have corrected hypotheses. "
        "The three assumptions and one definition are separate. "
        "See the [two proofs](corrections.md) and [original verdicts](claims-expanded.md).", "",
        "This index is generated from the [pinned source](../paper/current/UV.tex) and "
        "two [replacement environments](../paper/corrected). "
        "Each unchanged row uses the proof chain in [the expanded ledger](../claims-expanded.json). "
        "Each corrected row links directly to its proof. The two negative verdicts apply to "
        "the original wording only. Neither counts as an additional finding.", "",
        "Run `python3 scripts/corrected.py --tex path/to/UV.tex --check-compiled` after building. "
        "The comparison covers 203 named environments and 758 numbered formulas. "
        "Matching text for a formula is distinct from a proof of the formula. "
        "See [equations](equations-expanded.md) and [other displays](displays-expanded.md).", "",
        "| # | Named result | Original | Corrected edition | Proof |", "| ---: | --- | --- | --- | --- |",
    ]
    for i, r in enumerate(rows, 1):
        key = r["label"]
        line = anchors[key][0]
        old = f"[{r['status']}](../paper/current/UV.tex#L{line})"
        status, proof = "verified (unchanged)", "[ledger](../claims-expanded.json)"
        if key in SPECS:
            spec = SPECS[key]
            status = f"[verified (corrected)](../paper/corrected/{spec['file']}.tex)"
            proof = f"[Lean](../UV/{spec['module']}.lean)"
        lines.append(f"| {i} | {key} | {old} | {status} | {proof} |")
    return "\n".join(lines) + "\n"


def contracts():
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    CONTRACT.name], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path, help="compare another UV manuscript after applying corrections")
    parser.add_argument("--check-compiled", action="store_true")
    args = parser.parse_args()
    baseline = {r["label"]: r for r in claims.extract()["claims"]}
    expanded = claims.extract("paper/expanded/UV.tex", claims.EXPANDED_SHA, "verification-expanded.json",
                              baseline=baseline)
    claims.current_index(expanded)
    rows, anchors = check(expanded, args.tex)
    require(markdown(rows, anchors) == (ROOT / "docs/corrected-named.md").read_text(),
            "stale proof index, run python3 scripts/claims.py --write")
    if args.check_compiled:
        contracts()
        import focused
        focused.check_compiled(proof_names(), "root")
    print("PASS: 197 inherited proofs and two proved replacements, 199 named results")
    print("Both original counterexamples retained. Three assumptions and one definition excluded.")
    if args.tex:
        print(f"PASS: {args.tex} agrees on all 961 labeled environments")


if __name__ == "__main__":
    main()
