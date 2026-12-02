#!/usr/bin/env python3
"""Reject any unresolved finding in the explicitly inventoried manuscript scope.

Overlapping equations/displays/adjacent records are reported separately, never
summed into a claim count. This gate does not replace the compiler, axiom audit,
or mathematical review of source-to-statement fidelity.
"""
import argparse
import json

from claims import EXPANDED_SHA, current_anchors, current_index, extract, ROOT
from equations import check as check_equations
from displays import check as check_displays


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=["archived", "both"], default="both")
    edition = parser.parse_args().edition
    named = extract()
    equations = check_equations()
    displays = check_displays()
    finished = {"covered", "definition_or_hypothesis"}
    open_items = {
        "named_results": [r["label"] for r in named["claims"]
                          if (r["status"] != r["kind"] if r["kind"] in {"assumption", "definition"}
                              else r["status"] != "verified")],
        "labeled_equations": [r["label"] for r in equations["equations"]
                              if r["classification"] not in finished or r.get("external_dependency")],
        "adjacent_findings": [{"id": r["id"], "classification": r["classification"]}
                              for r in equations["adjacent_findings"]
                              if r["classification"] not in finished or r.get("external_dependency")],
        "unnumbered_displays": [r["id"] for r in displays["displays"]
                                if r["classification"] not in finished or r.get("external_dependency")],
    }
    if edition == "both":
        expanded = extract("paper/expanded/UV.tex", EXPANDED_SHA, "verification-expanded.json",
                           baseline={row["label"]: row for row in named["claims"]})
        current_index(expanded)  # Check the current upload against the pinned expanded statements.
        open_items["expanded_named_results"] = [
            row["label"] for row in expanded["claims"] if row["status"] in {"partial", "pending"}]
        checked = {row["label"]: row["status"] for row in expanded["equation_checks"]}
        open_items["expanded_partial_equations"] = [key for key, status in checked.items() if status == "partial"]
        current = current_anchors((ROOT / "paper/current/UV.tex").read_text())
        open_items["expanded_equations_without_individual_mapping"] = sorted(
            key for key in current if key.startswith("eq:") and key not in checked)
    complete = not any(open_items.values())
    print(json.dumps({"editions_checked": edition, "tracked_scope_complete": complete,
                      "overlapping_records_are_not_independent_counts": True,
                      "unresolved": open_items}, indent=2))
    if not complete:
        raise SystemExit("INCOMPLETE: unresolved source findings remain; a green proof build is not an all-manuscript certificate")
    print("PASS: every explicitly inventoried finding is covered or an input/definition")


if __name__ == "__main__":
    main()
