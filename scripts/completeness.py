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
from current_displays import check as check_current_displays


def named_verdicts(rows):
    results = [r for r in rows if r["kind"] not in {"assumption", "definition"}]
    awaiting = [r["label"] for r in results if r["status"] not in {"verified", "disproved"}]
    disproved = [r["label"] for r in results if r["status"] == "disproved"]
    return {
        "total": len(results),
        "verified": sum(r["status"] == "verified" for r in results),
        "awaiting_verdict": awaiting,
        "disproved": disproved,
        "all_have_verdict": not awaiting,
        "all_proved_as_stated": not awaiting and not disproved,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=["archived", "both"], default="both")
    edition = parser.parse_args().edition
    named = extract()
    equations = check_equations()
    displays = check_displays()
    finished = {"covered", "definition_or_hypothesis"}
    archived = named_verdicts(named["claims"])
    verdicts = {"archived": archived}
    open_items = {
        "named_results": archived["awaiting_verdict"] + archived["disproved"],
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
        rows = check_current_displays(expanded, displays)
        for status in ("unreviewed", "external_dependency", "partial", "gap", "false_or_needs_correction"):
            pending = [r["id"] for r in rows if r["status"] == status]
            if pending:
                open_items["expanded_displays_" + status] = pending
        if any(r["status"] not in {"verified", "definition_or_hypothesis", "unreviewed",
                                   "external_dependency", "partial", "gap", "false_or_needs_correction"}
               for r in rows):
            raise SystemExit("Unrecognized expanded display verdict")
        current_results = named_verdicts(expanded["claims"])
        verdicts["expanded"] = current_results
        open_items["expanded_named_results"] = current_results["awaiting_verdict"] + current_results["disproved"]
        checked = {row["label"]: row["status"] for row in expanded["equation_checks"]}
        open_items["expanded_partial_equations"] = [key for key, status in checked.items() if status == "partial"]
        current = current_anchors((ROOT / "paper/current/UV.tex").read_text())
        open_items["expanded_equations_without_individual_mapping"] = sorted(
            key for key in current if key.startswith("eq:") and key not in checked)
    complete = not any(open_items.values())
    print(json.dumps({"editions_checked": edition, "tracked_scope_complete": complete,
                      "overlapping_records_are_not_independent_counts": True,
                      "named_verdicts": verdicts, "unresolved": open_items}, indent=2))
    if not complete:
        raise SystemExit("INCOMPLETE: the tracked source contains open or disproved findings; a green proof build is not an all-manuscript certificate")
    print("PASS: every explicitly inventoried finding is covered or an input/definition")


if __name__ == "__main__":
    main()
