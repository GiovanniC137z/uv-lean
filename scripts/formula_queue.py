#!/usr/bin/env python3
"""Build a reading list from the current equation and display reviews.

This report only locates work. It neither supplies verdicts nor changes the
coverage gate. Run claims.py and corrected.py before refreshing it.
"""
import argparse
import json
import re
from collections import Counter

from claims import ROOT, current_anchors
from corrected import QUALIFICATIONS
from current_displays import check


def render():
    current = (ROOT / "paper/current/UV.tex").read_text()
    expanded = json.loads((ROOT / "claims-expanded.json").read_text())
    displays = check(expanded)
    equations = {r["label"]: r for r in expanded["equation_checks"]}
    records = []
    counts = Counter()
    labels = {label: v for label, v in current_anchors(current).items() if label.startswith("eq:")}
    if equations.keys() - labels.keys():
        raise SystemExit("Equation outside current manuscript")
    for key, (line, body) in labels.items():
        review = equations.get(key, {})
        start = line - body.split(r"\label{" + key + "}", 1)[0].count("\n")
        records.append((start, start + body.count("\n"), key, "equation",
                        review.get("status", "unmapped"), review.get("scope", ""), body))
    for row in displays:
        records.append((*row["line_range"], row["id"], "display", row["status"],
                        row["scope"], row["tex"]))
    if len(labels) != 758 or len(displays) != 1117:
        raise SystemExit("Reconcile the source inventory before changing editions")
    groups = {
        "partial": [], "unmapped": [], "unreviewed": [],
        "external_dependency": [], "qualified": [],
    }
    for start, end, key, kind, verdict, scope, body in sorted(records):
        counts[kind, verdict] += 1
        if verdict in {"verified", "definition_or_hypothesis"}:
            continue
        if not scope:
            snippet = re.sub(r"\\(?:begin|end|label)\{[^}]*\}", "", body)
            snippet = " ".join(snippet.split())
            scope = "`" + snippet[:112] + ("…" if len(snippet) > 112 else "") + "`"
        scope = " ".join(scope.split()).replace("|", r"\|")
        group = "qualified" if key in QUALIFICATIONS else verdict
        groups[group].append(
            f"| [{key}](../paper/current/UV.tex#L{start}-L{end}) | {scope} |")
    if len(groups["qualified"]) != len(QUALIFICATIONS):
        raise SystemExit("Recheck the comparison between original and qualified statements")
    out = [
        "# Formula review queue",
        "",
        "Each link opens the complete occurrence in the pinned comparison manuscript. "
        "The two inventories overlap the named results. A missing mapping carries no verdict "
        "on the truth of a formula. The snippets below help locate the original notation.",
        "",
        "| Source | Verified | Definition or hypothesis | Partial | No mapping or review | External |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for kind, name in [("equation", "Labeled equations"), ("display", "Unnumbered displays")]:
        values = [counts[kind, "verified"], counts[kind, "definition_or_hypothesis"],
                  counts[kind, "partial"], counts[kind, "unmapped"] + counts[kind, "unreviewed"],
                  counts[kind, "external_dependency"]]
        out.append(f"| {name} | " + " | ".join(map(str, values)) + " |")
    n = sum(len(groups[k]) for k in ("partial", "unmapped", "unreviewed"))
    out += [
        "",
        f"The first three lists contain {n} occurrences still requiring proof or review. "
        "The remaining lists separate the outside results from the three partial entries "
        "with proved, qualified versions. See the [correction ledger](corrections.md). "
        "This report does not grade new material added after the comparison source.",
        "",
        "Run `python3 scripts/formula_queue.py` after the source checks to detect a stale report. "
        "Use `--write` to regenerate it. The [equations](equations-expanded.md) and "
        "[displays](displays-expanded.md) give the full evidence for existing mappings.",
    ]
    for group, name in [
        ("partial", "Partial proofs under the original assumptions"),
        ("unmapped", "Labeled equations awaiting a mapping"),
        ("unreviewed", "Unnumbered displays awaiting review"),
        ("external_dependency", "External results"),
        ("qualified", "Original occurrences with proved replacements"),
    ]:
        right = "Opening of the formula" if group in {"unmapped", "unreviewed"} else "Scope of review"
        out += ["", f"## {name} ({len(groups[group])})", "",
                f"| Source | {right} |", "| --- | --- |", *groups[group]]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = ROOT / "docs/formula-queue.md"
    result = render()
    if args.write:
        path.write_text(result)
    elif not path.exists() or path.read_text() != result:
        raise SystemExit("Outdated formula queue")
    print("PASS: formula queue agrees with the reference inventories")
