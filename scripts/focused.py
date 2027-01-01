#!/usr/bin/env python3
"""Check the 39 results open at 0794bf0, their displays and direct TeX references.

Also verify the theorem kind of every cited proof in the expanded named,
equation and display ledgers. Use --check-compiled and --check-jordan.

The full audit and completeness tests remain separate. This checks the review
ledger against fixed source passages. It cannot prove that an informal argument
has been faithfully translated, or certify prose outside those passages.
"""
import argparse
from hashlib import sha256
import json
import re
import subprocess

import claims
import corrected
import current_displays
from completeness import named_verdicts

# SHA-256 of newline-joined labels (no trailing LF), in source order, selecting
# partial and pending entries from claims-expanded.json at this revision.
BASE = "0794bf039cd2761d451d09f28612d2c67ceb8f23"
LABELS_SHA = "8da9cf50661cac42301b0de27830c15c5e2e14757a1623931703a91becf14940"
INPUTS = {
    "eq:cl-gauss-charge-uv", "eq:constitutive-bulk-test-uv",
    "eq:sp-uv-mobile-transfer", "eq:upgrade-shell-pair-dirac-uv",
    *(f"unnumbered-{n}" for n in (219, 422, 426, 427, 445, 448, 451, 452, 453, 466, 493, 498, 636)),
}
ROOT = claims.ROOT


def require(ok, detail):
    if not ok:
        raise SystemExit(f"Focused comparison failed: {detail}")


def entry_points(index):
    """Tie each numbered group in the Lean file to its original label."""
    header = re.compile(r"^-- (\d+)\. .+ \(([^()]+)\)$", re.M)
    rows = list(header.finditer(index))
    labels = [row[2] for row in rows]
    require([row[1] for row in rows] == list(map(str, range(1, 40))), "changed numbering")
    require(sha256("\n".join(labels).encode()).hexdigest() == LABELS_SHA,
            f"changed selection vs {BASE}")
    end = index.index("/- Additional proof steps")
    groups = {}
    for row, stop in zip(rows, [m.start() for m in rows[1:]] + [end], strict=True):
        groups[row[2]] = set(re.findall(r"^#check (\S+)$", index[row.end():stop], re.M))
    selected = set(re.findall(r"^#check (\S+)$", index, re.M))
    checked = set(re.findall(r"^    " + chr(96) + r"([^,\s]+),?$", index, re.M))
    require(checked == selected, "Lean kind checks and printed types differ")
    return groups, selected


def passage(source, label, body):
    start = source.index(body)
    after = start + len(body)
    if label == "prop:ward-normal-graphs-uv":
        # The argument follows the proposition directly, without a proof environment.
        require(source[after:].lstrip().startswith("Fix a root"), label)
        stop = source.index(r"\paragraph{Summing the charged circle", after)
    else:
        require(source[after:].lstrip().startswith(r"\begin{proof}"), label)
        stop = source.index(r"\end{proof}", after) + len(r"\end{proof}")
    text = source[start:stop].rstrip()
    first = source.count("\n", 0, start) + 1
    return first, first + text.count("\n"), text


def evidence(key, rows):
    require(key in rows, f"missing mapping for {key}")
    row = rows[key]
    require(row.get("scope", "").strip(), f"missing review for {key}")
    refs = claims.theorem_references(row["lean"], key)
    if key in INPUTS:
        require(row["status"] == "definition_or_hypothesis" and not refs,
                f"changed input classification for {key}")
    else:
        require(row["status"] == "verified" and refs, f"missing proof for {key}")
    return refs


def check_guide(index, guide, source, groups, named):
    """Check every guided statement and type link, including assignment of extra checks."""
    pattern = (r"\[\x60([^\x60]+)\x60\]\(\.\./paper/current/UV.tex#L(\d+)-L(\d+)\)"
               r" · \[Lean types\]\(\.\./FocusedComparison.lean#L(\d+)-L(\d+)\)")
    links = re.findall(pattern, guide)
    labels = list(groups)
    require([link[0] for link in links] == labels, "guide coverage or order")
    anchors = claims.current_anchors(source)
    lean = index.splitlines()
    total = set()
    for key, first, last, a, b in links:
        body = anchors[key][1]
        actual = source.count("\n", 0, source.index(body)) + 1
        require((int(first), int(last)) == (actual, actual + body.count("\n")),
                f"statement link for {key}")
        require(1 <= int(a) <= int(b) <= len(lean) and
                set(lean[int(a)-1:int(b)]) == {"#check " + name for name in groups[key]},
                f"type link for {key}")
        total.update(groups[key])
    for a, b, block in re.findall(r"^-- Step (\d+)(?:–(\d+))?\..*?\n((?:#check .*?\n)+)", index, re.M):
        require(1 <= int(a) <= int(b or a) <= 39, f"supplementary range {a}")
        steps = set(re.findall(r"^#check (\S+)$", block, re.M))
        names = set().union(*(evidence(k, named) for k in labels[int(a)-1:int(b or a)]))
        require(steps <= names, f"supplementary mapping for {a}")
        total.update(steps)
    require(total == set(re.findall(r"^#check (\S+)$", index, re.M)), "ungrouped #check")


def compare(source, groups, selected, named, equations, displays):
    require(sha256(source.encode()).hexdigest() == claims.CURRENT_SHA, "changed UV.tex")
    anchors = claims.current_anchors(source)
    rows = {**named, **equations, **displays}
    details, refs, occurrences = [], set(), set()
    for label, checks in groups.items():
        first, last, text = passage(source, label, anchors[label][1])
        require(checks and checks <= evidence(label, named), f"theorem selection for {label}")
        labels = set(re.findall(r"\\label\{(eq:[^}]+)\}", text))
        ids = {k for k, row in displays.items() if first <= row["line_range"][0] <= last}
        targets = set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", text))
        require(not occurrences.intersection(labels | ids), f"overlapping passage at {label}")
        occurrences.update(labels | ids)
        refs.update(targets)
        details.append((label, first, last, sorted(labels | ids), sorted(targets)))
    require(len(occurrences) == 102 and len(occurrences & equations.keys()) == 7,
            "expected seven labeled and 95 unnumbered occurrences")
    require(len(refs) == 52 and refs <= anchors.keys(), "changed direct references")
    require(len(occurrences & INPUTS) == 13 and len(refs & INPUTS) == 4 and
            INPUTS <= (occurrences | refs), "changed displayed inputs")
    keys = set(groups) | occurrences | refs
    names = set().union(*(evidence(k, rows) for k in sorted(keys)))
    require(selected <= names, "unmapped supplementary type")
    return details, names


def verdict_references(rows):
    """Collect citations for proofs and counterexamples in their own environments."""
    projects = {"root": set()}
    for row in rows:
        if row["kind"] in {"assumption", "definition"}:
            continue
        if row["status"] not in {"verified", "disproved"}:
            continue
        label = row["label"]
        root = claims.theorem_references(row["lean"], label)
        companion = {p: claims.theorem_references(names, f"{label} / {p}")
                     for p, names in row.get("lean_projects", {}).items()}
        require("root" not in companion, f"reserved project name at {label}")
        cited = root.union(*companion.values())
        require(cited, f"no evidence for verdict at {label}")
        if row["status"] == "disproved":
            require(row.get("counterexample") in cited, f"missing counterexample at {label}")
        projects["root"].update(root)
        for project, names in companion.items():
            projects.setdefault(project, set()).update(names)
    return projects


def formula_references(equations, displays, catalogue):
    """Include partial evidence without promoting it to a proof of the whole display."""
    projects = {"root": set(), **{p: set() for p in claims.PROJECT_DIRS}}
    support = {project: set() for project in projects}
    for rows, key, tag in ((equations, "label", "proof_project"), (displays, "id", "project")):
        seen = set()
        for row in rows:
            label = row[key]
            require(label not in seen, f"duplicate formula occurrence {label}")
            seen.add(label)
            project = row.get(tag, "root")
            require(project in projects, f"unknown project at {label}")
            refs = claims.theorem_references(row["lean"], label)
            proofs = refs & catalogue[project]
            if row["status"] in ("verified", "partial"):
                require(proofs, f"missing theorem at {label}")
                projects[project].update(proofs)
            support[project].update(refs - projects[project])
    return projects, {p: names - projects[p] for p, names in support.items()}


def proof_check(names, support=()):
    """Use strings rather than interpreting any review text as Lean code."""
    pieces = ["import UV"]
    ordered = sorted(names)
    for i in range(0, len(ordered), 256):
        strings = ", ".join(json.dumps(n, ensure_ascii=False) for n in ordered[i:i+256])
        pieces.append(f"""
run_cmd do
  let env ← Lean.getEnv
  for label in #[{strings}] do
    unless Lean.getOriginalConstKind? env label.toName == some .thm do
      throwError "Expected a theorem at {{label}}"
""")
    # Archived entries include support definitions alongside theorems. A
    # definition must exist but cannot supply a verified row's proof witness.
    for i in range(0, len(support), 256):
        strings = ", ".join(json.dumps(n, ensure_ascii=False) for n in sorted(support)[i:i+256])
        pieces.append(f"""
run_cmd do
  let env ← Lean.getEnv
  for label in #[{strings}] do
    unless env.contains label.toName do
      throwError "Missing supporting declaration at {{label}}"
""")
    return "\n".join(pieces) + "\n"


def check_compiled(names, project, support=()):
    """Use each project's own pinned Lake environment and compiled UV import."""
    require(names, f"no theorem names to check in {project}")
    root = ROOT if project == "root" else claims.PROJECT_DIRS[project]
    program = proof_check(names, support)
    if project != "root":
        program = "import Lean\n" + program
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--stdin"], cwd=root, text=True, input=program, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ranges", action="store_true", help="print each passage and its identifiers")
    parser.add_argument("--check-compiled", action="store_true",
                        help="check all expanded root theorem references and 39 proof passages")
    parser.add_argument("--check-jordan", action="store_true",
                        help="check all expanded Jordan citations in the compiled companion")
    args = parser.parse_args()
    index = (ROOT / "FocusedComparison.lean").read_text()
    groups, selected = entry_points(index)
    current = (ROOT / "paper/current/UV.tex").read_bytes().decode()
    baseline = {row["label"]: row for row in claims.extract()["claims"]}
    data = claims.extract("paper/expanded/UV.tex", claims.EXPANDED_SHA,
                          "verification-expanded.json", baseline=baseline)
    claims.current_index(data)
    named = {r["label"]: r for r in data["claims"]}
    check_guide(index, (ROOT / "docs/named-review.md").read_text(), current, groups, named)
    displays = current_displays.check(data)
    catalogue = {"root": set(current_displays.theorem_names()),
                 **{p: claims.companion_project(p)[0] for p in claims.PROJECT_DIRS}}
    formulas_by_project, support = formula_references(data["equation_checks"], displays, catalogue)
    details, names = compare(current, groups, selected, named,
                             {r["label"]: r for r in data["equation_checks"]},
                             {r["id"]: r for r in displays})
    if args.ranges:
        for label, first, last, formulas, targets in details:
            print(f"{first}–{last}  {label}")
            print("  displays ", " ".join(formulas) or "—")
            print("  targets  ", " ".join(targets) or "—")
    revised, _ = corrected.check(data)
    print(f"{len(revised)} corrected named results, including {len(corrected.SPECS)} proved replacements")
    verdicts = named_verdicts(data["claims"])
    projects = verdict_references(data["claims"])
    print(f"{verdicts['total']} named statements, {verdicts['verified']} proved, "
          f"{len(verdicts['disproved'])} disproved, "
          f"{len(verdicts['awaiting_verdict'])} awaiting a verdict")
    for project, citations in sorted(projects.items()):
        if project != "root":
            print(f"{len(citations)} named citations in the separately audited {project} project")
    if args.check_compiled:
        # Send one batch per 256 names in one process. Repeated dependencies
        # across named verdicts and the focused proof passages count once.
        corrected.contracts()
        import edition
        extra = edition.edition(data, displays)[3]
        print(f"Checking {len(extra)} edition theorem references in the root batch")
        combined = names | projects["root"] | extra | formulas_by_project["root"]
        check_compiled(combined, "root", support["root"])
        print(f"Resolved {len(support['root'])} other root formula references separately")
        print(f"Checked {len(combined)} distinct root theorem references, including "
              f"{len(projects['root'])} cited by named verdicts, "
              f"{len(formulas_by_project['root'])} by formula reviews and {len(names)} "
              "in the focused comparison, with overlaps")
    if args.check_jordan:
        companions = projects.get("jordan", set()) | formulas_by_project["jordan"]
        check_compiled(companions, "jordan", support["jordan"])
        print(f"Resolved {len(support['jordan'])} other Jordan formula references separately")
        print(f"Checked {len(companions)} theorem citations in the Jordan companion")
    print(f"39 reviewed proof mappings from {BASE[:7]} with {len(selected)} selected theorem types")
    print("89 displayed results (7 labeled, 82 unnumbered) and 13 displayed inputs")
    print("52 distinct direct reference targets (48 proved, 4 inputs), with overlaps")
    print(f"{len(names)} distinct Lean theorem references across these records")


if __name__ == "__main__":
    main()
