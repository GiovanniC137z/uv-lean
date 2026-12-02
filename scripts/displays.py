#!/usr/bin/env python3
"""Check every unnumbered display against its exact manuscript and proof ledger.

This is a source/statement correspondence check. A covered classification is
review evidence, not a substitute for compilation and the transitive axiom
audit. The optional strict completeness gate rejects external dependencies,
partial proofs, and corrections rather than treating them as assumptions.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from claims import SOURCE_SHA, companion_project
from equations import declarations
from audit import theorem_names

ROOT = Path(__file__).resolve().parents[1]
CLASSES = {
    "covered": "The displayed conclusion has a reviewed formal proof mapping.",
    "definition_or_hypothesis": "Notation, convention, or an explicit input; not a proof success.",
    "gap": "The literal conclusion has not been formally proved.",
    "external_dependency": "A cited reconstruction/scattering result remains outside the compiled proof closure.",
    "false_or_needs_correction": "A concrete correction or convention is required.",
}


def extract(text):
    labels = list(re.finditer(r"\\label\{([^}]+)\}", text))
    found = []
    # A TeX array row separator such as \\[-2pt] is not a math delimiter.
    for match in re.finditer(r"(?<!\\)\\\[(.*?)(?<!\\)\\\]", text, re.S):
        found.append((match.start(), match.end(), "display", match.group(1)))
    pattern = r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}(.*?)\\end\{\1\}"
    for match in re.finditer(pattern, text, re.S):
        if r"\label{" not in match.group(2):
            found.append((match.start(), match.end(), match.group(1), match.group(2)))
    result = []
    for index, (start, end, environment, body) in enumerate(sorted(found), 1):
        preceding = [m for m in labels if m.start() < start]
        result.append({
            "id": f"unnumbered-{index:03d}",
            "line_range": [text.count("\n", 0, start) + 1, text.count("\n", 0, end) + 1],
            "environment": environment,
            "source_anchor": preceding[-1].group(1) if preceding else None,
            "tex": body.strip(),
        })
    return result


def check():
    raw = (ROOT / "paper/UV.tex").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise SystemExit("Unnumbered display source differs from the pinned manuscript")
    expected = extract(raw.decode())
    data = json.loads((ROOT / "display-coverage.json").read_text())
    if data.get("schema_version") != 1 or data.get("source") != {
        "path": "paper/UV.tex", "sha256": SOURCE_SHA, "unnumbered_displays": len(expected)
    }:
        raise SystemExit("Stale unnumbered-display provenance")
    rows = data.get("displays", [])
    fields = ["id", "line_range", "environment", "source_anchor", "tex"]
    if [{k: row.get(k) for k in fields} for row in rows] != expected:
        raise SystemExit("The ledger must reproduce every unnumbered display exactly once in source order")
    known = {"root": declarations(ROOT)}
    proved = {"root": set(theorem_names())}
    for row in rows:
        identity = row["id"]
        if row.get("classification") not in CLASSES:
            raise SystemExit("Invalid display classification: " + identity)
        external = row.get("external_dependency", False)
        if type(external) is not bool:
            raise SystemExit("Invalid display external-dependency flag: " + identity)
        if external and row["classification"] not in {"external_dependency", "gap"}:
            raise SystemExit("External display obligation cannot be counted as covered or an input: " + identity)
        if not isinstance(row.get("justification"), str) or not row["justification"].strip():
            raise SystemExit("Missing display scope assessment: " + identity)
        refs = row.get("lean_references")
        if not isinstance(refs, list) or any(not isinstance(r, str) for r in refs):
            raise SystemExit("Invalid display proof reference list: " + identity)
        if len(refs) != len(set(refs)):
            raise SystemExit("Duplicate display references: " + identity)
        project = row.get("proof_project", "root")
        if project not in known:
            if project != "jordan":
                raise SystemExit("Unknown display proof project: " + project)
            known[project] = declarations(ROOT / project)
            proved[project], _ = companion_project(project)
        missing = {r for r in refs if r.startswith("UV.")} - known[project]
        if missing:
            raise SystemExit(f"Unknown UV declarations for {identity}: {sorted(missing)}")
        if row["classification"] == "covered" and not (set(refs) & proved[project]):
            raise SystemExit("Covered display has no public UV proof reference: " + identity)
    return data


def markdown(data):
    rows = data["displays"]
    counts = Counter(row["classification"] for row in rows)
    lines = [
        "# Unnumbered display coverage", "",
        "Generated by `python3 scripts/displays.py --write` from `display-coverage.json`.", "",
        f"All {len(rows)} unnumbered displayed expressions in the unchanged manuscript are inventoried. "
        "They overlap with the labeled-equation and named-result proofs; they are not additional independent theorems. "
        "Definitions and explicit physical assumptions are not counted as proof successes.", "",
        "The parser distinguishes a math delimiter from an array row spacing instruction. "
        "It checks exact formula text, environment, line range, source anchor and source hash.", "",
        "| Classification | Count | Meaning |", "| --- | ---: | --- |",
    ]
    for key, meaning in CLASSES.items():
        lines.append(f"| `{key}` | {counts[key]} | {meaning} |")
    unresolved = [row for row in rows if row["classification"] not in {"covered", "definition_or_hypothesis"}]
    lines += ["", "## Exact remaining obligations", ""]
    if unresolved:
        for row in unresolved:
            lines += [f"### {row['id']}: {row['source_anchor']}", "", row["justification"], ""]
    else:
        lines += ["No unnumbered display is classified as an unresolved proof obligation.", ""]
    lines += [
        "## All unnumbered displays", "",
        "| Display | Source anchor | Classification | Formal references and scope |",
        "| --- | --- | --- | --- |",
    ]
    for row in rows:
        refs = "; ".join(f"`{r}`" for r in row["lean_references"])
        if row.get("proof_project", "root") == "jordan":
            refs = "**Jordan companion**: " + refs
        scope = row["justification"].replace("|", "\\|")
        if refs:
            scope += " References: " + refs + "."
        lines.append(f"| {row['id']} | {row['source_anchor']} | {row['classification']} | {scope} |")
    lines += ["", "`--check-compiled` resolves every cited constant in its own pinned Lean environment. "
              "The independent transitive axiom audit checks proof dependencies. "
              "`--require-complete` fails whenever an unresolved or external dependency remains; "
              "a successful source inventory alone is not an all-mathematics verification certificate."]
    return "\n".join(lines) + "\n"


def check_compiled_project(names, project):
    directory = ROOT if project == "root" else ROOT / project
    generated = directory / ".lake/UVDisplayReferences.lean"
    generated.parent.mkdir(exist_ok=True)
    message = f"UV display references passed: {len(names)} constants"
    generated.write_text(
        "import UV\nimport Lean\n\nrun_cmd do\n  let env ← Lean.getEnv\n"
        "  for name in #[" + ", ".join("`" + n for n in names) + "] do\n"
        '    unless env.contains name do throwError "Missing display reference {name}"\n'
        f'  Lean.logInfo "{message}"\n'
    )
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                          str(generated.relative_to(directory))], cwd=directory, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (directory / ".lake/uv-display-references.log").write_text(run.stdout)
    if run.returncode or message not in run.stdout:
        raise SystemExit("Compiled display reference check failed:\n" + run.stdout)
    print("PASS: " + project + ": " + message)


def check_compiled(data, selected):
    references = {"root": set(), "jordan": set()}
    for row in data["displays"]:
        references[row.get("proof_project", "root")].update(row["lean_references"])
    for project, names in references.items():
        if names and selected in {"all", project}:
            check_compiled_project(sorted(names), project)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-compiled", action="store_true")
    parser.add_argument("--project", choices=["all", "root", "jordan"], default="all")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    data = check()
    expected = markdown(data)
    target = ROOT / "docs/display-coverage.md"
    if args.write:
        target.write_text(expected)
    elif not target.exists() or target.read_text() != expected:
        raise SystemExit("Stale display report; run python3 scripts/displays.py --write")
    counts = Counter(row["classification"] for row in data["displays"])
    print(f"PASS: {len(data['displays'])} unnumbered displays; {dict(sorted(counts.items()))}; exact source and references")
    if args.check_compiled:
        check_compiled(data, args.project)
    unresolved = [row["id"] for row in data["displays"]
                  if row["classification"] not in {"covered", "definition_or_hypothesis"}]
    if args.require_complete and unresolved:
        raise SystemExit("INCOMPLETE: unresolved display obligations: " + ", ".join(unresolved))


if __name__ == "__main__":
    main()
