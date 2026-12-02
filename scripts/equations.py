#!/usr/bin/env python3
"""Validate the exhaustive labeled-equation coverage ledger and render its report.

This checks provenance, completeness, declaration references and classifications.
The mathematical scope assessments are explicit review records; this script does
not replace either pinned Lean build or the transitive axiom audits.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from audit import code_only, theorem_names
from claims import SOURCE_SHA, companion_project, extract


ROOT = Path(__file__).resolve().parents[1]
CLASSES = {
    "covered": "The displayed mathematical conclusion is supported by the cited proofs.",
    "conditional_scope": "A substantial component or a restricted scope is proved; the exact remaining obligation is stated.",
    "gap": "The displayed conclusion has not been established in Lean; nearby support is not counted as a proof.",
    "definition_or_hypothesis": "This fixes notation, a convention, or an input assumption; it is not counted as a proved finding.",
    "false_or_needs_correction": "The review identifies a concrete mathematical correction; see the entry.",
}


def declarations(directory):
    result = set()
    for path in sorted((directory / "UV").glob("*.lean")):
        source = code_only(path.read_text())
        namespaces = re.findall(r"^namespace\s+(\S+)", source, re.M)
        if len(namespaces) != 1:
            raise SystemExit(f"Ambiguous declaration namespace: {path}")
        for match in re.finditer(r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([\w'.]+)", source):
            prefix = source[:match.start()].rsplit("\n", 1)[-1]
            if re.search(r"\bprivate\s+$", prefix):
                continue  # Lean gives private declarations a mangled compiled name.
            result.add(namespaces[0] + "." + match.group(1))
    return result


def check():
    data = json.loads((ROOT / "equation-coverage.json").read_text())
    if data.get("schema_version") != 1:
        raise SystemExit("Unsupported equation coverage schema")
    raw = (ROOT / "paper" / "UV.tex").read_bytes()
    text = raw.decode("utf-8")
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise SystemExit("Equation source differs from the pinned manuscript")
    expected = [
        {"label": m.group(1), "line": text.count("\n", 0, m.start()) + 1}
        for m in re.finditer(r"\\label\{(eq:[^}]+)\}", text)
    ]
    if len(expected) != len({e["label"] for e in expected}):
        raise SystemExit("Duplicate equation labels in the manuscript")
    named = extract()
    provenance = {
        "path": "paper/UV.tex", "sha256": SOURCE_SHA,
        "line_count": len(text.splitlines()), "equation_labels": len(expected),
        "named_mathematical_results": sum(c["kind"] not in {"definition", "assumption"}
                                          for c in named["claims"]),
    }
    if data.get("source") != provenance:
        raise SystemExit("Equation provenance record is stale")
    entries = data.get("equations", [])
    if [{"label": e.get("label"), "line": e.get("line")} for e in entries] != expected:
        raise SystemExit("Equation ledger must contain every source label exactly once, in source order")
    known = {"root": declarations(ROOT)}
    proved = {"root": set(theorem_names())}
    adjacent = data.get("adjacent_findings", [])
    if not isinstance(adjacent, list):
        raise SystemExit("Adjacent findings must be a list")
    ids = set()
    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    for e in adjacent:
        identifier = e.get("id")
        if not isinstance(identifier, str) or not identifier or identifier in ids:
            raise SystemExit("Missing or duplicate adjacent-finding identifier")
        ids.add(identifier)
        if e.get("source_anchor") not in labels:
            raise SystemExit(f"Unknown adjacent source anchor: {identifier}")
        span = e.get("line_range", [e.get("line"), e.get("line")])
        if not isinstance(span, list) or len(span) != 2 or any(type(x) is not int for x in span):
            raise SystemExit(f"Invalid adjacent source range: {identifier}")
        if not 1 <= span[0] <= span[1] <= provenance["line_count"]:
            raise SystemExit(f"Adjacent source range is outside the manuscript: {identifier}")
    for e in entries + adjacent:
        label = e.get("label", e.get("id"))
        if e.get("classification") not in CLASSES:
            raise SystemExit(f"Unknown classification: {label}")
        external = e.get("external_dependency", False)
        if type(external) is not bool:
            raise SystemExit(f"Invalid external-dependency flag: {label}")
        if external and e["classification"] not in {"gap", "conditional_scope"}:
            raise SystemExit(f"External proof obligation cannot be counted as covered or an input: {label}")
        if not isinstance(e.get("justification"), str) or not e["justification"].strip():
            raise SystemExit(f"Missing scope explanation: {label}")
        project = e.get("proof_project", "root")
        if project not in known:
            if project != "jordan":
                raise SystemExit(f"Unknown proof project: {project}")
            proved[project], _ = companion_project(project)
            known[project] = declarations(ROOT / project)
        refs = e.get("lean_references")
        if not isinstance(refs, list) or any(not isinstance(r, str) for r in refs):
            raise SystemExit(f"Invalid declaration reference list: {label}")
        if len(refs) != len(set(refs)):
            raise SystemExit(f"Duplicate declaration references: {label}")
        if set(refs) - known[project]:
            raise SystemExit(f"Unknown declaration in {label}: {sorted(set(refs) - known[project])}")
        if e["classification"] == "covered" and not set(refs) & proved[project]:
            raise SystemExit(f"Covered equation has no public proof reference: {label}")
    return data


def markdown(data):
    counts = Counter(e["classification"] for e in data["equations"])
    provenance = data["source"]
    lines = [
        "# Complete labeled-equation coverage", "",
        "Generated by `python3 scripts/equations.py --write` from `equation-coverage.json`.", "",
        f"This ledger reviews all {provenance['equation_labels']} distinct equation labels in the unchanged "
        f"{provenance['line_count']:,}-line manuscript. "
        f"It complements the {provenance['named_mathematical_results']} named-result inventory "
        "and the four earlier supplemental targets. "
        "Equations overlap with named results and with one another; these counts are not independent theorem counts.", "",
        "The ledger records exact scope. Definitions and source assumptions are not proof successes. "
        "A supporting theorem with stronger hypotheses does not close an unrestricted source claim. "
        "The review also considers adjacent prose, but the 326-label completeness check is not a mechanical "
        "enumeration of every sentence in the manuscript.", "",
        "| Classification | Count | Meaning |", "| --- | ---: | --- |",
    ]
    for status, description in CLASSES.items():
        lines.append(f"| `{status}` | {counts[status]} | {description} |")
    lines += ["", "## Remaining obligations", "",
              "Every unresolved entry below also appears, with its precise supporting references, in the full ledger.", "",
              "| Source label | Status | Remaining obligation and existing support |",
              "| --- | --- | --- |"]
    for e in data["equations"]:
        if e["classification"] not in {"covered", "definition_or_hypothesis"}:
            explanation = e["justification"].replace("|", "\\|")
            lines.append(f"| [{e['label']}](../paper/UV.tex#L{e['line']}) | {e['classification']} | {explanation} |")
    if data.get("adjacent_findings"):
        lines += ["", "## Additional findings in adjacent prose", "",
                  "These separately reviewed assertions have no distinct equation label. "
                  f"They are not added to the {provenance['equation_labels']}-equation totals, and a covered neighboring equation "
                  "does not imply that these additional assertions are proved.", "",
                  "| Finding | Source anchor | Status | Lean support and remaining obligation |",
                  "| --- | --- | --- | --- |"]
        for e in data["adjacent_findings"]:
            line = e.get("line", e.get("line_range", [None])[0])
            explanation = e["justification"].replace("|", "\\|")
            refs = "; ".join(f"`{r}`" for r in e["lean_references"])
            if refs:
                explanation += " Support: " + refs + "."
            lines.append(f"| {e['id']} | [{e['source_anchor']}](../paper/UV.tex#L{line}) | {e['classification']} | {explanation} |")
    lines += ["", "## All labeled equations", "",
              "References resolve in the root Lean 4.24.0 project unless the Jordan companion is explicitly shown. "
              "The companion is independently compiled with Lean 4.32.2; no proof objects are transported between versions.", "",
              "| Source label | Status | Lean declarations | Scope assessment |",
              "| --- | --- | --- | --- |"]
    for e in data["equations"]:
        refs = "; ".join(f"`{r}`" for r in e["lean_references"]) or "—"
        if e.get("proof_project", "root") != "root":
            refs = "**Jordan companion**: " + refs
        explanation = e["justification"].replace("|", "\\|")
        anchor = e["label"].replace(":", "-")
        lines.append(f'| <a name="{anchor}"></a>[{e["label"]}](../paper/UV.tex#L{e["line"]}) | {e["classification"]} | {refs} | {explanation} |')
    lines += ["", "The checker validates the source hash, exact label and line coverage, declaration names, "
              "and a public proof reference for each covered entry. The separate Lean builds and transitive "
              "axiom audits validate the actual proof terms. Scope matching remains an explicit, reviewable "
              "assessment recorded in this file and the named-result inventory."]
    return "\n".join(lines) + "\n"


def check_compiled(data, selected="all"):
    """Resolve every cited constant in its own compiled pinned environment."""
    references = {"root": set(), "jordan": set()}
    for entry in data["equations"] + data.get("adjacent_findings", []):
        references[entry.get("proof_project", "root")].update(entry["lean_references"])
    for project, names in references.items():
        if not names or selected not in {"all", project}:
            continue
        directory = ROOT if project == "root" else ROOT / project
        generated = directory / ".lake" / "UVEquationReferences.lean"
        generated.parent.mkdir(exist_ok=True)
        message = f"UV equation references passed: {len(names)} constants"
        generated.write_text(
            "import UV\nimport Lean\n\n"
            "-- Generated reference-resolution check; actual proofs are audited separately.\n"
            "run_cmd do\n  let env ← Lean.getEnv\n"
            "  for name in #[" + ", ".join("`" + name for name in sorted(names)) + "] do\n"
            '    unless env.contains name do throwError "Missing equation reference {name}"\n'
            f'  Lean.logInfo "{message}"\n'
        )
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
             str(generated.relative_to(directory))], cwd=directory, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        (directory / ".lake" / "uv-equation-references.log").write_text(run.stdout)
        if run.returncode or message not in run.stdout:
            raise SystemExit(f"Compiled equation reference check failed in {project}:\n{run.stdout}")
        print(f"PASS: {project} compiled environment resolves all {len(names)} cited constants")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-compiled", action="store_true",
                        help="also resolve every reference in the built pinned Lean environments")
    parser.add_argument("--project", choices=["all", "root", "jordan"], default="all",
                        help="compiled environment to check (default: both projects)")
    args = parser.parse_args()
    data = check()
    target = ROOT / "docs" / "equation-coverage.md"
    rendered = markdown(data)
    if args.write:
        target.write_text(rendered)
    elif not target.exists() or target.read_text() != rendered:
        raise SystemExit("Stale equation coverage report; run python3 scripts/equations.py --write")
    counts = Counter(e["classification"] for e in data["equations"])
    print(f"PASS: {len(data['equations'])} equation labels; {dict(sorted(counts.items()))}; exact source hash and proof references")
    if args.check_compiled:
        check_compiled(data, args.project)


if __name__ == "__main__":
    main()
