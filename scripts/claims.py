#!/usr/bin/env python3
"""Reproduce the complete inventory of labeled theorem-like source environments."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SOURCE_SHA = "7e9a9aca1a1f2d757ce99614c50e9a05662ca05c969253af29cb3c40d2d9a340"
EXPANDED_SHA = "7fbb35caa918db933d18415bcaf706a97574122dcdb4402223f5abad6eeda011"
CURRENT_SHA = "cc9e923a68c5a8cd497f50ff6942dde43711d7027e760402bb4c3934003c1e18"
PROJECT_DIRS = {"jordan": ROOT / "jordan"}
PROJECT_PINS = {
    "jordan": {
        "toolchain": "leanprover/lean4:v4.32.2",
        "dependencies": {
            "mathlib": "905b95818eb32af7874a58b427f50c1711a5e96c",
            "schoenflies-lean": "05a43d29cde026618777db3d4e4316204ccca237",
        },
    },
}


def companion_project(name):
    """Read a separately compiled proof project's own theorem inventory.

    This validates source references, not proof transport: each project's
    complete build and transitive axiom audit must run with its own toolchain.
    The root audit and its theorem set remain independent and unchanged.
    """
    if name not in PROJECT_DIRS:
        raise SystemExit(f"Unknown Lean proof project: {name}")
    directory = PROJECT_DIRS[name]
    if not directory.is_dir():
        raise SystemExit(f"Missing Lean proof project: {name}")
    toolchain = (directory / "lean-toolchain").read_text().strip()
    config = tomllib.loads((directory / "lakefile.toml").read_text())
    dependencies = {entry["name"]: entry.get("rev") for entry in config.get("require", [])}
    actual = {"toolchain": toolchain, "dependencies": dependencies}
    if actual != PROJECT_PINS[name]:
        raise SystemExit(f"Changed toolchain/dependency pins for Lean project {name}: {actual}")
    manifest = json.loads((directory / "lake-manifest.json").read_text())
    locked = {entry["name"].strip("«»"): entry.get("rev")
              for entry in manifest.get("packages", [])}
    if any(locked.get(dep) != rev for dep, rev in actual["dependencies"].items()):
        raise SystemExit(f"Changed locked dependency revisions for Lean project {name}")
    script = directory / "scripts" / "audit.py"
    if not script.is_file():
        raise SystemExit(f"Missing theorem inventory for Lean project {name}")
    spec = importlib.util.spec_from_file_location(f"uv_claim_project_{name}", script)
    if spec is None or spec.loader is None:
        raise SystemExit(f"Cannot load theorem inventory for Lean project {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return set(module.theorem_names()), actual


def theorem_references(refs, location):
    if not isinstance(refs, list) or any(not isinstance(ref, str) for ref in refs):
        raise SystemExit(f"Expected theorem-name list in {location}")
    if len(set(refs)) != len(refs):
        raise SystemExit(f"Duplicate theorem references in {location}")
    return set(refs)


def review_blocks(source, claims):
    """Locate all prose blocks, including derivations outside numbered results."""
    pattern = re.compile(r"^\\(section|subsection|subsubsection|paragraph|subparagraph)\*?\{", re.M)
    braces = re.compile(r"\\[{}]|[{}]")
    matches = list(pattern.finditer(source))
    headings = [(1, "frontmatter", "Front matter and abstract")]
    for match in matches:
        depth = 1
        end = match.end()
        for token in braces.finditer(source, end):
            if token.group() == "{":
                depth += 1
            elif token.group() == "}":
                depth -= 1
                if depth == 0:
                    end = token.start()
                    break
        if depth != 0:
            raise SystemExit("Unclosed expanded manuscript heading")
        headings.append((source.count("\n", 0, match.start()) + 1, match.group(1),
                         " ".join(source[match.end():end].split())))
    end_lines = [start - 1 for start, _, _ in headings[1:]] + [len(source.splitlines())]
    blocks = []
    for (start, kind, title), end in zip(headings, end_lines, strict=True):
        blocks.append({
            "kind": kind,
            "title_tex": title,
            "start_line": start,
            "end_line": end,
            "claim_labels": [
                c["label"] for c in claims if start <= c["source_line"] <= end
            ],
        })
    return blocks


def equation_section_hashes(source):
    """Identify a display together with all text up to the next manuscript heading."""
    sections = re.split(r"(?=^\\(?:subsubsection|subsection|section|subparagraph|paragraph)\*?\{)",
                        source, flags=re.M)
    hashes = {}
    for section in sections:
        digest = hashlib.sha256(section.strip().encode()).hexdigest()
        for label in re.findall(r"\\label\{(eq:[^}]+)\}", section):
            if label in hashes:
                raise SystemExit(f"Duplicate equation label: {label}")
            hashes[label] = digest
    return hashes


def reviewed_archive_equation(label, digest, sections, archived):
    if not isinstance(digest, str) or any(section.get(label) != digest for section in sections):
        raise SystemExit(f"Review the changed manuscript section before reusing its proof: {label}")
    row = archived[label]
    status = {"covered": "verified", "definition_or_hypothesis": "definition_or_hypothesis"}
    if row["classification"] not in status or row.get("external_dependency"):
        raise SystemExit(f"Archived equation has an open proof obligation: {label}")
    return {"status": status[row["classification"]], "scope": row["justification"],
            "lean": row["lean_references"], "proof_project": row.get("proof_project", "root"),
            "archive_section_sha256": digest}


def input_rows(data, positions, sections, proofs, archived):
    """Explicit inputs have no proof credit. Pin each to its own reviewed context."""
    for label, note in data.items():
        if label in proofs or label not in positions:
            raise SystemExit(f"Unknown or already mapped input: {label}")
        prior = archived.get(label)
        if prior and (prior["classification"] != "definition_or_hypothesis"
                      or prior.get("external_dependency")):
            raise SystemExit(f"Cannot demote an archived finding to an input: {label}")
        if (set(note) != {"section_sha256", "scope"} or not note["scope"].strip()
                or not note["section_sha256"] or note["section_sha256"] != sections.get(label)):
            raise SystemExit(f"Review the changed input and its section: {label}")
        yield {"label": label, "source_line": positions[label], "status": "definition_or_hypothesis",
               "scope": note["scope"], "lean": [], "section_sha256": note["section_sha256"]}


def equation_checks(source, names):
    """Track checked mathematical statements anchored at exact source equations."""
    notes = json.loads((ROOT / "verification-equations.json").read_text())
    positions = {}
    for match in re.finditer(r"\\label\{(eq:[^}]+)\}", source):
        label = match.group(1)
        if label in positions:
            raise SystemExit(f"Duplicate equation label: {label}")
        positions[label] = source.count("\n", 0, match.start()) + 1
    checks = []
    if any("archive_section_sha256" in note for note in notes.values()):
        from equations import check as check_archived
        archived = {row["label"]: row for row in check_archived()["equations"]}
        sections = [equation_section_hashes(text) for text in
                    ((ROOT / "paper/UV.tex").read_text(), source, (ROOT / "paper/current/UV.tex").read_text())]
    for label, note in notes.items():
        if set(note) == {"archive_section_sha256"}:
            if label not in positions or label not in archived:
                raise SystemExit(f"Missing equation in the reviewed editions: {label}")
            row = reviewed_archive_equation(label, note["archive_section_sha256"], sections, archived)
            checks.append({"label": label, "source_line": positions[label], **row})
            continue
        if label not in positions or set(note) != {"status", "scope", "lean"}:
            raise SystemExit(f"Invalid expanded equation mapping: {label}")
        if note["status"] not in {"verified", "partial"} or not note["scope"].strip():
            raise SystemExit(f"Invalid equation coverage status or scope: {label}")
        refs = theorem_references(note["lean"], label)
        if not refs or refs - names:
            raise SystemExit(f"Missing or unknown Lean equation evidence: {label}")
        checks.append({"label": label, "source_line": positions[label], **note})
    inputs = json.loads((ROOT / "verification-inputs.json").read_text())
    original = json.loads((ROOT / "equation-coverage.json").read_text())
    current = (ROOT / "paper/current/UV.tex").read_text()
    checks.extend(input_rows(inputs, positions, equation_section_hashes(current), notes,
                             {r["label"]: r for r in original["equations"]}))
    return sorted(checks, key=lambda c: c["source_line"])


def extract(source_name="paper/UV.tex", source_sha=SOURCE_SHA,
            notes_name="verification.json", baseline=None):
    source = ROOT / source_name
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != source_sha:
        raise SystemExit(f"{source_name} differs from the uploaded document; update provenance explicitly")
    text = raw.decode()
    notes = json.loads((ROOT / notes_name).read_text())
    pattern = re.compile(
        r"\\begin\{(theorem|proposition|lemma|corollary|assumption|definition)\}"
        r"(?:\[([^\]]*)\])?\s*\\label\{([^}]+)\}"
    )
    claims = []
    for match in pattern.finditer(text):
        kind, title, label = match.groups()
        end = text.index(r"\end{" + kind + "}", match.end())
        record = {
            "label": label, "kind": kind, "title_tex": " ".join((title or "").split()),
            "source_line": text.count("\n", 0, match.start()) + 1,
            "statement_tex": text[match.end():end].strip(),
            "status": "assumption" if kind == "assumption" else
                      "definition" if kind == "definition" else "pending",
            "lean": [],
            "lean_projects": {},
            "scope": "Not yet formalized.",
        }
        entry = notes.get(label, {})
        if not isinstance(entry, dict) or set(entry) - {"status", "scope", "lean", "lean_projects", "counterexample"}:
            raise SystemExit(f"Verification fields may not override source provenance in {notes_name}: {label}")
        record.update(entry)
        if baseline is not None:
            if kind == "assumption" and not entry:
                record["scope"] = "Explicit source assumption. Conclusions using it remain conditional."
            if kind == "definition" and not entry:
                record["scope"] = "Source definition. Its uses are audited with the corresponding results."
            previous = baseline.get(label)
            record["statement_change"] = (
                "new" if previous is None else
                "unchanged" if previous["kind"] == kind and
                previous["statement_tex"].split() == record["statement_tex"].split() else
                "revised"
            )
        claims.append(record)
    starts = re.findall(r"\\begin\{(?:theorem|proposition|lemma|corollary|assumption|definition)\}", text)
    if len(starts) != len(claims):
        raise SystemExit("An environment was not inventoried")
    labels = {c["label"] for c in claims}
    if len(labels) != len(claims):
        raise SystemExit(f"Duplicate claim labels in {source_name}")
    if set(notes) - labels:
        raise SystemExit(f"Unknown source labels: {set(notes) - labels}")
    from audit import theorem_names
    names = set(theorem_names())
    project_names, project_pins = {}, {}
    for c in claims:
        if c["status"] not in {"partial", "pending", "assumption", "definition", "verified", "disproved"}:
            raise SystemExit(f"Unknown status for {c['label']}")
        if c["kind"] in {"assumption", "definition"}:
            if c["status"] != c["kind"]:
                raise SystemExit(f"Source input cannot be counted as a proved result: {c['label']}")
        elif c["status"] in {"assumption", "definition"}:
            raise SystemExit(f"Source result cannot be reclassified as an input: {c['label']}")
        if theorem_references(c["lean"], c["label"]) - names:
            raise SystemExit(f"Unknown Lean theorem in {c['label']}")
        projects = c["lean_projects"]
        if not isinstance(projects, dict):
            raise SystemExit(f"Expected Lean proof-project map in {c['label']}")
        for project, refs in projects.items():
            if project not in project_names:
                project_names[project], project_pins[project] = companion_project(project)
            if not refs:
                raise SystemExit(f"Empty proof-project evidence in {c['label']}: {project}")
            if theorem_references(refs, f"{c['label']} / {project}") - project_names[project]:
                raise SystemExit(f"Unknown Lean theorem in {c['label']} / {project}")
        if c["status"] == "disproved":
            witness = c.get("counterexample")
            if not isinstance(witness, str) or not (
                witness in c["lean"] or any(witness in refs for refs in projects.values())
            ):
                raise SystemExit(f"Disproved result requires a cited counterexample theorem: {c['label']}")
        elif "counterexample" in c:
            raise SystemExit(f"Counterexample verdict requires disproved status: {c['label']}")
        if c["status"] in {"verified", "partial"} and not (c["lean"] or projects):
            raise SystemExit(f"Unsupported proof status for {c['label']}")
    result = {"source": source_name, "sha256": source_sha,
              "project_pins": dict(sorted(project_pins.items())), "claims": claims}
    if baseline is not None:
        result["review_blocks"] = review_blocks(text, claims)
        result["equation_checks"] = equation_checks(text, names)
    return result


def markdown(data):
    expanded = data["source"] != "paper/UV.tex"
    counts = {}
    for c in data["claims"]:
        counts[c["status"]] = counts.get(c["status"], 0) + 1
    lines = [
        "# Expanded manuscript claim inventory" if expanded else "# Source claim inventory", "",
        "Generated by `python3 scripts/claims.py --write` from the unchanged upload.", "",
        "A **partial** entry means only the stated component is checked. It does not certify the complete source result.", "",
        f"{len(data['claims'])} environments: " + ", ".join(f"{v} {k}" for k, v in sorted(counts.items())) + ".", "",
        "| Source label | Result | Status | Checked scope and remaining work |",
        "| --- | --- | --- | --- |",
    ]
    if expanded:
        lines[4:4] = [
            "**[Corrected edition](corrected-named.md)** · All 199 named results have proofs after "
            "two explicit changes of hypothesis. The table here preserves the original wording and verdicts.", "",
            "This inventory covers labeled theorem-like environments in the expanded upload. "
            "Matching labels or statement text alone do not establish correspondence with the archived proof. "
            "See [checked equations](equations-expanded.md) for equation-level proofs and "
            "[expanded scope](expanded-scope.md) for the remaining work.", "",
        ]
    for c in data["claims"]:
        title = c["title_tex"].replace("|", "\\|")
        scope = c["scope"].replace("|", "\\|")
        if c["status"] == "disproved":
            scope = f"Counterexample: `{c['counterexample']}`. {scope}"
        if c["lean_projects"]:
            links = ", ".join(f"[{name}](../{name}/)" for name in sorted(c["lean_projects"]))
            scope += f" Independent proof project: {links}."
        if expanded:
            scope = f"{c['statement_change'].capitalize()} statement. {scope}"
        lines.append(
            f"| [{c['label']}](../{data['source']}#L{c['source_line']}) | {title} | {c['status']} | {scope} |"
        )
    if data["project_pins"]:
        lines += ["", "Companion proof projects are built and audited separately; compiled proofs are not transported across Lean versions."]
        for name, pins in data["project_pins"].items():
            dependencies = "; ".join(f"{dep} `{rev}`" for dep, rev in pins["dependencies"].items())
            lines += ["", f"- [{name}](../{name}/): `{pins['toolchain']}`; {dependencies}."]
    return "\n".join(lines) + "\n"


def equations_markdown(data):
    lines = [
        "# Expanded manuscript equation checks", "",
        "Equation-level proofs are recorded separately from the named-result total. "
        "The scope of each entry follows its cited Lean statements.", "",
        "| Source equation | Status | Checked scope |",
        "| --- | --- | --- |",
    ]
    for c in data["equation_checks"]:
        location = f"[{c['label']}](../{data['source']}#L{c['source_line']})"
        scope = c["scope"].replace("|", "\\|")
        if "archive_section_sha256" in c:
            anchor = c["label"].replace(":", "-")
            scope += f" [Reviewed {c['proof_project']} references](equation-coverage.md#{anchor})."
        lines.append(f"| {location} | {c['status']} | {scope} |")
    return "\n".join(lines) + "\n"


def current_anchors(source):
    """Capture complete named statements and numbered displays, including nested labels."""
    environments = {"theorem", "proposition", "lemma", "corollary", "assumption", "definition",
                    "equation", "align", "alignat", "gather", "multline", "eqnarray"}
    frames = []
    anchors = {}
    line = 1
    cursor = 0
    for match in re.finditer(r"\\(begin|end|label)\{([^}]+)\}", source):
        tag, value = match.groups()
        line += source.count("\n", cursor, match.start())
        cursor = match.start()
        if tag == "begin" and value in environments:
            frames.append((value, match.start(), []))
        elif tag == "label" and frames:
            frames[-1][2].append((value, line))
        elif tag == "end" and value in environments:
            kind, start, labels = frames.pop()
            if value != kind:
                raise SystemExit(f"Unbalanced source environment at line {line}")
            for label, location in labels:
                if label in anchors:
                    raise SystemExit(f"Duplicate source anchor: {label}")
                anchors[label] = (location, source[start:match.end()])
    if frames:
        raise SystemExit("Unclosed source environment")
    return anchors


def current_index(expanded):
    filename = "paper/current/UV.tex"
    raw = (ROOT / filename).read_bytes()
    if hashlib.sha256(raw).hexdigest() != CURRENT_SHA:
        raise SystemExit(f"Changed current upload: {filename}")
    text = raw.decode()
    current = current_anchors(text)
    previous = current_anchors((ROOT / expanded["source"]).read_text())
    if {k: v[1] for k, v in previous.items()} != {k: v[1] for k, v in current.items()}:
        raise SystemExit("A named statement or numbered display changed; review its proof mapping")
    equations = set(re.findall(r"\\label\{(eq:[^}]+)\}", text))
    if equations != {key for key in current if key.startswith("eq:")}:
        raise SystemExit("Equation label outside a captured display")
    claims = expanded["claims"]
    checks = expanded["equation_checks"]
    lines = [
        "# Historical comparison source index", "",
        "[December 30 edition](edition-index.md) · The [corrected index](corrected-named.md) lists the 197 unchanged results and the two "
        "proved replacements. The original statements and counterexamples remain below.", "",
        f"The uploaded [UV.tex](../{filename}) has SHA-256 `{CURRENT_SHA}`.", "",
        f"All {len(claims)} named environments and all {len(equations)} equation labels "
        "match their complete TeX environments in the pinned expanded edition byte for byte. "
        "The links below locate the statements in the current upload. The proof inventories "
        "describe the precise Lean scope and hypotheses. The source comparison checks neither "
        "the surrounding prose nor changes in the meaning of external definitions.", "",
    ]
    lines += ["[Individual unnumbered displays and their review status](displays-expanded.md)", "",
              "## Named environments", "", "[Proofs, assumptions and open work](claims-expanded.md)", "",
              "| Current manuscript | Inventory status |", "| --- | --- |"]
    for claim in claims:
        label = claim["label"]
        lines.append(f"| [{label}](../{filename}#L{current[label][0]}) | {claim['status']} |")
    archived = current_anchors((ROOT / "paper/UV.tex").read_text())
    archived_ledger = json.loads((ROOT / "equation-coverage.json").read_text())
    shared = {row["label"] for row in archived_ledger["equations"]} & equations
    matching = {label for label in shared if archived[label][1] == current[label][1]}
    lines += ["", "## Labeled equations", "",
              f"{len(checks)} of {len(equations)} labels have an individual mapping, including "
              f"{sum(c['status'] == 'verified' for c in checks)} verified, "
              f"{sum(c['status'] == 'partial' for c in checks)} partial, and "
              f"{sum(c['status'] == 'definition_or_hypothesis' for c in checks)} definitions or hypotheses. "
              "Unmapped labels may denote definitions, hypotheses or consequences that "
              "also appear in a named result. Each row links to the original display.", "",
              f"The archived equation ledger shares {len(shared)} labels with this edition. "
              f"Of these, {len(matching)} complete display environments match byte for byte and "
              f"{len(shared) - len(matching)} have revised TeX. The archive links locate earlier proofs and "
              "hypotheses. The individual status in this table comes from the expanded-edition review.", "",
              "[Individual equation proofs and their exact scope](equations-expanded.md)", "",
              "| Current manuscript | Individual equation status |", "| --- | --- |"]
    by_label = {entry["label"]: entry["status"] for entry in checks}
    for label in sorted(equations, key=lambda k: current[k][0]):
        status = by_label.get(label, "No separate equation mapping")
        if label in shared:
            match = "same display" if label in matching else "revised display"
            anchor = label.replace(":", "-")
            status += f" · [Archive, {match}](equation-coverage.md#{anchor})"
        lines.append(f"| [{label}](../{filename}#L{current[label][0]}) | {status} |")
    lines.append("")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = extract()
    expanded = extract("paper/expanded/UV.tex", EXPANDED_SHA, "verification-expanded.json",
                       baseline={c["label"]: c for c in data["claims"]})
    import current_displays
    import edition
    import corrected
    corrected_index = corrected.markdown(*corrected.check(expanded))
    display_index = current_displays.check(expanded)
    files = {
        **edition.outputs(*edition.edition(expanded, display_index)),
        ROOT / "docs" / "corrected-named.md": corrected_index,
        ROOT / "docs" / "displays-expanded.md": current_displays.markdown(display_index),
        ROOT / "docs" / "current-source.md": current_index(expanded),
        ROOT / "claims.json": json.dumps(data, indent=2, ensure_ascii=False) + "\n",
        ROOT / "docs" / "claims.md": markdown(data),
        ROOT / "claims-expanded.json": json.dumps(expanded, indent=2, ensure_ascii=False) + "\n",
        ROOT / "docs" / "claims-expanded.md": markdown(expanded),
        ROOT / "docs" / "equations-expanded.md": equations_markdown(expanded),
    }
    for path, expected in files.items():
        if args.write:
            path.write_text(expected)
        elif not path.exists() or path.read_text() != expected:
            raise SystemExit(f"Stale {path.name}; run python3 scripts/claims.py --write")
    print("PASS: corrected named inventory, 197 inherited proofs plus two proved replacements")
    print("PASS: December 30 source, PDF page map, named results and formula correspondence")
    print(f"PASS: {len(data['claims'])} source environments; upload SHA-256 matches")
    print(f"PASS: {len(expanded['claims'])} expanded source environments; upload SHA-256 matches")


if __name__ == "__main__":
    main()
