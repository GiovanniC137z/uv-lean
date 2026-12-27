#!/usr/bin/env python3
"""Generate and check a transitive Lean axiom audit for every UV theorem."""
import argparse
from functools import lru_cache
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def code_only(text):
    """Remove Lean's nested comments and strings, preserving newlines."""
    result, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            result.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            result.append(" ")
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise SystemExit("Unclosed Lean comment")
    return "".join(result)


def source_declaration_names(text, location="Lean source", kinds=("theorem", "lemma")):
    """Track lexical namespaces and sections; compilation remains authoritative.

    A single-prefix regex misidentifies declarations in nested namespaces and
    rejects valid consolidated files. This collector follows the actual scope
    stack, rejects public proof declarations outside UV, and keeps the separate
    compiled-environment traversal of *all* UV declarations unchanged.
    """
    source = code_only(text)
    if re.search(r"\b(sorry|admit|axiom)\b|debug\.skipKernelTC", source):
        raise SystemExit(f"Forbidden proof placeholder or custom axiom in {location}")
    ident = r"[\w'.]+"
    kind_pattern = "|".join(re.escape(kind) for kind in kinds)
    events = re.compile(
        rf"^[ \t]*(?P<namespace>namespace)[ \t]+(?P<namespace_name>{ident})[ \t]*$"
        rf"|^[ \t]*(?P<section>(?:noncomputable[ \t]+)?section)"
        rf"(?:[ \t]+(?P<section_name>{ident}))?[ \t]*$"
        rf"|^[ \t]*(?P<end>end)(?:[ \t]+(?P<end_name>{ident}))?[ \t]*$"
        rf"|\b(?P<declaration>{kind_pattern})[ \t\n]+(?P<declaration_name>{ident})",
        re.M,
    )
    parsed_events = list(events.finditer(source))
    parsed_positions = {match.start() for match in parsed_events}
    commands = re.compile(
        r"^[ \t]*(?:namespace|(?:noncomputable[ \t]+)?section|end)\b"
        r"|\b(?:theorem|lemma)\b", re.M)
    for command in commands.finditer(source):
        if command.start() not in parsed_positions:
            line = source.count("\n", 0, command.start()) + 1
            raise SystemExit(f"Unsupported inventory syntax at {location}:{line}")
    stack, names, namespace = [], [], ""
    seen_namespace = False
    for match in parsed_events:
        if match.group("namespace"):
            raw = match.group("namespace_name")
            previous = namespace
            namespace = raw.removeprefix("_root_.") if raw.startswith("_root_.") else \
                ".".join(part for part in (namespace, raw) if part)
            stack.append(("namespace", raw, previous))
            seen_namespace = True
        elif match.group("section"):
            stack.append(("section", match.group("section_name"), namespace))
        elif match.group("end"):
            if not stack:
                raise SystemExit(f"Unmatched scope end in {location}")
            kind, opened, previous = stack.pop()
            closing = match.group("end_name")
            if closing is not None and closing != opened:
                raise SystemExit(f"Mismatched scope end {closing!r}; expected {opened!r} in {location}")
            if kind == "namespace":
                namespace = previous
        else:
            prefix = source[:match.start()].rsplit("\n", 1)[-1]
            if re.search(r"\bprivate(?:\s+noncomputable)?\s+$", prefix):
                continue  # Mangled private names are covered by the compiled namespace audit.
            raw = match.group("declaration_name")
            name = raw.removeprefix("_root_.") if raw.startswith("_root_.") else \
                ".".join(part for part in (namespace, raw) if part)
            if not name.startswith("UV."):
                raise SystemExit(f"Public proof declaration outside UV: {name} in {location}")
            names.append(name)
    if not seen_namespace:
        raise SystemExit(f"Missing explicit namespace in {location}")
    if len(set(names)) != len(names):
        raise SystemExit(f"Duplicate source theorem names in {location}")
    return names


@lru_cache(maxsize=4096)
def _proof_names_by_source(text, location):
    # Key on all bytes of Lean source and the diagnostic location. Read
    # the files anew and validate the complete list on every inventory.
    return tuple(source_declaration_names(text, location))


def source_theorem_names(text, location="Lean source"):
    return list(_proof_names_by_source(text, location))


def theorem_names():
    names = []
    for path in sorted((ROOT / "UV").glob("*.lean")):
        names.extend(source_theorem_names(path.read_text(), path.name))
    if not names or len(set(names)) != len(names):
        raise SystemExit("Missing or duplicate theorem names")
    return names


def audit_source(names):
    # One very large array literal exhausts Lean's code-generator recursion
    # limit. Each batch still checks its names against the same imported UV.
    batch_size = 256
    batches = []
    for start in range(0, len(names), batch_size):
        literals = ", ".join("`" + name for name in names[start:start + batch_size])
        batches.append(
            "run_cmd do\n"
            "  let env ← Lean.getEnv\n"
            f"  for name in #[{literals}] do\n"
            '    unless env.contains name do throwError "Missing theorem {name}"\n'
        )
    return (
        "import UV\nimport Lean.Util.CollectAxioms\n\n"
        "-- Generated by scripts/audit.py --write. Audits every local theorem.\n"
        + "\n-- Every source theorem must occur in the compiled environment.\n"
        + "\n".join(batches)
        + f'\nrun_cmd Lean.logInfo "UV theorem inventory passed: {len(names)} theorems"\n'
        + '''
-- Also inspect definitions and generated declarations, independently of the
-- source inventory. Every declaration under UV is checked transitively.
run_cmd do
  let env ← Lean.getEnv
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  -- Share the visited set across roots. Every root is traversed, while shared
  -- mathlib proof dependencies are inspected only once.
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved axiom {dependency} in UV namespace"
  Lean.logInfo m!"UV namespace audit passed: {names.length} declarations"
  Lean.logInfo m!"UV transitive axioms: {state.axioms.toList}"
'''
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    names = theorem_names()
    expected = audit_source(names)
    path = ROOT / "UVAudit.lean"
    if args.write:
        path.write_text(expected)
        print(f"Generated audit for {len(names)} theorems")
        return
    if not path.exists() or path.read_text() != expected:
        raise SystemExit("Stale UVAudit.lean; run python3 scripts/audit.py --write")
    # Staging only. Complete the full pinned build after the focused preflight.
    subprocess.run(["lake","build","UV.ZeroRelativeResult","UV.ZeroMeanSusceptibility","UV.ZeroMagneticObstruction","UV.ZeroPhotonTransfer","UV.ZeroPositionChord","UV.ZeroMaxwellFrame","UV.ZeroWilsonSymmetry","UV.ZeroMixedTrace","UV.ZeroAxialGrid","UV.ZeroWickSums","UV.ZeroShiftedJets","UV.ZeroChargeJets","UV.ZeroBareSource","UV.ZeroCyclicWords","UV.ZeroRayUniform","UV.ZeroTwoSlots","UV.ZeroSpinReality","UV.ZeroRealContacts","UV.ZeroCellChart","UV.ZeroCellBasis"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "UV", "UVAudit"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "UVAudit.lean"],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log = ROOT / ".lake" / "uv-axioms.log"
    log.parent.mkdir(exist_ok=True)
    log.write_text(run.stdout)
    if run.returncode:
        raise SystemExit(run.stdout)
    if f"UV theorem inventory passed: {len(names)} theorems" not in run.stdout:
        raise SystemExit("Incomplete axiom output:\n" + run.stdout)
    if "UV namespace audit passed:" not in run.stdout:
        raise SystemExit("Missing complete namespace audit")
    found = re.findall(r"UV transitive axioms:\s*\[([^]]*)\]", run.stdout)
    if len(found) != 1:
        raise SystemExit("Missing transitive axiom set")
    used = {a.strip() for a in found[0].split(",") if a.strip()}
    if used - ALLOWED:
        raise SystemExit(f"Unapproved axioms: {used - ALLOWED}")
    print(f"PASS: {len(names)} theorems; transitive axioms: {', '.join(sorted(used))}")


if __name__ == "__main__":
    main()
