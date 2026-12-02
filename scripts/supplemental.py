#!/usr/bin/env python3
"""Check source anchors and proof references for supplemental mathematical claims.

This is a provenance/inventory check, not a substitute for `lake build` or
the transitive Lean axiom audit. The named manuscript inventory is unchanged.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from audit import code_only, theorem_names
from claims import extract


ROOT = Path(__file__).resolve().parents[1]


def check(require_complete=False):
    ledger = json.loads((ROOT / "supplemental-verification.json").read_text())
    if ledger.get("schema_version") != 1:
        raise SystemExit("Unsupported supplemental inventory schema")
    source = ROOT / "paper" / "UV.tex"
    raw = source.read_bytes()
    text = raw.decode("utf-8")
    original = extract()
    provenance = ledger["source"]
    if provenance["path"] != "paper/UV.tex":
        raise SystemExit("Unexpected supplemental source path")
    if hashlib.sha256(raw).hexdigest() != provenance["sha256"]:
        raise SystemExit("Supplemental source hash differs from the pinned manuscript")
    if provenance["sha256"] != original["sha256"]:
        raise SystemExit("Named and supplemental source hashes differ")
    if len(text.splitlines()) != provenance["line_count"]:
        raise SystemExit("Supplemental source line count differs")
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    if sum(label.startswith("eq:") for label in labels) != provenance["equation_labels"]:
        raise SystemExit("Supplemental equation count differs")
    named = [c for c in original["claims"] if c["kind"] not in {"definition", "assumption"}]
    if len(named) != provenance["named_mathematical_results"]:
        raise SystemExit("Supplemental named-result count differs")
    if len(original["claims"]) != provenance["theorem_like_environments"]:
        raise SystemExit("Supplemental environment count differs")
    kinds = Counter(c["kind"] for c in original["claims"])
    if kinds["assumption"] != provenance["physical_assumptions"] or kinds["definition"] != provenance["definitions"]:
        raise SystemExit("Supplemental assumption/definition count differs")
    counts = Counter(c["status"] for c in named)
    if any(counts[k] != v for k, v in ledger["baseline_named_result_status_counts"].items()):
        raise SystemExit("Supplemental baseline statuses differ from the named inventory")

    known = set(theorem_names())
    imports = set(re.findall(r"^import\s+(UV\.[\w'.]+)\s*$", (ROOT / "UV.lean").read_text(), re.M))
    seen_ids = set()
    for target in ledger["targets"]:
        name = target["id"]
        if name in seen_ids:
            raise SystemExit(f"Duplicate supplemental target: {name}")
        seen_ids.add(name)
        if target["source_anchor"] not in labels:
            raise SystemExit(f"Missing manuscript anchor for {name}")
        if target["status"] not in {"verified", "partial", "pending", "in_progress"}:
            raise SystemExit(f"Unknown supplemental status for {name}")
        if not target["modules"] or not target["primary_theorems"]:
            raise SystemExit(f"Missing proof evidence for {name}")
        module_theorems = set()
        for relative in target["modules"]:
            path = ROOT / relative
            if path.parent != ROOT / "UV" or path.suffix != ".lean" or not path.is_file():
                raise SystemExit(f"Invalid supplemental module: {relative}")
            module = f"UV.{path.stem}"
            if module not in imports:
                raise SystemExit(f"Supplemental module is not imported by UV.lean: {module}")
            stripped = code_only(path.read_text())
            namespace = re.findall(r"^namespace\s+(\S+)", stripped, re.M)
            if len(namespace) != 1:
                raise SystemExit(f"Ambiguous supplemental namespace: {relative}")
            module_theorems.update(namespace[0] + "." + n for n in
                                  re.findall(r"\b(?:theorem|lemma)\s+([\w'.]+)", stripped))
        for theorem in target["primary_theorems"]:
            if theorem not in known or theorem not in module_theorems:
                raise SystemExit(f"Unmapped supplemental theorem in {name}: {theorem}")
        if target["status"] == "verified" and target["remaining_for_target"]:
            raise SystemExit(f"Verified supplemental target still lists missing proof steps: {name}")
    if not seen_ids:
        raise SystemExit("Empty supplemental inventory")
    if require_complete:
        if any(t["status"] != "verified" for t in ledger["targets"]):
            raise SystemExit("Some supplemental proof targets are incomplete")
        if ledger["release_validation"]["status"] != "passed":
            raise SystemExit("Integrated build and axiom audit have not been recorded as passed")
    target_counts = Counter(t["status"] for t in ledger["targets"])
    print(f"PASS: {len(seen_ids)} supplemental targets; {dict(sorted(target_counts.items()))}; "
          f"{len(named)} original named results unchanged")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete", action="store_true")
    check(parser.parse_args().require_complete)
