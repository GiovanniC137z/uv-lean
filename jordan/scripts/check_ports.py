#!/usr/bin/env python3
"""Check the recorded source provenance of the independent Jordan port.

The target hashes describe files in this project and are enforced on every
audit. Original hashes describe the historical source commit, not necessarily
the current root checkout. Comparing them with current root files is therefore
an explicit optional check. No historical build flag substitutes for Lean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"UV\.[A-Za-z][A-Za-z0-9_]*\Z")


def require(condition, message):
    if not condition:
        raise SystemExit("Jordan port provenance: " + message)


def check_port_manifest(check_current_root=False):
    path = ROOT / "uv-port-manifest.json"
    try:
        data = json.loads(path.read_text())
    except (OSError, ValueError) as exc:
        raise SystemExit(f"Jordan port provenance: cannot read manifest: {exc}") from exc
    require(isinstance(data, dict), "manifest must be an object")
    require(data.get("source_repository") == "https://github.com/GiovanniC137z/uv-lean",
            "unexpected source repository")
    require(isinstance(data.get("source_commit"), str)
            and HEX40.fullmatch(data["source_commit"]), "invalid historical source commit")
    require(data.get("original_toolchain") == "leanprover/lean4:v4.24.0",
            "changed historical source toolchain")
    target = (ROOT / "lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+", target),
            "invalid target toolchain")
    require(data.get("target_toolchain") == target,
            "target toolchain differs from lean-toolchain")

    modules = data.get("modules")
    require(isinstance(modules, list) and modules, "missing ported module inventory")
    names = set()
    fields = {"module", "path", "original_sha256", "ported_sha256", "modified_for_compatibility"}
    for entry in modules:
        require(isinstance(entry, dict) and set(entry) == fields,
                "malformed ported module entry")
        name = entry["module"]
        require(isinstance(name, str) and MODULE.fullmatch(name), "invalid module name")
        require(name not in names, f"duplicate module {name}")
        names.add(name)
        relative = name.replace(".", "/") + ".lean"
        require(entry["path"] == relative, f"noncanonical path for {name}")
        for field in ("original_sha256", "ported_sha256"):
            require(isinstance(entry[field], str) and HEX64.fullmatch(entry[field]),
                    f"invalid {field} for {name}")
        changed = entry["original_sha256"] != entry["ported_sha256"]
        require(type(entry["modified_for_compatibility"]) is bool
                and entry["modified_for_compatibility"] == changed,
                f"inconsistent compatibility flag for {name}")
        source = (ROOT / relative).resolve()
        require(source.is_relative_to(ROOT) and source.is_file(),
                f"missing or external ported file {relative}")
        actual = hashlib.sha256(source.read_bytes()).hexdigest()
        require(actual == entry["ported_sha256"], f"ported source hash changed: {relative}")
        if check_current_root:
            original = (ROOT.parent / relative).resolve()
            require(original.is_relative_to(ROOT.parent) and original.is_file(),
                    f"current root file missing or external: {relative}")
            actual_original = hashlib.sha256(original.read_bytes()).hexdigest()
            require(actual_original == entry["original_sha256"],
                    f"current root differs from recorded historical bytes: {relative}")

    roots = data.get("roots")
    require(isinstance(roots, list) and roots and all(isinstance(x, str) for x in roots),
            "missing or malformed proof roots")
    require(len(set(roots)) == len(roots), "duplicate proof root")
    require(set(roots) <= names, "proof root missing from ported inventory")

    # These records describe the earlier port validation; retain their scope.
    # In particular, do not treat `build_passed` as today's compilation result.
    record = data.get("verification")
    require(isinstance(record, dict), "missing historical verification record")
    require(record.get("lean_toolchain") == target,
            "historical verification toolchain differs from target")
    revision = record.get("mathlib_commit")
    require(isinstance(revision, str) and HEX40.fullmatch(revision),
            "invalid historical mathlib revision")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    dependencies = {item["name"]: item.get("rev") for item in config.get("require", [])}
    require(revision == dependencies.get("mathlib"),
            "historical mathlib revision differs from target dependency")
    locked = json.loads((ROOT / "lake-manifest.json").read_text())
    revisions = {item["name"].strip("«»"): item.get("rev")
                 for item in locked.get("packages", [])}
    require(dependencies.get("mathlib") == revisions.get("mathlib"),
            "mathlib configuration and lock disagree")
    return len(modules), len(roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-current-root", action="store_true",
                        help="also compare the current root files with historical original hashes")
    args = parser.parse_args()
    count, roots = check_port_manifest(args.check_current_root)
    suffix = "; current root matches original hashes" if args.check_current_root else ""
    print(f"PASS: {count} ported source hashes; {roots} recorded proof roots{suffix}")


if __name__ == "__main__":
    main()
