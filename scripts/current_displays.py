"""Review individual display occurrences in the pinned current upload."""
from collections import Counter
import hashlib
import json

from audit import theorem_names
from claims import CURRENT_SHA, ROOT, current_anchors, theorem_references
from displays import extract, check as archived_inventory


def review(row, note, archive, named, anchors, proved):
    key = row["id"]
    if note is None:
        return {"status": "unreviewed", "scope": "", "lean": []}
    if set(note) == {"archive_id"}:
        prior = archive.get(note["archive_id"])
        if not prior or any(prior[k] != row[k] for k in ("tex", "environment")):
            raise SystemExit(f"Changed archived formula for {key}")
        status = prior["classification"]
        if prior.get("external_dependency"):
            status = "external_dependency"
        return {"status": "verified" if status == "covered" else status,
                "scope": f"Reviewed against archived {prior['id']}. " + prior["justification"],
                "project": prior.get("proof_project", "root"), "lean": prior["lean_references"]}
    if set(note) == {"conclusion_of", "scope"}:
        label = note["conclusion_of"]
        claim = named.get(label)
        if not claim or claim["status"] != "verified" or not note["scope"].strip():
            raise SystemExit(f"Unverified parent claim for {key}")
        line, body = anchors[label]
        start, end = row["line_range"]
        if not line <= start <= end <= line + body.count("\n") or row["tex"] not in body:
            raise SystemExit(f"Display outside its reviewed statement for {key}")
        return {"status": "verified", "scope": note["scope"], "parent": label, "lean": claim["lean"]}
    if set(note) != {"status", "scope", "lean"} or not note["scope"].strip():
        raise SystemExit(f"Invalid current display review for {key}")
    refs = theorem_references(note["lean"], key)
    if note["status"] in ("verified", "partial"):
        if not refs or refs - proved:
            raise SystemExit(f"Missing display proof for {key}: {sorted(refs - proved)}")
    elif note["status"] != "definition_or_hypothesis" or refs:
        raise SystemExit(f"Invalid display status or evidence for {key}")
    return note


def check(expanded, archived=None):
    raw = (ROOT / "paper/current/UV.tex").read_bytes()
    if hashlib.sha256(raw).hexdigest() != CURRENT_SHA:
        raise SystemExit("Changed current display source")
    source = raw.decode()
    rows = extract(source)
    notes = json.loads((ROOT / "verification-displays.json").read_text())
    if notes["source_sha256"] != CURRENT_SHA or notes["count"] != len(rows):
        raise SystemExit("Current display provenance mismatch")
    reviews = notes["reviews"]
    if reviews.keys() - {r["id"] for r in rows}:
        raise SystemExit("Unknown current display ID")
    archive = {r["id"]: r for r in (archived or archived_inventory())["displays"]}
    named = {r["label"]: r for r in expanded["claims"]}
    anchors = current_anchors(source)
    proved = set(theorem_names())
    for row in rows:
        row.update(review(row, reviews.get(row["id"]), archive, named, anchors, proved))
    return rows


def markdown(rows):
    counts = Counter(row["status"] for row in rows)
    lines = ["# Historical display comparison · [December 30 edition](edition-displays.md)", "",
             f"The {len(rows)} entries count display occurrences, including notation and steps in proofs. "
             "Some also occur inside a named statement. Do not add these counts to the theorem totals.", "",
             " · ".join(f"{count} {status}" for status, count in sorted(counts.items())), "",
             "The source links include the full display. An archived link uses a reviewed identical formula "
             "with its original proof scope. A named link identifies a reviewed conclusion inside that statement. "
             "Unreviewed entries have no individual verdict. A display may already occur in a proof.", "",
             "| Current lines | Review | Scope and evidence |", "| --- | --- | --- |"]
    for row in rows:
        start, end = row["line_range"]
        target = f"../paper/current/UV.tex#L{start}-L{end}"
        scope = row["scope"].replace("|", "\\|").replace("\n", " ")
        if row.get("parent"):
            scope += f" [`{row['parent']}`](claims-expanded.md)"
        elif "project" in row:
            scope += " [Evidence](display-coverage.md)"
        elif row["lean"]:
            scope += " " + ", ".join(f"`{r}`" for r in row["lean"])
        lines.append(f"| [{start}–{end}]({target}) · {row['id']} | {row['status']} | {scope} |")
    return "\n".join(lines) + "\n"
