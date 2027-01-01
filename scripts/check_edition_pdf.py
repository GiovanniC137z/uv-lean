#!/usr/bin/env python3
"""Identify the supplied UV.pdf and optionally compare a local TeX build.

Run with Python 3 and PyMuPDF 1.26.6 (the extraction version used here).
The original must match byte for byte. A rebuilt PDF may have different
metadata timestamps, compression, typesetting positions and page breaks.
Text, font and outline comparisons do not certify diagram geometry, glyph
positions, mathematical equivalence, or the scope of a Lean theorem.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


PDF_SHA = "ca056bc7d082a585e4d356aea935579a1dcca32e8b718e55cc24b14d19d11bfa"
PROOF_REVISION = "9aa80f8a420e053515313f1131a790dcb3a9f4c6"
SOURCE_DOI = "10.5281/zenodo.24407735"  # The PDF identifies its source preprint.
OUTLINE_SHA = "105e5edc56d9e400212c935f992af42d9f24ec83df9663c5321749a1d8f2bcac"
TEXT_SHA = "5ecc3afab4a2a7836426367c609b76440353e7a36aa6228dd89451a116db2683"
GLYPH_SHA = "aee06a4d54f51d1c03ab80343687103d83756d47e46b81b74192a28857c89cc0"
MAP_SHA = "1833dc26987d6ba0be52212b452b15b4b6b128c96fd391d41faf5df7c7f12674"


def expect(field, actual, expected):
    if actual != expected:
        raise ValueError(f"{field} mismatch, expected {expected!r}, got {actual!r}")


def page_map(doc, pages, aux):
    """Take printed numbers from LaTeX, but actual pages from PDF destinations."""
    pattern = re.compile(
        r"\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}\{\d+\}\{.*\}"
        r"\{((?:theorem|equation)\.[^{}]+)\}\{\}\}"
    )
    destinations = doc.resolve_names()
    result = {}
    for line in aux.read_text(encoding="utf-8").splitlines():
        match = pattern.fullmatch(line)
        if not match:
            continue
        label, number, target = match.groups()
        # Two labeled remarks share the theorem counter but are outside the inventory.
        if label.startswith("rem:"):
            continue
        if label in result:
            raise ValueError(f"duplicate LaTeX label {label}")
        equation = label.startswith("eq:")
        expect(label, target, ("equation." if equation else "theorem.") + number)
        index = destinations[target]["page"]
        if not 0 <= index < len(pages):
            raise ValueError(f"invalid PDF destination {target}")
        # Match the actual printed heading, not the tag prefix. For example,
        # thm:uvpeW-sewing is Proposition 6.1.
        prefix = r"(?:Theorem|Proposition|Lemma|Corollary|Definition|Assumption)"
        marker = (r"\(" + re.escape(number) + r"\)" if equation else
                  prefix + re.escape(number) + r"(?:\(|\.)")
        if not re.search(marker, pages[index]):
            raise ValueError(f"no printed marker for {label} on p. {index + 1}")
        result[label] = [number, index + 1]
    expect("labeled entries", len(result), 961)
    encoded = json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    expect("uploaded PDF page map SHA-256", sha256(encoded).hexdigest(), MAP_SHA)
    return result


def inspect_document(doc):
    expect("page count", len(doc), 372)
    kind, ref = doc.xref_get_key(-1, "Info")
    expect("trailer Info type", kind, "xref")
    info = int(ref.split()[0])
    for key, value in (("ProofRevision", PROOF_REVISION), ("SourceDOI", SOURCE_DOI)):
        expect(key, doc.xref_get_key(info, key), ("string", value))
    outline = doc.get_toc()
    expect("outline length", len(outline), 208)
    encoded = json.dumps(outline, ensure_ascii=False, separators=(",", ":")).encode()
    expect("outline SHA-256", sha256(encoded).hexdigest(), OUTLINE_SHA)

    pages = []
    glyphs = sha256()
    for number, page in enumerate(doc, 1):
        lines = page.get_text().splitlines()
        spans = page.get_texttrace()
        # Page 1 has no folio. Never drop an arbitrary last line or digit.
        if number > 1:
            expect(f"page {number} final line", lines.pop().strip() if lines else "", str(number))
            footer = spans.pop()["chars"] if spans else []
            expect(f"page {number} final span", "".join(chr(c[0]) for c in footer), str(number))
        pages.append("".join("".join(lines).split()))
        # Retain font and approximate type size, including script-sized runs.
        for span in spans:
            font, size = span["font"], round(span["size"])
            for char in span["chars"]:
                glyphs.update(f"{font}:{chr(char[0])}:{size}\n".encode())
    expect("normalized text SHA-256", sha256("".join(pages).encode()).hexdigest(), TEXT_SHA)
    expect("glyph sequence SHA-256", glyphs.hexdigest(), GLYPH_SHA)
    return pages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, required=True, help="exact supplied UV.pdf")
    parser.add_argument("--rebuilt", type=Path, help="optional PDF built from the matching TeX")
    parser.add_argument("--aux", type=Path, help="also check all 961 locators using the TeX .aux")
    parser.add_argument("--write-pages", type=Path, help="write the checked JSON page map to a new file")
    args = parser.parse_args()
    if args.write_pages and not args.aux:
        parser.error("--write-pages needs --aux")
    try:
        import fitz
    except ImportError as exc:
        parser.error(f"Install PyMuPDF==1.26.6 for this optional check ({exc}).")

    for supplied, path in ((True, args.pdf), (False, args.rebuilt)):
        if path is None:
            continue
        try:
            data = path.read_bytes()
            digest = sha256(data).hexdigest()
            if supplied:
                expect("supplied PDF SHA-256", digest, PDF_SHA)
            with fitz.open(stream=data, filetype="pdf") as doc:
                pages = inspect_document(doc)
                if supplied and args.aux:
                    mapping = page_map(doc, pages, args.aux)
        except (OSError, ValueError, RuntimeError, IndexError, KeyError) as exc:
            parser.error(f"{path} ({exc}). Extraction used PyMuPDF {fitz.VersionBind}, "
                         "reference version 1.26.6.")
        print(f"{path} SHA-256 {digest}")
        print(f"372 pages, 208 outline entries, text and glyph checks passed. Proof {PROOF_REVISION}.")
        if supplied:
            original = pages
        else:
            changed = [str(i) for i, (a, b) in enumerate(zip(original, pages), 1) if a != b]
            print("Page-local text differs after reflow on pages " + ", ".join(changed)
                  if changed else "Page-local normalized text also matches.")
    if args.aux:
        print("Confirmed 961 printed numbers and destinations in the supplied PDF.")
        if args.write_pages:
            try:
                with args.write_pages.open("x", encoding="utf-8") as output:
                    json.dump(mapping, output, indent=2)
                    output.write("\n")
            except OSError as exc:
                parser.error(str(exc))
    print("This comparison does not check glyph positions, graphics or the Lean proofs.")


if __name__ == "__main__":
    main()
