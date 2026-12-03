#!/usr/bin/env python3
"""Check imported Lean sources, the pinned LPS port and its source-level route.

Runs offline, using only the standard library. Kernel elaboration and recursive
axiom checks are separate verification steps.
"""

import argparse
import csv
import hashlib
import io
import re
import sys
import tarfile
import zipfile
from pathlib import Path

COMMIT = "6221bfc67d95a3fa9071700016df982da1d6ca7f"
SOURCE_MANIFEST_SHA256 = "5221f4dc0204c6196691b3ed9b72ffc0d5f434eeb6462270bd75602d74dcbaed"
UPSTREAM_ROOT = "LPS1988.OriginalProof.Section2.GeneralSpectrumHecke"
FINAL_ROOT = "IntervalsTuran.OriginalProof.Unconditional"
CONDITIONAL_ROOT = "IntervalsTuran.OriginalProof.HeckeArithmeticReduction"
EXTERNAL_ROOTS = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}

# Match each entire string before looking for comments inside it. Block comments
# are handled separately because Lean permits arbitrary nesting. Preserve newlines
# so reported locations are in the original source.
LEXICAL = re.compile(
    r'(?P<line>--[^\n]*)|(?P<block>/-)|'
    r'(?P<raw>\br(?P<hashes>\#*)")|'
    r'(?P<string>"(?:\\[\s\S]|[^"\\])*")|'
    r"(?P<char>'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])')"
)
COMMENT_DELIMITER = re.compile(r'/-|-/')
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+?)\s*$')
MODULE = re.compile(r'(?:(?:all|meta)\s+)*([\w]+(?:\.[\w]+)*)')
# Apostrophes are allowed in Lean identifier tails. Test complete words, so
# names such as sorryAxLemma and commands such as "#print axioms" are harmless.
PLACEHOLDER = re.compile(r"(?<![\w'])\b(?:sorryAx|sorry|admit|axiom)\b(?![\w'])")
PREFIX = re.compile(rb'\bLPS1988\b')


def lean_code(source):
    pieces = []
    pos = 0
    while match := LEXICAL.search(source, pos):
        pieces.append(source[pos:match.start()])
        end = match.end()
        if match.lastgroup == "block":
            depth = 1
            for marker in COMMENT_DELIMITER.finditer(source, end):
                depth += 1 if marker.group() == "/-" else -1
                if not depth:
                    end = marker.end()
                    break
            else:
                raise ValueError("unterminated block comment")
        elif match.group("raw") is not None:
            closer = '"' + match.group("hashes")
            stop = source.find(closer, end)
            if stop == -1:
                raise ValueError("unterminated raw string")
            end = stop + len(closer)
        pieces.append(re.sub(r'[^\n]+', ' ', source[match.start():end]))
        pos = end
    pieces.append(source[pos:])
    return ''.join(pieces)


def dependencies(code, module):
    for line_no, line in enumerate(code.splitlines(), 1):
        if match := IMPORT.fullmatch(line):
            name = MODULE.fullmatch(match.group(1))
            if not name:
                raise ValueError(f"{module}:{line_no}: unsupported import {line.strip()}")
            yield name.group(1)


def local_route(root, namespace, get_code):
    complete = set()
    active = set()

    def visit(module):
        if module in complete:
            return
        if module in active:
            raise ValueError(f"cyclic import at {module}")
        active.add(module)
        code = get_code(module)
        for child in dependencies(code, module):
            first = child.split('.', 1)[0]
            if first in EXTERNAL_ROOTS:
                continue
            parts = set(child.split('.'))
            if (parts.intersection({"Challenge", "Solution", "AKS", "MGG"})
                    or child in {"IntervalsTuran", "IntervalsTuran.Main"}):
                raise ValueError(f"excluded route module: {module} imports {child}")
            if first != namespace:
                raise ValueError(f"unexpected import root: {module} imports {child}")
            visit(child)
        active.remove(module)
        complete.add(module)

    visit(root)
    return complete


def read_upstream(path):
    sources = {}
    manifest = None
    with tarfile.open(path, "r|gz") as archive:
        for entry in archive:
            if not entry.isfile():
                continue
            if entry.name == "SOURCE-MODULES.tsv":
                manifest = archive.extractfile(entry).read()
            elif entry.name.startswith("LPS1988/") and entry.name.endswith(".lean"):
                if entry.name in sources:
                    raise ValueError(f"duplicate archived path: {entry.name}")
                sources[entry.name] = archive.extractfile(entry).read()
    if manifest is None or hashlib.sha256(manifest).hexdigest() != SOURCE_MANIFEST_SHA256:
        raise ValueError(f"source manifest does not match git commit {COMMIT}")
    records = csv.DictReader(io.StringIO(manifest.decode("utf-8")), delimiter="\t")
    expected = {r["path"]: r["sha256"] for r in records if r["role"] == "source"}
    return sources, expected


def verify_turan(project):
    checkpoint = project / "upstream/intervals_turan_original_route_checkpoint-v4.zip"
    expected = "e89b4ade763b75a6d3c101c799d4e2262e624b37564281b39343f6852d63eb68"
    if hashlib.sha256(checkpoint.read_bytes()).hexdigest() != expected:
        raise ValueError("the Turán v4 archive has a different SHA-256")
    count = 0
    with zipfile.ZipFile(checkpoint) as archive:
        for member in archive.namelist():
            relative = member.removeprefix("intervals-turan/")
            if not (relative == "IntervalsTuran.lean"
                    or relative.startswith("IntervalsTuran/") and relative.endswith(".lean")
                    or relative in {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}):
                continue
            previous = archive.read(member)
            current = (project / relative).read_bytes()
            if relative == "IntervalsTuran/OriginalProof.lean":
                old_code = lean_code(previous.decode()).strip()
                new_code = lean_code(current.decode()).strip()
                expected_code = old_code + "\npublic import " + FINAL_ROOT
                if new_code.split() != expected_code.split():
                    raise ValueError("unexpected modification to original-route umbrella")
            elif relative == "lakefile.toml":
                targets = b'defaultTargets = ["IntervalsTuran"]'
                expanded = b'defaultTargets = ["IntervalsTuran", "Challenge", "Solution"]'
                libraries = b'\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "Solution"\n'
                if previous.count(targets) != 1 or current != previous.replace(targets, expanded) + libraries:
                    raise ValueError("unexpected change to the checkpoint Lake configuration")
            elif current != previous:
                raise ValueError(f"modified Turán checkpoint file: {relative}")
            if relative.endswith(".lean"):
                count += 1
    print(f"Turán v4 source modules checked: {count} (one new umbrella import)")


def verify(project):
    verify_turan(project)
    path = project / "upstream" / f"LPS1988Ramanujan-Lean-{COMMIT[:7]}.tar.gz"
    sources, expected = read_upstream(path)

    def upstream_code(module):
        name = module.replace(".", "/") + ".lean"
        if name not in sources or name not in expected:
            raise ValueError(f"missing archived module or hash: {name}")
        original = sources[name]
        if hashlib.sha256(original).hexdigest() != expected[name]:
            raise ValueError(f"archived module disagrees with pinned manifest: {name}")
        mapped_name = "IntervalsTuran/" + name.removeprefix("LPS1988/")
        if (project / mapped_name).read_bytes() != PREFIX.sub(b'IntervalsTuran', original):
            raise ValueError(f"ported source differs from pinned source: {mapped_name}")
        return lean_code(original.decode("utf-8"))

    def integrated_code(module):
        path = project / (module.replace(".", "/") + ".lean")
        code = lean_code(path.read_text(encoding="utf-8"))
        if match := PLACEHOLDER.search(code):
            line = code.count("\n", 0, match.start()) + 1
            raise ValueError(f"{module}:{line}: forbidden token {match.group()}")
        return code

    upstream = local_route(UPSTREAM_ROOT, "LPS1988", upstream_code)
    final = local_route(FINAL_ROOT, "IntervalsTuran", integrated_code)
    required = {"IntervalsTuran" + m.removeprefix("LPS1988") for m in upstream}
    if missing := (required | {CONDITIONAL_ROOT}) - final:
        raise ValueError(f"final module does not import required proof chain: {min(missing)}")
    solution = local_route("Solution", "IntervalsTuran", integrated_code)
    if FINAL_ROOT not in solution:
        raise ValueError(f"Solution does not import {FINAL_ROOT}")
    print(f"Pinned LPS source modules verified: {len(upstream)} (git {COMMIT})")
    print(f"Local modules reachable from {FINAL_ROOT}: {len(final)}")
    print("Import DAG and source-token checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?", default=Path(__file__).resolve().parents[1])
    try:
        verify(parser.parse_args().project.resolve())
    except (OSError, ValueError, tarfile.TarError, zipfile.BadZipFile) as error:
        sys.exit(f"Source verification failed: {error}")
