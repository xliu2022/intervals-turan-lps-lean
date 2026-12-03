#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
workdir=$(mktemp -d)
trap 'rm -rf -- "$workdir"' EXIT
lake env lean -o "$workdir/ReplayRelative.olean" -c "$workdir/ReplayRelative.c" \
  verification/integrated/ReplayRelative.lean
lake env leanc -O2 -o "$workdir/replay-relative" "$workdir/ReplayRelative.c"
ulimit -s 65536 2>/dev/null || true
lake env "$workdir/replay-relative" Mathlib IntervalsTuran.OriginalProof.Unconditional \
  IntervalsTuran.OriginalProof.main_theorem \
  IntervalsTuran.OriginalProof.ordinary_density_terminal_interval
