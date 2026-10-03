#!/bin/bash
# Run the level-equivalence kernel probes against a given `lean` binary.
# Usage: tests/level-patched-kernel.sh <path/to/lean> [test.lean ...]
# Default tests: tests/LevelEquivGap.lean and tests/LevelPatchedKernel.lean.
# The binary loads its own core library from <bin>/../lib/lean; this repository's oleans must be
# built with the pinned toolchain first (`lake build Formalization Blueprint`), at the same commit
# the binary was built from (470d5ce), since .olean files are not portable across versions.
# Report: reports/2026-10-03-patch-compiled.md.
set -euo pipefail
lean="$1"; shift
repo="$(cd "$(dirname "$0")/.." && pwd)"
tests=("$@")
if [ ${#tests[@]} -eq 0 ]; then
  tests=(tests/LevelEquivGap.lean tests/LevelPatchedKernel.lean)
fi
cd "$repo"
"$lean" --version
for t in "${tests[@]}"; do
  echo "== $t"
  LEAN_PATH="$repo/.lake/build/lib/lean" "$lean" "$t"
done
