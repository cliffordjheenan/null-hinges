#!/bin/sh
# Checks the seven files. Usage: sh check.sh <folder of a Lake project that has Mathlib v4.36.0 built>
# Lean leanprover/lean4:v4.36.0. NoFlip.lean imports ZeroArea.lean, which is compiled first into a scratch folder.
[ -n "$1" ] || { echo "usage: sh check.sh <Lake project with Mathlib>"; exit 1; }
d="$(cd "$(dirname "$0")" && pwd)"; o="$(mktemp -d)"; cd "$1" || exit 1
D="$d" O="$o" lake env sh -c 'cd "$D"; LEAN_PATH="$LEAN_PATH:$O"; export LEAN_PATH
for m in Wall ZeroArea NoFlip WallForm Focus ManySheets Strip; do echo "== $m"; lean -o "$O/$m.olean" "$m.lean" || exit 1; done'
