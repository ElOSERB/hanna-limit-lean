#!/usr/bin/env bash
set -euo pipefail
repo="$(cd -- "$(dirname -- "$0")" && pwd -P)"
mathlib="${1:?usage: ./verify.sh /absolute/path/to/mathlib4-v4.19.0}"
mathlib="$(cd -- "$mathlib" && pwd -P)"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cd -- "$mathlib"
export LEAN_REVIEW_SRC="$repo" LEAN_REVIEW_OUT="$out"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$LEAN_REVIEW_OUT:${LEAN_PATH-}"
  for source in HannaCertificate HannaRecurrence HannaPrefix HannaEndpoint HannaWeight HannaTail HannaConvergence HannaUnscale HannaSource HannaTheorem; do
    lean -DwarningAsError=true -R "$LEAN_REVIEW_SRC" -o "$LEAN_REVIEW_OUT/$source.olean" "$LEAN_REVIEW_SRC/$source.lean"
  done
'
