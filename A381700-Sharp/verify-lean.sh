#!/usr/bin/env bash
# From the supplement directory, with Lean 4.24.0 on PATH.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-all}
jobs=${JOBS:-4}
case "$mode" in all|logic|finite|assemble) ;; *) echo 'Usage: bash verify-lean.sh [logic|finite|assemble|all]' >&2; exit 2;; esac
if [[ "$mode" == all || "$mode" == logic ]]; then
    lake build A381700
    # Shared compilation only uses C emitted by Lean from SharpCheck.lean.
    make -C lean libSharpCheck.so
    export LEAN_PATH="$PWD/lean${LEAN_PATH:+:$LEAN_PATH}"
    lake env bash -euc '
      cd lean
      for name in SharpExamples SharpFamily SharpPattern SharpBits SharpRow SharpSemantics SharpSearch SharpResult
      do
        lean -j1 -o "$name.olean" "$name.lean"
      done'
fi
if [[ "$mode" == all || "$mode" == finite ]]; then
    (cd lean && python3 generate.py && make -j"$jobs" all)
fi
if [[ "$mode" == all || "$mode" == assemble ]]; then
    export LEAN_PATH="$PWD/lean${LEAN_PATH:+:$LEAN_PATH}"
    lake env bash -euc 'cd lean && lean -j1 -o A381700Sharp.olean A381700Sharp.lean'
fi
