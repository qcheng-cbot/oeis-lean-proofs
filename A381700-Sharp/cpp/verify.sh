#!/usr/bin/env bash
# Rebuild both checks and compare their complete per-level counts.
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
read -r -a flags <<< "${CXXFLAGS:--O3 -std=c++17 -march=native -fopenmp}"
for version in bound classify; do
    "${CXX:-g++}" "${flags[@]}" "$version.cpp" -o "$dir/$version"
    "$dir/$version" > "$dir/$version.txt"
    diff -u "$version.txt" "$dir/$version.txt"
    echo "$version reproduced."
done
