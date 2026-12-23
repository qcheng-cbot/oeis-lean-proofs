# Run python3 generate.py before make. Linux with Lean 4.24.0.
export LEAN_PATH := .
.DELETE_ON_ERROR:
.PHONY: all
all: AllSuffixes.olean
SharpCheck.olean: SharpCheck.lean
	lean -o $@ -c SharpCheck.c $<
libSharpCheck.so: SharpCheck.olean
	leanc -O3 -march=native -DLEAN_EXPORTING -fPIC -c SharpCheck.c -o SharpCheck.o
	leanc -shared -o $@ SharpCheck.o
Suffix/%.olean: Suffix/%.lean libSharpCheck.so
	lean --plugin=./libSharpCheck.so -j1 -o $@ $<
AllSuffixes.olean: AllSuffixes.lean $(patsubst %.lean,%.olean,$(wildcard Suffix/*.lean))
	lean -j1 -o $@ $<
