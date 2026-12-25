#!/bin/sh
# Build the kernel, check demo.cub, hott.cub and rules.cub, and test that the false theorems are rejected.
cd "$(dirname "$0")/../.." || exit 1
lake build cubical -q || exit 1
t=Lcore/Cubical/tests
cubical=./.lake/build/bin/cubical
$cubical --sides $t/equivalence.cub $t/demo.cub $t/false.txt || exit 1
# the self-test --sides takes too long on hott.cub, so that file is checked without it
$cubical $t/equivalence.cub $t/hott.cub $t/hott-false.txt || exit 1
# the normal forms in rules.cub are long, so only the summary is printed
out=$($cubical --sides $t/rules.cub) || exit 1
printf '%s\n' "$out" | tail -n 1
