#!/bin/sh
# Tests lcoreprove on its library, on the examples in LANGUAGE.md, and on true and false theorems. What
# it writes is also checked by the C kernel, which is built in a temporary directory. Run "lake build"
# first. The parts do not depend on each other, and are run at the same time.
set -eu
cd "$(dirname "$0")"
bin=$PWD/../../.lake/build/bin
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O2 -o "$tmp/lcore" ../hott/core/*.c
count() { grep -c "$1" "$2" || true; }
defines='^def\|^theorem\|^data'
base=$(count "$defines" base.prove)
fail() { echo "FAIL: $*"; exit 1; }

# both FILE: everything in it, and in what it imports, is accepted by the proved checker and the C kernel.
# This leaves the number of definitions in the file in $all, and in all files together in $sum.
both() {
  "$bin/lcoreprove" "$1" > "$1.out" || { grep -A3 '^rejected' "$1.out"; exit 1; }
  "$bin/lcoreprove" --lcore "$1" > "$1.terms"
  "$bin/lcorecheck" "$1.terms" > "$1.checked" || fail "lcorecheck rejects a term"
  "$tmp/lcore" < "$1.terms" > /dev/null 2>&1 || fail "the C kernel rejects a term"
  all=$(count "$defines" "$1")
  sum=$(count '^accepted' "$1.checked")
  [ "$(count '^accepted' "$1.out")" = "$all" ] || fail "a definition is missing"
}

# The library, all of it together. The file lies elsewhere, so it is the copy in the program.
library() {
  ls library | sed 's/^\(.*\)\.prove$/import \1/' > "$tmp/all.prove"
  both "$tmp/all.prove"
  n=$(cat library/*.prove | grep -c "$defines")
  [ "$sum" = $((base + n)) ] || fail "a term is missing"
  echo "library: $n definitions accepted by both, and $base in base.prove"
}

theorems() {
  cp tests/theorems.prove "$tmp"
  both "$tmp/theorems.prove"
  echo "theorems.prove: $all definitions accepted by both"
}

# The examples in LANGUAGE.md. The first line of a rejected one says why it is rejected.
language() {
  awk -v dir="$tmp" '
    /^```prove$/ { out = dir "/language.prove"; next }
    /^```prove-rejected$/ { out = dir "/wrong" ++n ".prove"; next }
    /^```/ { out = "" }
    out { print > out }' LANGUAGE.md
  both "$tmp/language.prove"
  n=0
  for f in "$tmp"/wrong*.prove; do
    if "$bin/lcoreprove" "$f" > "$f.out"; then cat "$f"; fail "accepted"; fi
    why=$(sed -n '1s/^-- //p' "$f")
    [ -n "$why" ] && [ "$(count '^rejected' "$f.out")" = 1 ] && grep -qF -- "$why" "$f.out" ||
      { cat "$f.out"; fail "not rejected because: $why"; }
    n=$((n + 1))
  done
  echo "LANGUAGE.md: $all definitions accepted by both, and $n examples rejected as it says"
}

# stops MESSAGE FILE: nothing in the file is accepted, since something that it imports is at fault
stops() {
  if "$bin/lcoreprove" "$tmp/$2.prove" > "$tmp/$2.out" 2>&1; then fail "$2 is accepted"; fi
  grep -qF "$1" "$tmp/$2.out" || { cat "$tmp/$2.out"; fail "$2 stops for another reason"; }
  if grep '^accepted' "$tmp/$2.out"; then fail "$2 goes on"; fi
}
imports() {
  echo 'import nowhere' > "$tmp/missing.prove"
  echo 'import circle2' > "$tmp/circle1.prove"
  echo 'import circle1' > "$tmp/circle2.prove"
  echo 'theorem wrong : 0 = 1 by compute' > "$tmp/fault.prove"
  printf 'import fault\ntheorem use : 0 = 1 := wrong\n' > "$tmp/uses.prove"
  stops 'there is no file nowhere.prove' missing
  stops 'is imported in a circle' circle1
  stops 'wrong is rejected' uses
  echo "import: a missing file, a circle and a rejected theorem stop it"
}

false_claims() {
  out=$tmp/false.out
  code=0
  "$bin/lcoreprove" tests/false.prove > "$out" || code=$?
  [ "$code" = 1 ] || fail "false.prove gives $code"
  if grep '^accepted  \(data \)\{0,1\}false' "$out"; then fail "accepted"; fi
  wrong=$(count '^\(def\|theorem\|data\) false' tests/false.prove)
  [ "$(count '^rejected' "$out")" = "$wrong" ] || fail "not $wrong rejected"
  if grep -A1 '^rejected' "$out" | grep 'internal\|unknown'; then fail "the wrong reason"; fi
  echo "false.prove: $wrong false claims rejected"
}

parts='library theorems language imports false_claims'
jobs=
for part in $parts; do
  $part > "$tmp/$part.said" 2>&1 &
  jobs="$jobs $!"
done
code=0
for job in $jobs; do wait "$job" || code=1; done
for part in $parts; do cat "$tmp/$part.said"; done
exit $code
