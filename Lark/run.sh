#!/bin/sh
# Builds larkcheck, checks right.lark, own.lark, literal.lark, measures.lark,
# wrong.lark, outside.lark and minus.lark, and runs run.lark. All theorems in theorems.lark must
# be proved, and none in false.lark. The theorems that can be written for lcore are also checked by
# the kernel in Lcore/hott, and by the proved checker, which then shows that they are true.
#
#   ./run.sh           only the files here
#   ./run.sh stack     also run.lark in Lark's interpreter, and all .lark files in stack
#                      against Lark's own checker. STACK says where it is, if not in ../GitHub/stack
set -eu
cd "$(dirname "$0")/.."
export STACK="${STACK:-$PWD/../GitHub/stack}"
lake build larkcheck
check=.lake/build/bin/larkcheck

what=${1:-}
set --
for f in right own literal measures wrong outside; do set -- "$@" "Lark/tests/$f.lark"; done
"$check" "$@" | awk '
  /^  = / { if (++h < 5 && $0 != "  = accepted as a whole") { print "FAIL: file " h $0; bad = 1 }; next }
  /^  /   { n++; sub(/^  measure /, "  "); want = ($1 ~ /^bad_/) ? "rejected:" : ($1 ~ /^out_/) ? "outside:" : "accepted"
            if ($2 != want || (want == "rejected:" && $0 !~ /(a condition|what is promised about the answer) cannot be shown/)) { print "FAIL: " $0; bad = 1 } }
  END     { if (n != 130 || h != 6) { print "FAIL: " n " functions and measures, expected 130"; bad = 1 }
            if (!bad) print "OK    " n " functions and measures"; exit bad }'

"$check" Lark/tests/minus.lark | awk '
  /^  [a-z]/ { n++; if ($0 !~ (/^  bad_/ ? "rejected: - before" : "accepted$")) { print "FAIL: " $0; bad = 1 } }
  END        { if (n != 7) { print "FAIL: " n " minus signs, expected 7"; bad = 1 }
               if (!bad) print "OK    " n " minus signs"; exit bad }'

"$check" Lark/tests/theorems.lark Lark/tests/false.lark | awk '
  /^Lark\/tests\// { want = /false/ ? "not proved:" : "proved$" }
  /^  = /       { if ($0 != "  = accepted as a whole") { print "FAIL: " $0; bad = 1 } }
  /^  theorem / { if (want ~ /^not/) f++; else t++
                  if ($0 !~ ("^  theorem [a-z_]*: " want)) { print "FAIL: " $0; bad = 1 } }
  END           { if (t != 12 || f != 23) { print "FAIL: " t " and " f " theorems, expected 12 and 23"; bad = 1 }
                  if (!bad) print "OK    " t " theorems proved, " f " turned down"; exit bad }'

# lcore FILE A N L: lcore must accept A theorems and turn down N with a type error, and L are left out.
# Lines with the word in $skip are not given to lcore.
skip="^$"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O2 -o "$tmp/lcore" Lcore/hott/core/*.c
lcore() {
  "$check" --lcore "Lark/tests/$1" | grep -v "$skip" > "$tmp/terms"
  code=0
  grep '^:let\|^data' "$tmp/terms" | "$tmp/lcore" > "$tmp/out" 2> "$tmp/err" || code=$?
  sed -n 's/^-- theorem \([a-z_]*\)$/\1/p' "$tmp/terms" > "$tmp/names"
  yes=0; no=0
  while read -r t; do
    if grep -q "^>* *$t : " "$tmp/out"; then yes=$((yes + 1))
    elif grep -q "definition of '$t' failed" "$tmp/out"; then no=$((no + 1)); fi
  done < "$tmp/names"
  out=$(grep -c '^-- theorem .*: left out: ' "$tmp/terms" || true)
  if [ "$yes $no $out" != "$2 $3 $4" ] || [ $((no > 0)) != $((code > 0)) ] ||
     { [ $no -gt 0 ] && ! grep -q 'type error' "$tmp/err"; }; then
    echo "FAIL: lcore, $1: $yes accepted, $no turned down, $out left out; expected $2, $3 and $4"
    head -5 "$tmp/err"; exit 1
  fi
  echo "OK    lcore, $1: $yes accepted, $no turned down, $out left out"
}
# kernel FILE N: lcore must show that N of the theorems are true.
kernel() {
  "$check" --kernel "Lark/tests/$1" > "$tmp/out" || true
  if [ "$(grep -c ': true, by lcore$' "$tmp/out")" != "$2" ] || grep -q 'theorem bad_.*: true' "$tmp/out"; then echo "FAIL: $1:"; cat "$tmp/out"; exit 1; fi
  echo "OK    $1: $2 theorems are true, by lcore"
}
kernel theorems.lark 12
kernel lcore.lark 27
# The five that begin with bad_ are not true.
kernel text.lark 9
kernel false.lark 0
lcore theorems.lark 12 0 0
lcore lcore.lark 27 0 0
# To compare two numbers of size n, the kernel in C takes 2^n steps, which is too much for letters.
skip=kind
lcore text.lark 7 3 1
skip="^$"
# n / 0 - n / 0 = 0 holds in lcore, where x / 0 = 0. Lark asks for a divisor that is not 0.
lcore false.lark 1 8 14
"$check" Lark/tests/lcore.lark | awk '
  /^  theorem / { n++; if ($NF != "proved") { print "FAIL: " $0; bad = 1 } }
  END           { exit bad || n != 27 }'

"$check" --run Lark/tests/run.lark | sed -n 's/^  \(t_.*() = .*\)/\1/p' | diff Lark/tests/run.txt -
echo "OK    $(wc -l < Lark/tests/run.txt | tr -d ' ') runs"

if [ "$what" = stack ]; then
  sed 's/.* = //' Lark/tests/run.txt > "$tmp/run"
  PYTHONDONTWRITEBYTECODE=1 python3 "$STACK"/comp/dev/08/src/cek.py Lark/tests/run.lark |
    diff "$tmp/run" -
  echo "OK    the same answers in Lark's interpreter"
  python3 Lark/tests/compare.py
fi
