#!/bin/sh
# Tests lcorecheck on true and false theorems, and compares it with the C kernel, which is built in a
# temporary directory. Run "lake build" first.
set -eu
cd "$(dirname "$0")/tests"
check=$PWD/../../../.lake/build/bin/lcorecheck
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O2 -o "$tmp/lcore" ../../hott/core/*.c
without_comments() { grep -v '^--' "$1" | grep -v '^[[:space:]]*$'; }
count() { grep -c "^$1" "$2" || true; }

without_comments library.lcore > "$tmp/library"
"$check" library.lcore > "$tmp/out" || { grep -A3 '^rejected\|^outside' "$tmp/out"; exit 1; }
"$tmp/lcore" < "$tmp/library" > /dev/null 2>&1 || { echo "FAIL: the C kernel rejects library.lcore"; exit 1; }
echo "library.lcore: $(count accepted "$tmp/out") definitions accepted by both"

n=0
without_comments false.lcore > "$tmp/false"
while IFS= read -r line; do
  { cat "$tmp/library"; printf '%s\n' "$line"; } > "$tmp/in"
  if "$check" "$tmp/in" > "$tmp/out"; then echo "FAIL: accepted  $line"; exit 1; fi
  # exactly the last command must fail, and not because it cannot be read
  if [ "$(count rejected "$tmp/out")" != 1 ] || [ "$(count outside "$tmp/out")" != 0 ] \
    || grep -q 'cannot be read' "$tmp/out"; then
    echo "FAIL: rejected for the wrong reason  $line"; tail -4 "$tmp/out"; exit 1
  fi
  "$tmp/lcore" < "$tmp/in" > "$tmp/out" 2>&1 || true
  grep -q 'type error\|(negative position)\|return type is not' "$tmp/out" \
    || { echo "FAIL: no type error from the C kernel  $line"; exit 1; }
  n=$((n + 1))
done < "$tmp/false"
echo "false.lcore: $n false claims rejected by both"

"$check" ../../hott/hott.lcore > "$tmp/out" || true
[ "$(count rejected "$tmp/out")" = 0 ] || { grep -A3 '^rejected' "$tmp/out"; exit 1; }
echo "hott.lcore: $(count accepted "$tmp/out") accepted, $(count outside "$tmp/out") outside, 0 rejected"

# the theorems about Lark programs that larkcheck writes for lcore: FILE CODE ACCEPTED REJECTED
lark() {
  "$PWD/../../../.lake/build/bin/larkcheck" --lcore "../../../Lark/tests/$1" > "$tmp/terms" || true
  grep '^:let\|^data' "$tmp/terms" > "$tmp/in"
  code=0; "$check" "$tmp/in" > "$tmp/out" || code=$?
  yes=0; no=0
  for t in $(sed -n 's/^-- theorem \([a-z_]*\)$/\1/p' "$tmp/terms"); do
    if grep -q "^accepted  $t :" "$tmp/out"; then yes=$((yes + 1)); fi
    if grep -q "^rejected  $t\$" "$tmp/out"; then no=$((no + 1)); fi
  done
  [ "$code $yes $no" = "$2 $3 $4" ] || { echo "FAIL: $1: code $code, $yes accepted, $no rejected"; exit 1; }
  echo "$1: $yes theorems accepted, $no rejected"
}
lark theorems.lark 0 12 0
lark lcore.lark 0 27 0
lark text.lark 1 9 4
# n / 0 - n / 0 = 0 holds in lcore, where x / 0 = 0. Lark asks for a divisor that is not 0.
lark false.lark 1 1 8

echo "library.lcore with one word changed at a time:"
python3 mutate.py "$check" "$tmp/lcore" library.lcore > "$tmp/out"
grep '^ ' "$tmp/out"
# The differences allowed: what lcorecheck does not cover, trunc of a type above Type_0, and terms that
# are equal because every element of Unit is star (unique) or because Empty has no elements (leaves).
if grep '^lcorecheck' "$tmp/out" | grep -v '^lcorecheck code 2, ' \
  | grep -v '^lcorecheck accepted, C rejected: [a-z]* = .*Type_1.*trunc' \
  | grep -vF 'lcorecheck accepted, C rejected: unique = (\u. unitrec (\v. Id Unit u star ' \
  | grep -v '^lcorecheck accepted, C rejected: leaves = .*(Branch false → Bool) → Nat'
then echo "FAIL: the verdicts differ"; exit 1; fi
