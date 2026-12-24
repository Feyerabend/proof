#!/bin/sh
# Tests lcorecheck on true and false theorems, and compares it with the C kernel, which is built in a
# temporary directory. Run "lake build" first.
set -eu
cd "$(dirname "$0")"
check=$PWD/../.lake/build/bin/lcorecheck
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O2 -o "$tmp/lcore" ../lcore-hott/core/*.c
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
  grep -q 'type error' "$tmp/out" || { echo "FAIL: no type error from the C kernel  $line"; exit 1; }
  n=$((n + 1))
done < "$tmp/false"
echo "false.lcore: $n false claims rejected by both"

"$check" ../lcore-hott/hott.lcore > "$tmp/out" || true
[ "$(count rejected "$tmp/out")" = 0 ] || { grep -A3 '^rejected' "$tmp/out"; exit 1; }
echo "hott.lcore: $(count accepted "$tmp/out") accepted, $(count outside "$tmp/out") outside, 0 rejected"

echo "library.lcore with one word changed at a time:"
python3 mutate.py "$check" "$tmp/lcore" library.lcore > "$tmp/out"
grep '^ ' "$tmp/out"
# the only difference allowed: trunc of a type above Type_0
if grep '^lcorecheck' "$tmp/out" | grep -v '^lcorecheck accepted, C rejected: [a-z]* = .*Type_1.*' \
  | grep -v '^lcorecheck code 2, C rejected'; then echo "FAIL: the verdicts differ"; exit 1; fi
