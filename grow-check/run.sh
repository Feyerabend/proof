#!/bin/sh
# Builds growcheck, the verified machine of Growing a Machine, and tries it on small programs.
#
#   ./run.sh           needs Python 3
#   ./run.sh grow      also runs the book's own test suite, and compares with the machine in C on
#                      random programs. Needs a C compiler and the code of the book, in ../GitHub/grow
set -eu
cd "$(dirname "$0")/.."
lake build growcheck
check=$PWD/.lake/build/bin/growcheck
tests=$PWD/grow-check/tests.py
python3 "$tests" "$check"
[ "${1:-}" = grow ] || exit 0

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R ../GitHub/grow/ch21-verify "$tmp"
printf '#!/bin/sh\nexec "%s" -C "$@"\n' "$check" > "$tmp/checked"
chmod +x "$tmp/checked"
cd "$tmp/ch21-verify"
for machine in "$check" "$tmp/checked"; do
  python3 conform.py "$machine" > "$tmp/suite" 2>&1 || { cat "$tmp/suite"; echo "FAIL: the suite"; exit 1; }
  echo "OK    the suite of the book: $(sed -n '$s/.*: //p' "$tmp/suite")"
done

mkdir programs
for source in suite/*.asm; do python3 asm.py "$source" "programs/$(basename "$source" .asm).vm" > /dev/null; done
"$check" -n programs/*.vm | sed -e 's/^programs\///' -e 's/\.vm: /: /' -e 's/not verified: //' > verdicts
diff verdicts tests/verdicts.txt > /dev/null || { diff verdicts tests/verdicts.txt; echo "FAIL: the verdicts"; exit 1; }
echo "OK    the verdicts of the book: $(wc -l < verdicts | tr -d ' ')"

# Every program is stopped after a million steps, so that the endless ones can be left out.
cc -std=gnu99 -O1 -DSTEP_LIMIT=1000000 -fsanitize=address,undefined -fno-sanitize-recover=all -o vm vm.c
python3 "$tests" "$check" ./vm 1 2000
