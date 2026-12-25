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
cp -R ../GitHub/grow/ch08-spec ../GitHub/grow/ch21-verify "$tmp"
printf '#!/bin/sh\nexec "%s" -C "$@"\n' "$check" > "$tmp/checked"
chmod +x "$tmp/checked"
cd "$tmp/ch08-spec"
for machine in "$check" "$tmp/checked"; do
  python3 conform.py "$machine" > "$tmp/suite" 2>&1 || { cat "$tmp/suite"; echo "FAIL: the suite"; exit 1; }
  echo "OK    the suite of the book: $(sed -n '$s/.*: //p' "$tmp/suite")"
done

# The machine in C has instructions after 20, which the model does not. Here they are unknown.
cd "$tmp/ch21-verify"
sed -i.old -e 's/code\[a\] < NOPS/code[a] < 21/' -e 's/op >= NOPS/op >= 21/' vm.c loop.h
[ "$(cat vm.c loop.h | grep -c '< 21\|>= 21')" = 3 ] || { echo "FAIL: another vm.c"; exit 1; }
cc -std=c99 -O1 -fsanitize=address,undefined -o vm vm.c
python3 "$tests" "$check" ./vm 1 1200
