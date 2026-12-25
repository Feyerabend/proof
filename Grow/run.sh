#!/bin/sh
# Builds growcheck, the verified machine of Growing a Machine, and tries it on small programs.
#
#   ./run.sh           needs Python 3
#   ./run.sh grow      also runs the book's own test suite, and compares with the machine in C on
#                      random programs. Needs a C compiler and the code of the book, in $GROW or ../GitHub/grow
#   ./run.sh threads   does the same for the machine with coroutines and threads
set -eu
cd "$(dirname "$0")/.."
lake build growcheck
check=$PWD/.lake/build/bin/growcheck
tests=$PWD/Grow/tests.py
python3 "$tests" "$check"
case ${1:-} in grow | threads) ;; *) exit 0 ;; esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
grow=${GROW:-$PWD/../GitHub/grow}
if [ "$1" = threads ]; then
  cp -R "$grow/ch17-threads" "$tmp"
  printf '#!/bin/sh\nexec "%s" -T "$@"\n' "$check" > "$tmp/threads"
  chmod +x "$tmp/threads"
  cd "$tmp/ch17-threads"
  python3 conform.py "$tmp/threads" > "$tmp/suite" 2>&1 || { cat "$tmp/suite"; echo "FAIL: the suite of chapter 17"; exit 1; }
  echo "OK    the suite of chapter 17: $(sed -n '$s/.*: //p' "$tmp/suite")"
  # Every program is stopped after a million steps, so that the endless ones can be left out.
  sed -e 's/int going = execute();/static long steps; int going; if (++steps > 1000000) exit(4); going = execute();/' vm.c > limited.c
  [ "$(diff vm.c limited.c | grep -c '^>')" = 1 ] || { echo "FAIL: vm.c has changed"; exit 1; }
  cc -std=gnu99 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -o vm limited.c
  python3 "$tests" -T "$check" ./vm 1 2000
  exit
fi

cp -R "$grow/ch21-verify" "$tmp"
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
