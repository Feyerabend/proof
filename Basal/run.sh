#!/bin/sh
# Builds basalcheck, the proved compiler for basal/0, and tries it on small programs.
#
#   ./run.sh        needs Python 3
#   ./run.sh grow   also compares it with the compiler of Growing a Machine, chapter 11, and with the
#                   machine in C. Needs a C compiler and the code of the book, in $GROW or ../GitHub/grow
set -eu
cd "$(dirname "$0")/.."
lake build basalcheck growcheck
bin=$PWD/.lake/build/bin
python3 Basal/tests.py "$bin/basalcheck" "$bin/growcheck"
[ "${1:-}" = grow ] || exit 0

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
grow=${GROW:-../GitHub/grow}
cp -R "$grow/ch11-basal" "$grow/ch21-verify" "$tmp"
# Every program is stopped after 200000 steps, so that the endless ones can be left out.
cc -std=gnu99 -O1 -DSTEP_LIMIT=200000 -fsanitize=address,undefined -fno-sanitize-recover=all -o "$tmp/vm" "$tmp/ch21-verify/vm.c"
python3 Basal/tests.py "$bin/basalcheck" "$bin/growcheck" "$tmp/ch11-basal" "$tmp/vm" 1 2000
