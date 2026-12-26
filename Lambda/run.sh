#!/bin/sh
# Builds lambdacheck, the proved compiler for lambda/0, and tries it on small programs.
#
#   ./run.sh        needs Python 3
#   ./run.sh grow   also compares it with the compiler of Growing a Machine, chapter 15, and with the
#                   machine in C. Needs a C compiler and the code of the book, in $GROW or ../GitHub/grow
set -eu
cd "$(dirname "$0")/.."
lake build lambdacheck growcheck
bin=$PWD/.lake/build/bin
python3 Lambda/tests.py "$bin/lambdacheck" "$bin/growcheck"
[ "${1:-}" = grow ] || exit 0

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
grow=${GROW:-../GitHub/grow}
cp -R "$grow/ch15-closures" "$grow/ch21-verify" "$tmp"
# Every program is stopped after 2000000 steps, so that the slowest ones can be left out.
cc -std=gnu99 -O1 -DSTEP_LIMIT=2000000 -fsanitize=address,undefined -fno-sanitize-recover=all -o "$tmp/vm" "$tmp/ch21-verify/vm.c"
python3 Lambda/tests.py "$bin/lambdacheck" "$bin/growcheck" "$tmp/ch15-closures" "$tmp/vm" 1 2000
