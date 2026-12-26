#!/bin/sh
# Puts the code from the Lean files into the chapters, and builds book.pdf and book.epub.
#
# The Lean files are built first, so everything the book shows has been through Lean. A name that
# is not there or is used twice, a line of code that is too wide and an Overfull box are errors.
#
#   ./run.sh           needs Python 3, tectonic, pandoc and pdftocairo (from poppler)
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(cd .. && lake build Book > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; })
python3 -I build.py "$tmp"
(cd "$tmp" && tectonic book.tex > log.txt 2>&1 || { cat log.txt; exit 1; })
if grep -E "Overfull|undefined|could not represent" "$tmp/log.txt"; then exit 1; fi
cp "$tmp/book.pdf" book.pdf
echo "book.pdf: built"

python3 -I epub.py "$tmp/epub" book.epub
