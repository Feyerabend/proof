#!/bin/sh
# Builds larkcheck, checks right.lark, own.lark, literal.lark, measures.lark,
# wrong.lark, outside.lark and minus.lark, and runs run.lark.
#
#   ./run.sh           only the files here
#   ./run.sh stack     also run.lark in Lark's interpreter, and all .lark files in stack
#                      against Lark's own checker
set -eu
cd "$(dirname "$0")/.."
lake build larkcheck
check=.lake/build/bin/larkcheck

"$check" lark-check/right.lark lark-check/own.lark lark-check/literal.lark lark-check/measures.lark lark-check/wrong.lark lark-check/outside.lark | awk '
  /^  = / { if (++h < 5 && $0 != "  = accepted as a whole") { print "FAIL: file " h $0; bad = 1 }; next }
  /^  /   { n++; sub(/^  measure /, "  "); want = ($1 ~ /^bad_/) ? "rejected:" : ($1 ~ /^out_/) ? "outside:" : "accepted"
            if ($2 != want || (want == "rejected:" && $0 !~ /(a condition|what is promised about the answer) cannot be shown/)) { print "FAIL: " $0; bad = 1 } }
  END     { if (n != 130 || h != 6) { print "FAIL: " n " functions and measures, expected 130"; bad = 1 }
            if (!bad) print "OK    " n " functions and measures"; exit bad }'

"$check" lark-check/minus.lark | awk '
  /^  [a-z]/ { n++; if ($0 !~ (/^  bad_/ ? "rejected: - before" : "accepted$")) { print "FAIL: " $0; bad = 1 } }
  END        { if (n != 7) { print "FAIL: " n " minus signs, expected 7"; bad = 1 }
               if (!bad) print "OK    " n " minus signs"; exit bad }'

"$check" --run lark-check/run.lark | sed -n 's/^  \(t_.*() = .*\)/\1/p' | diff lark-check/run.txt -
echo "OK    $(wc -l < lark-check/run.txt | tr -d ' ') runs"

if [ "${1:-}" = stack ]; then
  sed 's/.* = //' lark-check/run.txt > "${TMPDIR:-/tmp}/run.$$"
  trap 'rm -f "${TMPDIR:-/tmp}/run.$$"' EXIT
  PYTHONDONTWRITEBYTECODE=1 python3 ../GitHub/stack/comp/dev/08/src/cek.py lark-check/run.lark |
    diff "${TMPDIR:-/tmp}/run.$$" -
  echo "OK    the same answers in Lark's interpreter"
  python3 lark-check/compare.py
fi
