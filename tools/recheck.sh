#!/bin/sh
# Checks the proofs of the theorems in Audit.lean once more, with two checkers that share no code
# with Lean's kernel. Both come with Lean: nanoda, which is written in Rust, and con-leche.
#
#   ./tools/recheck.sh          after lake build, takes about half a minute
set -eu
cd "$(dirname "$0")/.."
bin=$(lean --print-prefix)/bin
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

names=$(sed -n 's/.*#print axioms //p' Audit.lean)
[ -n "$names" ] || { echo "no theorems found in Audit.lean"; exit 1; }
# shellcheck disable=SC2086
lake env "$bin/leanexport" Audit -- $names > "$tmp/proofs" 2> "$tmp/log"
# leanexport leaves out a name that it cannot find, and goes on
if [ -s "$tmp/log" ]; then cat "$tmp/log"; exit 1; fi
echo "$(echo "$names" | wc -l | tr -d ' ') theorems"

cat > "$tmp/nanoda.json" <<'J'
{ "use_stdin": true, "num_threads": 4, "print_success_message": true,
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true }
J
"$bin/nanoda_bin" "$tmp/nanoda.json" < "$tmp/proofs" > "$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed -n 's/ with no typechecker errors.*//; s/^Checked/nanoda: accepted/p' "$tmp/log"
"$bin/con-leche" "$tmp/proofs" > "$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
grep accepted "$tmp/log"
