#!/bin/sh
# Compares the names in languages.tex with Lean, and builds languages.pdf.
#
# Every name in the text must exist in Lean, and every rule in Lean must be in the text. That
# a rule says the same thing in both places is not checked: it has to be read.
#
#   ./run.sh           needs Python 3 and tectonic
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -I - languages.tex > "$tmp/Names.lean" <<'PY'
import glob, re, sys
text = open(sys.argv[1], encoding="utf-8").read().split(r"\begin{document}")[1]
names = {"Proof." + n.replace(r"\_", "_") for n in re.findall(r"\\lean\{([^}]*)\}", text)}
names |= {f"Proof.{i if '.' in i else 'Lark.' + i}.{c}"
          for i, c in re.findall(r"\\(?:rl|R)\{([\w.]+)\}\{(\w+)\}", text)}
files = glob.glob("../Common/*.lean") + glob.glob("../*/Proof/*.lean")
modules = sorted(f[3:-5].replace("/", ".") for f in files)
print("import Lean\n" + "".join(f"import {m}\n" for m in modules) + "open Lean\n")
print("def inText : List String := [" + ", ".join(f'"{n}"' for n in sorted(names)) + "]\n")
print('''def rules : List Name := [``Proof.Lark.Prim, ``Proof.Lark.Expr, ``Proof.Lark.Step,
  ``Proof.Lark.Sub, ``Proof.Lark.Den, ``Proof.Lark.HasR, ``Proof.Lark.Vis, ``Proof.Lark.Learn,
  ``Proof.Lark.Kont, ``Proof.While.Step, ``Proof.Stack.Step]

run_meta do
  let env ← getEnv
  let text := inText.map String.toName
  let mut bad := 0
  for n in text do
    unless env.contains n do
      logError m!"in the text but not in Lean: {n}"
      bad := bad + 1
  let mut count := 0
  for i in rules do
    let some (.inductInfo info) := env.find? i | throwError "{i} is not inductive"
    for c in info.ctors do
      count := count + 1
      unless text.contains c do
        logError m!"in Lean but not in the text: {c}"
        bad := bad + 1
  if bad == 0 then
    IO.println s!"languages.tex: {text.length} names exist in Lean, and all {count} rules are in the text"''')
PY
(cd .. && lake build $(sed -n "/^import Lean$/d; s/^import //p" "$tmp/Names.lean") > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; })
(cd .. && lake env lean "$tmp/Names.lean")

tectonic languages.tex > "$tmp/latex" 2>&1 || { cat "$tmp/latex"; exit 1; }
if grep Overfull "$tmp/latex"; then exit 1; fi
echo "languages.pdf: built"
