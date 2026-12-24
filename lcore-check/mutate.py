"""Damage the terms of library.lcore one place at a time, and compare the verdicts of lcorecheck and of
the C kernel. A term that lcorecheck accepts and the C kernel rejects is no error in itself, since
lcorecheck is more lenient in some places; run.sh says which differences are allowed.

usage: mutate.py LCORECHECK LCORE LIBRARY [STEP]"""
import re, subprocess, sys, tempfile, os
from concurrent.futures import ThreadPoolExecutor

checker, kernel, library = sys.argv[1:4]
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
lines = [l for l in open(library).read().splitlines() if l.strip() and not l.startswith("--")]
swaps = {"true": "false", "false": "true", "zero": "(succ zero)", "Nat": "Bool", "Bool": "Nat",
         "Unit": "Empty", "Empty": "Unit", "inl": "inr", "inr": "inl", "fst": "snd", "snd": "fst",
         "Type": "Type_1", "Type_1": "Type", "star": "zero", "Π": "Σ", "Σ": "Π", "Level": "Nat",
         "lzero": "(lsuc lzero)", "lsuc": "succ"}
word = re.compile(r"[A-Za-z_][A-Za-z0-9_']*|Π|Σ")

def damaged():
    for i, line in enumerate(lines):
        sign = " = " if line.startswith(":let") else " "
        head, body = (line.split(" = ", 1) if sign == " = " else ("data", line.split(" ", 1)[1]))
        found = list(word.finditer(body))
        bound = sorted({m.group(1) for m in re.finditer(r"[(,] ?(\w+) :", body)} |
                       {x for m in re.finditer(r"\\([^.]*)\.", body) for x in m.group(1).split()} - {"_"})
        for m in found:
            w = m.group()
            if w.startswith("Type_") and w[5:] in bound:
                others = ["Type", f"Type_(lsuc {w[5:]})"] + [f"Type_{b}" for b in bound if b != w[5:]][:2]
            else:
                others = [swaps[w]] if w in swaps else [b for b in bound if b != w][:3] if w in bound else []
            for o in others:
                yield i, (":let it" if sign == " = " else head) + sign + body[:m.start()] + o + body[m.end():]

def judge(case):
    i, command = case
    text = "\n".join(lines[:i] + [command]) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lcore", delete=False) as f:
        f.write(text)
    a = subprocess.run([checker, f.name], capture_output=True, text=True, timeout=60)
    b = subprocess.run([kernel], input=text, capture_output=True, text=True, timeout=60)
    os.unlink(f.name)
    return a.returncode, b.returncode, lines[i].split()[1], command.removeprefix(":let it = ")

cases = list(damaged())[::step]
with ThreadPoolExecutor(8) as pool:
    answers = list(pool.map(judge, cases))
count = {}
for a, b, name, term in answers:
    kind = ("accepted" if a == 0 else "rejected" if a == 1 else f"code {a}",
            "accepted" if b == 0 else "rejected" if b == 1 else f"code {b}")
    count[kind] = count.get(kind, 0) + 1
    if kind[0] != kind[1]:
        print(f"lcorecheck {kind[0]}, C {kind[1]}: {name} = {term}")
for (a, b), n in sorted(count.items()):
    print(f"{n:5}  lcorecheck {a}, C {b}")
