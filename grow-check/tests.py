"""Tests for growcheck, on programs written here.

    tests.py CHECK                     what it says of small programs, and what they print
    tests.py CHECK VM SEED COUNT       compares it with VM, the machine in C, on random programs
"""
import collections, concurrent.futures, os, random, re, struct, subprocess, sys, tempfile

CODES = {name: code for code, name in enumerate(
    "HALT PUSH ADD SUB MUL PRINT JMP JZ DUP DROP SWAP OVER ROT LT EQ LOAD STORE CALL RET DIV MOD".split())}
# How many values the simple instructions take and leave.
SIMPLE = dict(ADD=(2, 1), SUB=(2, 1), MUL=(2, 1), DIV=(2, 1), MOD=(2, 1), LT=(2, 1), EQ=(2, 1),
              PRINT=(1, 0), DUP=(1, 2), DROP=(1, 0), SWAP=(2, 2), OVER=(2, 3), ROT=(3, 3))

# A program, what the verifier says, and then what is printed and the exit status.
PROGRAMS = [
    # 10! with a recursive function at 7
    ("PUSH 10 CALL 7 1 PRINT HALT  LOAD 0 JZ 23 LOAD 0 LOAD 0 PUSH 1 SUB CALL 7 1 MUL RET  PUSH 1 RET",
     "verified", "3628800", 0),
    # counts down from 3
    ("PUSH 3 DUP PRINT PUSH 1 SUB DUP JZ 12 JMP 2 HALT", "verified", "3 2 1", 0),
    ("PUSH 2147483647 PUSH 1 ADD PRINT HALT", "verified", "-2147483648", 0),
    ("PUSH -2147483648 PUSH -1 DIV PRINT HALT", "verified", "-2147483648", 0),
    ("PUSH -7 PUSH 2 DIV PRINT PUSH -7 PUSH 2 MOD PRINT HALT", "verified", "-3 -1", 0),
    ("PUSH 1 PUSH 2 PUSH 3 ROT PRINT PRINT PRINT HALT", "verified", "1 3 2", 0),
    # the traps that are left in a program that is accepted
    ("PUSH 1 PUSH 0 DIV HALT", "verified", "trap: division by zero at 4", 1),
    ("CALL 4 0 HALT CALL 4 0 RET", "verified", "trap: too many nested calls at 4", 1),
    ("CALL 4 0 HALT PUSH 1 PUSH 1 CALL 4 0 RET", "verified", "trap: stack overflow at 4", 1),
    # programs that are refused, but run with checks
    ("99", "at 0: an unknown instruction", "trap: unknown instruction at 0", 1),
    ("JMP", "at 0: an instruction without all its operands", "trap: missing operand at 0", 1),
    ("JMP 9", "at 0: a jump outside the program", "trap: jump out of program at 0", 1),
    ("PUSH 1 CALL 6 -1 HALT RET", "at 2: a call with a negative number of arguments",
     "trap: not enough arguments at 2", 1),
    ("CALL 4 1 HALT RET", "at 0: a call with more arguments than the frame holds",
     "trap: not enough arguments at 0", 1),
    ("PUSH 1 RET", "at 2: RET outside a function", "trap: return without call at 2", 1),
    ("PUSH 1 LOAD 1 HALT", "at 2: LOAD of a local the frame does not have", "trap: no such local at 2", 1),
    ("PUSH 1 STORE 0 HALT", "at 2: STORE to a local the frame does not have", "trap: no such local at 2", 1),
    ("PUSH 1 ADD HALT", "at 2: a pop from a frame with too few values", "trap: stack underflow at 2", 1),
    ("PUSH 1 " * 257 + "HALT", "at 512: more values than the stack has room for",
     "trap: stack overflow at 512", 1),
    ("PUSH 1", "at 2: the program can run off its end", "trap: ran off the end of the program at 2", 1),
    ("JMP 3 HALT 0", "verified", "", 0),
    ("JMP 1", "at 1: a jump into the middle of an instruction", "trap: missing operand at 1", 1),
    # never wrong when they run, but the verifier cannot know that
    ("PUSH 1 JZ 6 PUSH 1 HALT", "at 6: paths meet with different numbers of values", "", 0),
    ("PUSH 1 CALL 9 0 CALL 9 1 HALT PUSH 1 RET", "at 5: a function called with different numbers of arguments",
     "", 0),
    ("CALL 4 0 HALT PUSH 1 PUSH 1 JZ 3 RET", "at 3: code shared by two functions", "", 0),
]


def words(text):
    return [CODES[w] if w in CODES else int(w) for w in text.split()]


def write(path, code):
    with open(path, "wb") as f:
        f.write(b"SVM\x01" + struct.pack(f"<{len(code) + 1}i", len(code), *code))


def run(command, seconds=60):
    try:
        done = subprocess.run(command, capture_output=True, timeout=seconds)
        return done.returncode, done.stdout, done.stderr
    except subprocess.TimeoutExpired:
        return None


def small(check, directory):
    path = os.path.join(directory, "program.vm")
    for text, says, prints, status in PROGRAMS:
        write(path, words(text))
        said = run([check, "-n", path])[1].decode().strip().split(": ", 1)[1].removeprefix("not verified: ")
        if said != says:
            sys.exit(f"FAIL: {text}: {said}")
        for how in [], ["-C"]:
            code, out, err = run([check, *how, path])
            if (" ".join((out + err).decode().split("\n")).strip(), code) != (prints, status):
                sys.exit(f"FAIL: {text}: {how} {code} {out} {err}")
    accepted = sum(says == "verified" for _, says, _, _ in PROGRAMS)
    print(f"OK    {accepted} programs verified and {len(PROGRAMS) - accepted} refused, and all run")


def program(r):
    """Functions that keep count of their values, and in every third program some words that do not."""
    arity = [0] + [r.randint(0, 3) for _ in range(r.randint(0, 4))]
    faulty, code, start, calls = r.random() < 0.35, [], [], []
    for function, depth in enumerate(arity):
        start.append(len(code))
        before, open_jumps = {}, []
        for _ in range(r.randint(2, 25)):
            here = len(code)
            before[here] = depth
            for jump in [j for j in open_jumps if j[1] == depth]:
                if r.random() < 0.6:
                    code[jump[0]] = here
                    open_jumps.remove(jump)
            x = r.random()
            if faulty and r.random() < 0.06:
                code.append(r.choice([-5, 99, 200]) if r.random() < 0.2 else r.randrange(21))
                code += [r.randint(-2, 40) for _ in range(r.randint(0, 2))]
            elif x < 0.25 or depth == 0 and x < 0.6:
                code += [CODES["PUSH"], r.choice([0, 1, 2, 3, -1, 7, 100, 70000, 2**31 - 1, -2**31])]
                depth += 1
            elif x < 0.35 and depth:
                code += [CODES["LOAD"], r.randrange(depth)]
                depth += 1
            elif x < 0.42 and depth > 1:
                code += [CODES["STORE"], r.randrange(depth - 1)]
                depth -= 1
            elif x < 0.55 and len(arity) > 1:
                called = r.randrange(1, len(arity))
                if arity[called] <= depth:
                    calls.append((here + 1, called))
                    code += [CODES["CALL"], 0, arity[called]]
                    depth += 1 - arity[called]
            elif x < 0.65 and depth:
                depth -= 1
                back = [a for a, d in before.items() if d == depth]
                if back and r.random() < 0.35:
                    code += [CODES["JZ"], r.choice(back)]
                else:
                    open_jumps.append((here + 1, depth))
                    code += [CODES["JZ"], 0]
            else:
                name = r.choice(list(SIMPLE))
                takes, leaves = SIMPLE[name]
                if takes <= depth:
                    code.append(CODES[name])
                    depth += leaves - takes
        if function and depth == 0:
            code += [CODES["PUSH"], 5]
        code.append(CODES["RET" if function else "HALT"])
        for jump, _ in open_jumps:
            code[jump] = len(code)
            code += [CODES["PUSH"], 9, CODES["RET"]] if function else [CODES["HALT"]]
    for place, called in calls:
        code[place] = start[called]
    return code


def compare(check, vm, seed, count, directory):
    r = random.Random(seed)
    paths = [os.path.join(directory, f"{i}.vm") for i in range(count)]
    for path in paths:
        write(path, program(r))
    said = run([check, "-n", *paths])[1].decode().splitlines()

    def one(path):
        c = run([vm, "-v", path], 1)
        if c is None:
            return path, None, None
        first, _, rest = c[2].decode().partition("\n")
        first = first.replace("not verified, ", "not verified: ").replace(": running with every check", "")
        c = c[0], c[1], rest.encode()
        runs = [run([vm, "-C", path]), run([check, path]), run([check, "-C", path])]
        return path, first, all(x == c for x in runs)

    seen = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for (path, first, same), verdict in zip(pool.map(one, paths), said, strict=True):
            if first is None:
                seen["endless"] += 1
            elif first != verdict or not same:
                sys.exit(f"FAIL: seed {seed}, program {os.path.basename(path)}: {first} / {verdict}, same run: {same}")
            else:
                seen[re.sub(r".*: ", "", verdict)] += 1
    print(f"OK    {count - seen['endless']} random programs do the same in C: {seen['verified']} verified, the others "
          f"refused for {len(seen) - 1 - ('endless' in seen)} reasons ({seen['endless']} endless ones left out)")


with tempfile.TemporaryDirectory() as directory:
    if len(sys.argv) == 2:
        small(sys.argv[1], directory)
    else:
        compare(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), directory)
