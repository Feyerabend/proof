"""Tests for growcheck, on programs written here.

    tests.py CHECK                     what it says of small programs, and what they print
    tests.py CHECK VM SEED COUNT       compares it with VM, the machine in C, on random programs
    tests.py -T CHECK VM SEED COUNT    the same with coroutines and threads
"""
import collections, concurrent.futures, os, random, re, struct, subprocess, sys, tempfile

CODES = {name: code for code, name in enumerate(
    "HALT PUSH ADD SUB MUL PRINT JMP JZ DUP DROP SWAP OVER ROT LT EQ LOAD STORE CALL RET DIV MOD "
    "AND OR XOR LOADM STOREM EMIT NEW GETF SETF LEN CALLI CORO RESUME YIELD COSTATE SLICE TAS".split())}
# How many values the simple instructions take and leave.
SIMPLE = dict(ADD=(2, 1), SUB=(2, 1), MUL=(2, 1), DIV=(2, 1), MOD=(2, 1), LT=(2, 1), EQ=(2, 1),
              PRINT=(1, 0), DUP=(1, 2), DROP=(1, 0), SWAP=(2, 2), OVER=(2, 3), ROT=(3, 3),
              AND=(2, 1), OR=(2, 1), XOR=(2, 1))
# Short pieces of code that use memory and blocks, with # for a small number, and what they take and leave.
PIECES = [("PUSH # LOADM", 0, 1), ("PUSH # SWAP STOREM", 1, 0), ("PUSH # EMIT", 0, 0), ("PUSH # NEW", 0, 1),
          ("PUSH 3 NEW DUP PUSH # PUSH # SETF", 0, 1), ("PUSH 3 NEW SWAP OVER SWAP PUSH # SWAP SETF", 1, 1),
          ("DUP PUSH # GETF", 1, 2), ("DUP LEN", 1, 2), ("PUSH # GETF", 1, 1), ("LEN", 1, 1), ("NEW", 1, 1),
          ("EMIT", 1, 0), ("LOADM", 1, 1), ("STOREM", 2, 0), ("GETF", 2, 1), ("SETF", 3, 0)]
# The same for coroutines. Two of them are in memory, at 10 and 11, for all to use.
THREADS = [("PUSH @ LOADM PUSH # RESUME", 0, 1), ("PUSH @ LOADM PUSH # RESUME", 0, 1),
           ("PUSH @ LOADM PUSH # RESUME", 0, 1), ("PUSH @ LOADM OVER RESUME", 1, 2), ("YIELD", 1, 1),
           ("YIELD", 1, 1), ("PUSH # YIELD", 0, 1), ("PUSH @ LOADM COSTATE", 0, 1), ("PUSH # TAS", 0, 1),
           ("PUSH * SLICE", 0, 0), ("PUSH @ LOADM PUSH 1 NEW DROP PUSH # RESUME", 0, 1)]
# These read and change what is saved.
DAMAGE = [("PUSH @ LOADM PUSH 2 GETF PUSH ? GETF", 0, 1), ("PUSH @ LOADM PUSH ? GETF", 0, 1),
          ("PUSH @ LOADM PUSH 2 GETF LEN", 0, 1), ("PUSH @ LOADM PUSH ? PUSH ? SETF", 0, 0),
          ("PUSH @ LOADM PUSH 2 GETF PUSH ? PUSH ? SETF", 0, 0),
          ("PUSH @ LOADM PUSH 2 PUSH ? NEW SETF", 0, 0), ("RESUME", 2, 1), ("COSTATE", 1, 1)]
SMALL = [0, 0, 1, 1, 2, 2, 3, 65, 255, 4095, 4096, -1]
SIZES = [0, 1, 2, 3, 10, 20000, 21843, 32766, 65534, 65535, -1]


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
    ("PUSH 12 PUSH 10 AND PRINT PUSH 12 PUSH 10 OR PRINT PUSH -1 PUSH 10 XOR PRINT HALT", "verified",
     "8 14 -11", 0),
    ("PUSH 72 EMIT PUSH 105 EMIT HALT", "verified", "Hi", 0),
    ("PUSH 7 PUSH 5 STOREM PUSH 7 LOADM PRINT PUSH 8 LOADM PRINT HALT", "verified", "5 0", 0),
    # a block that holds itself
    ("PUSH 2 NEW DUP PUSH 1 PUSH 9 SETF DUP DUP PUSH 0 SWAP SETF DUP PUSH 0 GETF OVER EQ PRINT "
     "DUP LEN PRINT PUSH 1 GETF PRINT HALT", "verified", "1 2 9", 0),
    # 200000 blocks, of which one is in use at a time
    ("PUSH 200000 PUSH 9 NEW DROP PUSH 1 SUB DUP JZ 14 JMP 2 HALT", "verified", "", 0),
    ("PUSH 40000 NEW PUSH 25532 NEW HALT", "verified", "", 0),
    ("PUSH 40000 NEW PUSH 25533 NEW HALT", "verified", "trap: out of memory at 5", 1),
    ("PUSH 40000 NEW DROP PUSH 40000 NEW HALT", "verified", "", 0),
    ("PUSH 1 NEW PRINT HALT", "verified", "trap: not a number at 3", 1),
    ("PUSH 1 LEN HALT", "verified", "trap: not a reference at 2", 1),
    ("PUSH 4096 LOADM HALT", "verified", "trap: no such memory address at 2", 1),
    ("PUSH 256 EMIT HALT", "verified", "trap: not a character at 2", 1),
    ("PUSH -1 NEW HALT", "verified", "trap: bad size at 2", 1),
    ("PUSH 2 NEW PUSH 2 GETF HALT", "verified", "trap: index out of bounds at 5", 1),
    # programs that are refused, but run with checks
    ("PUSH 20 PUSH 8 CALLI 1 PRINT HALT LOAD 0 LOAD 0 ADD RET",
     "at 4: CALLI, whose target is not known before running", "40", 0),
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
            if (" ".join((out + err).decode("latin-1").split("\n")).strip(), code) != (prints, status):
                sys.exit(f"FAIL: {text}: {how} {code} {out} {err}")
    accepted = sum(says == "verified" for _, says, _, _ in PROGRAMS)
    print(f"OK    {accepted} programs verified and {len(PROGRAMS) - accepted} refused, and all run")


def program(r, threads=False):
    """Functions that keep count of their values, and in every third program some words that do not."""
    arity = [0] + [r.randint(0, 3) for _ in range(r.randint(0, 4))]
    pieces = PIECES
    if threads:
        arity[1:3] = [1, 1]
        pieces = r.choice([[], PIECES[:9]]) + THREADS + (DAMAGE if r.random() < 0.4 else [])
    faulty, code, start, calls = r.random() < 0.35, [], [], []
    for function, depth in enumerate(arity):
        start.append(len(code))
        if threads and not function:
            for place in 10, 11:
                calls.append((len(code) + 3, r.randrange(1, len(arity))))
                code += words(f"PUSH {place} CORO 0 STOREM")
            code += words(f"PUSH {r.choice([0, 1, 2, 3, 5, 8, 20])} SLICE")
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
                code.append(r.choice([-5, 99, 200]) if r.random() < 0.2 else r.randrange(38 if threads else 32))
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
            elif x < 0.8 or threads and x < 0.93:
                piece, takes, leaves = r.choice([p for p in pieces if function or "YIELD" not in p[0]])
                if takes <= depth:
                    numbers = SIZES if piece == "PUSH # NEW" else SMALL
                    code += words(re.sub("[#@*?]", lambda m: str(
                        r.choice(numbers) if m[0] == "#" else r.choice([10, 11]) if m[0] == "@"
                        else r.randint(0, 9) if m[0] == "*" else r.randint(-1, 6)), piece))
                    depth += leaves - takes
            elif x < 0.81 and len(arity) > 1:
                called = r.randrange(1, len(arity))
                if arity[called] <= depth:
                    calls.append((here + 1, called))
                    code += [CODES["PUSH"], 0, CODES["CALLI"], arity[called]]
                    depth += 1 - arity[called]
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


def compare_threads(check, vm, seed, count, directory):
    r = random.Random(seed)
    paths = [os.path.join(directory, f"{i}.vm") for i in range(count)]
    for path in paths:
        write(path, program(r, True))

    def one(path):
        c = run([vm, "-g", "copy", "-s", path])
        if c[0] == 4:
            return path, None, None, False
        # The statistics come last.
        errors = [line for line in c[2].decode().splitlines(True) if not re.match("gc: |co: ", line)]
        switched = not re.search(rb"co: 0 switches", c[2])
        c = c[0], c[1], "".join(errors).encode()
        return path, run([check, "-T", path]) == c, re.sub(r"trap: | at .*\s*", "", c[2].decode()) or "halted", switched

    endless, switches, ends = 0, 0, collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for path, same, end, switched in pool.map(one, paths):
            if same is None:
                endless += 1
            elif not same:
                sys.exit(f"FAIL: seed {seed}, program {os.path.basename(path)} with threads: {end}")
            else:
                switches += switched
                ends[end] += 1
    print(f"OK    {count - endless} random programs with threads do the same in C, and {switches} of them switch "
          f"({endless} endless ones left out)")
    print("      they end so: " + ", ".join(f"{end} {n}" for end, n in ends.most_common()))


def compare(check, vm, seed, count, directory):
    r = random.Random(seed)
    paths = [os.path.join(directory, f"{i}.vm") for i in range(count)]
    for path in paths:
        write(path, program(r))
    said = run([check, "-n", *paths])[1].decode().splitlines()

    def one(path):
        c = run([vm, "-g", "copy", "-v", path])
        if b"stopped after" in c[2]:
            return path, None, None, None
        first, _, rest = c[2].decode().partition("\n")
        first = first.replace("not verified, ", "not verified: ").replace(": running with every check", "")
        c = c[0], c[1], rest.encode()
        runs = [run([vm, "-g", "copy", "-C", path]), run([check, path]), run([check, "-C", path])]
        end = re.sub(r"trap: | at .*\s*", "", c[2].decode()) or "halted"
        return path, first, all(x == c for x in runs), end

    seen, ends = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for (path, first, same, end), verdict in zip(pool.map(one, paths), said, strict=True):
            if first is None:
                seen["endless"] += 1
            elif first != verdict or not same:
                sys.exit(f"FAIL: seed {seed}, program {os.path.basename(path)}: {first} / {verdict}, same run: {same}")
            else:
                seen[re.sub(r".*: ", "", verdict)] += 1
                ends[end] += 1
    print(f"OK    {count - seen['endless']} random programs do the same in C: {seen['verified']} verified, the others "
          f"refused for {len(seen) - 1 - ('endless' in seen)} reasons ({seen['endless']} endless ones left out)")
    print("      they end so: " + ", ".join(f"{end} {n}" for end, n in ends.most_common()))


with tempfile.TemporaryDirectory() as directory:
    if len(sys.argv) == 2:
        small(sys.argv[1], directory)
    elif sys.argv[1] == "-T":
        compare_threads(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), directory)
    else:
        compare(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), directory)
