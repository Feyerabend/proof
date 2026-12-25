"""Tests for basalcheck, on programs written here.

    tests.py BASAL MACHINE                      what small programs print, and what is said of faulty ones
    tests.py BASAL MACHINE BOOK VM SEED COUNT   compares it with the compiler in the directory BOOK, and with
                                                VM, the machine in C, on the book's programs and random ones

MACHINE is growcheck, which runs the code and says if the verifier accepts it.
"""
import collections, concurrent.futures, glob, os, random, re, struct, subprocess, sys, tempfile

PUT = "LET M = -2147483647 - 1\nPRINT M;\nPRINT \" \";\nPRINT 0;\nPRINT \" \";\nPRINT -10;\nPRINT \"!\""
FALLS = "GOSUB S\n! S\nPRINT 1\nLET N = N + 1\nIF N < 2 THEN\nRETURN\nENDIF\nEND"

# A program, what it prints, and what stops it, or what is wrong with it.
PROGRAMS = [
    ("LET A = 15\nLET B = 6\nWHILE A <> B DO\nIF B < A THEN\nLET A = A - B\nELSE\nLET B = B - A\nENDIF\nENDWHILE\nPRINT A",
     "3", ""),
    ("FOR I = 1 TO 5\nGOSUB SQUARE\nNEXT I\nEND\n! SQUARE\nPRINT I * I\nRETURN\n", "1 4 9 16 25", ""),
    ("FOR I = 3 TO 1 STEP -1\nFOR J = I TO 7 STEP 3\nPRINT J;\nPRINT \"\"\nNEXT J\nNEXT I", "3 6 2 5 1 4 7", ""),
    ("FOR K = 0 TO 3\nON K GOTO A, B\nPRINT 0\nGOTO C\n! A\nPRINT 1\nGOTO C\n! B\nPRINT 2\n! C\nNEXT K", "0 1 2 0", ""),
    (PUT, "-2147483648 0 -10!", ""),
    ("LET a = 1\nLET A = 2\nPRINT a + A * -a / +2 # a comment", "0", ""),
    ("GOTO IN\nWHILE N < 3 DO\nPRINT 9\n! IN\nLET N = N + 1\nPRINT N\nENDWHILE", "1 9 2 9 3", ""),
    ("! F\nLET N = N + 1\nPRINT N\nIF N < 3 THEN\nGOTO F\nENDIF\nEND\nRETURN\nPRINT 7", "1 2 3", ""),
    ("GOSUB R\nPRINT D\nEND\n! R\nIF D < 5 THEN\nLET D = D + 1\nGOSUB R\nENDIF\nRETURN", "5", ""),
    ("PRINT\nPRINT \"it's\";", "it's", ""),
    ("", "", ""),
    ("PRINT 1\nPRINT 1 / X", "1", "division by zero"),
    # the machine has room for 256 values
    ("PRINT " + "(1 + " * 255 + "1" + ")" * 255, "256", ""),
    ("PRINT " + "(1 + " * 256 + "1" + ")" * 256, "257", "stack overflow"),
    # programs that break the rule: the machine has to check their code as it runs
    ("PRINT 1\nRETURN", "1", "return without call"),
    (FALLS, "1 1", ""),
    ("GOSUB A\nGOTO A\n! A\nPRINT 1\nLET N = N + 1\nIF N = 2 THEN\nEND\nENDIF\nRETURN", "1 1", ""),
    # what is wrong, and where
    ("GOTO X", None, "1:6: there is no label 'X'"),
    ("! X\n! X", None, "2:3: label 'X' is defined twice"),
    ("FOR I = 1 TO 2", None, "1:1: FOR without NEXT"),
    ("NEXT I", None, "1:1: NEXT without FOR"),
    ("FOR I = 1 TO 2\nNEXT J", None, "2:1: expected NEXT I"),
    ("FOR I = 1 TO 2 STEP 0\nNEXT I", None, "1:21: STEP cannot be 0"),
    ("FOR I = 1 TO 2 STEP N\nNEXT I", None, "1:16: STEP must be a number, such as 2 or -1"),
    ("ON K GOTO A B", None, "1:6: expected labels separated by commas"),
    ("IF A THEN", None, "1:6: expected a comparison such as = or <, found 'THEN'"),
    ("IF A = 1", None, "1:9: expected 'THEN', found the end of the line"),
    ("IF A = 1 THEN\n", None, "2:1: expected 'ENDIF', found the end of the file"),
    ("PRINT 2147483648", None, "1:7: number too large: 2147483648"),
    ("PRINT \"abc", None, "1:7: string is never closed"),
    ("A = 1", None, "1:1: expected a statement, found 'A'"),
    ("PRINT 1 ? 2", None, "1:9: unexpected character '?'"),
]
VERIFIED = "the code does what the program does, and is verified"
CHECKED = "so the machine has to check the code as it runs"


def run(command, seconds=60):
    try:
        done = subprocess.run(command, capture_output=True, timeout=seconds)
        return done.returncode, done.stdout, done.stderr
    except subprocess.TimeoutExpired:
        return None


def why(result):
    """What stopped a program. The machine also says at which address."""
    return re.sub(r"^trap: | at \d+$", "", result[2].decode("latin-1").strip())


def write(path, text):
    with open(path, "w") as f:
        f.write(text)


def small(basal, machine, directory):
    source, target = os.path.join(directory, "program.bas"), os.path.join(directory, "program.vm")
    broken = 0
    for text, prints, wrong in PROGRAMS:
        write(source, text)
        code, out, err = run([basal, source])
        said = why((code, out, err)).removeprefix(source + ":")
        if prints is None:
            if (code, said) != (1, wrong):
                sys.exit(f"FAIL: {text}: {said}")
            continue
        full = wrong == "stack overflow"
        if (" ".join(out.decode().split()), said) != (prints, "" if full else wrong):
            sys.exit(f"FAIL: {text}: {out} {said}")
        promise = run([basal, "-c", source, target])[1].decode().strip()
        breaks = promise.endswith(CHECKED)
        if breaks != (wrong == "return without call" or "N = N + 1\nIF N < 2" in text or "GOTO A\n! A" in text):
            sys.exit(f"FAIL: {text}: {promise}")
        if promise.endswith(VERIFIED) == (full or breaks):
            sys.exit(f"FAIL: {text}: {promise}")
        broken += breaks
        for how in [["-C"]] if breaks else [[], ["-C"]]:
            result = run([machine, *how, target])
            if why(result) != wrong or not full and result[1] != out:
                sys.exit(f"FAIL: {text} on the machine: {result}")
    refused = sum(prints is None for _, prints, _ in PROGRAMS)
    print(f"OK    {len(PROGRAMS) - refused} programs do the same before and after compiling, and {refused} are refused")


class Writer:
    """Random programs. Most of them have their subroutines at the end, and jump only inside them."""

    def __init__(self, r):
        self.r = r
        self.vars = r.sample(["A", "B", "a", "N", "x1", "long_name"], r.randint(1, 5))
        self.routines = [f"S{i}" for i in range(r.randint(0, 3))]
        self.tidy = r.random() < 0.8
        self.fresh = 0
        self.lines = []

    def number(self):
        return str(self.r.choice([0, 1, 1, 2, 3, 5, 10, 100, 2**31 - 1]))

    def expression(self, depth):
        r, x = self.r, self.r.random()
        if depth <= 0 or x < 0.35:
            return r.choice([self.number(), r.choice(self.vars)])
        if x < 0.45:
            return r.choice("--+") + self.expression(0)
        if x < 0.55:
            return f"({self.expression(depth - 1)})"
        op = r.choice("++--*/")
        right = self.number() if op == "/" and r.random() < 0.8 else self.expression(depth - 1)
        return f"{self.expression(depth - 1)} {op} {right}"

    def condition(self):
        return f"{self.expression(1)} {self.r.choice('= <> < <= > >='.split())} {self.expression(1)}"

    def target(self):
        """A label to jump to: in the same routine, or anywhere if the program is not tidy."""
        labels = self.labels if self.tidy else self.labels + self.routines + self.everywhere
        return self.r.choice(labels) if labels else None

    def label(self):
        self.fresh += 1
        name = f"L{self.fresh}"
        self.labels.append(name)
        self.everywhere.append(name)
        return name

    def statement(self, depth):
        r, x, out = self.r, self.r.random(), self.lines.append
        if x < 0.25:
            out(f"LET {r.choice(self.vars)} = {self.expression(2)}")
        elif x < 0.45:
            out(f"PRINT {self.expression(3)}{r.choice(['', '', ';'])}")
        elif x < 0.5:
            out("PRINT" + r.choice(["", ' "a word"', ' "x = ";', ' "";', ' "it\'s # not"']))
        elif x < 0.6 and self.routines:
            out(f"GOSUB {r.choice(self.routines)}")
        elif x < 0.66 and self.target():
            out(f"IF {self.condition()} THEN")
            out(f"GOTO {self.target()}")
            out("ENDIF")
        elif x < 0.68 and self.target():
            out(f"GOTO {self.target()}")
        elif x < 0.71 and self.target():
            what = r.choice(["GOTO", "GOSUB"]) if self.routines else "GOTO"
            names = [r.choice(self.routines) if what == "GOSUB" else self.target() for _ in range(r.randint(1, 3))]
            out(f"ON {self.expression(1)} {what} {', '.join(names)}")
        elif x < 0.75:
            out(f"! {self.label()}")
        elif x < 0.77:
            out(r.choice(["END", "RETURN"]) if self.inside or not self.tidy else "END")
        elif depth > 0 and x < 0.88:
            out(f"IF {self.condition()} THEN")
            self.many(depth - 1, 3)
            if r.random() < 0.5:
                out("ELSE")
                self.many(depth - 1, 3)
            out("ENDIF")
        elif depth > 0:
            v = r.choice(self.vars)
            if r.random() < 0.5:
                step = r.choice(["", " STEP 2", " STEP 1", " STEP -1"])
                out(f"FOR {v} = {self.expression(0)} TO {self.expression(0)}{step}")
                self.many(depth - 1, 3)
                out(f"NEXT {v}")
            else:
                out(f"WHILE {v} < {r.randint(1, 6)} DO")
                self.many(depth - 1, 3)
                out(f"LET {v} = {v} + 1")
                out("ENDWHILE")

    def many(self, depth, most):
        for _ in range(self.r.randint(0, most)):
            self.statement(depth)

    def program(self):
        self.everywhere = []
        for name in [None] + self.routines:
            self.inside, self.labels = name is not None, []
            if self.inside:
                self.lines.append(f"! {name}")
            self.many(3, 7)
            if self.tidy or self.r.random() < 0.7:
                self.lines.append("RETURN" if self.inside else "END")
        return "\n".join(self.lines) + "\n"


def damage(r, text):
    """Removes, repeats or changes a few words of a program."""
    words = re.findall(r"\w+|\s+|[<>]=|.", text) or [" "]
    for _ in range(r.randint(1, 2)):
        i = r.randrange(len(words))
        x = r.random()
        if x < 0.35:
            words[i] = ""
        elif x < 0.5:
            words[i] += " " + words[i]
        elif x < 0.8:
            words[i] = r.choice(words)
        else:
            words[i] = " " + r.choice(["\n", '"', "?"] + "; , ! ( ) = <> < - # LET PRINT IF THEN ELSE ENDIF WHILE DO ENDWHILE "
                                      "GOTO GOSUB RETURN END FOR TO STEP NEXT ON A L1 S0 9 2147483648".split()) + " "
    return "".join(words)


def compare(basal, machine, book, vm, seed, count, directory):
    sys.path.insert(0, book)
    import asm, basal as theirs

    def book_says(path):
        """The code that the compiler and the assembler of the book give, or what is wrong with the program."""
        with open(path) as f:
            text = f.read()
        try:
            text = theirs.Translator(theirs.desugar(theirs.scan(text))).program()
            out = asm.Assembler("")
            _, code = out.assemble(text)
            if out.errors:
                sys.exit(f"FAIL: {path}: {out.errors[0]}")
            return b"SVM\x01" + struct.pack(f"<{len(code) + 1}i", len(code), *code)
        except theirs.CompileError as error:
            return f"{path}:{error.line}:{error.col}: {error}"

    def translate(path):
        """The code from basalcheck and whether the theorems hold for it, or what is wrong with the program."""
        target = path[:-4] + ".vm"
        code, out, err = run([basal, "-c", path, target])
        if code:
            return err.decode().strip(), False
        with open(target, "rb") as f:
            return f.read(), out.decode().strip().endswith(VERIFIED)

    r = random.Random(seed)
    copied, good, bad = [], [], []
    verdicts = collections.Counter()
    for path in sorted(glob.glob(os.path.join(book, "samples", "*.bas")) + glob.glob(os.path.join(book, "tests", "*.bas"))):
        copied.append(os.path.join(directory, os.path.basename(path)))
        with open(path) as f:
            write(copied[-1], f.read())
    for i in range(count):
        text = Writer(r).program()
        good.append(os.path.join(directory, f"r{i}.bas"))
        bad.append(os.path.join(directory, f"d{i}.bas"))
        write(good[-1], text)
        write(bad[-1], damage(r, text))

    def one(path):
        """Compiles a program, runs it in C and as the language says, and gives how it ended."""
        want = book_says(path)
        got, proved = translate(path)
        if got != want:
            return f"FAIL: {got[:200]!r}, but in the book {want[:200]!r}"
        if isinstance(got, str):
            return "refused"
        target = path[:-4] + ".vm"
        c = run([vm, "-v", target])
        first, _, rest = c[2].decode().partition("\n")
        accepted = first.endswith(": verified")
        if proved and not accepted:
            return f"FAIL: the theorems hold, but the machine in C says {first}"
        if accepted and not proved:
            return "FAIL: the machine in C accepts the code, but the program does not follow the rule"
        verdicts[accepted] += 1
        if "stopped after" in rest:
            return "endless"
        c = c[0], c[1], rest.encode()
        if run([machine, *([] if accepted else ["-C"]), target]) != c:
            return "FAIL: the model of the machine does something else"
        end = why(c) or "halted"
        full = end in ("stack overflow", "too many nested calls")
        source = run([basal, path], 0.3 if full else 60)
        if full:
            return end if source is None or source[1].startswith(c[1]) else "FAIL: it is not the beginning"
        return end if (source[1], why(source)) == (c[1], why(c)) else f"FAIL: {source}, but compiled {c}"

    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for what, paths in ("programs of the book", copied), ("random programs", good), ("damaged programs", bad):
            ends = collections.Counter()
            for path, end in zip(paths, pool.map(one, paths)):
                if end.startswith("FAIL"):
                    with open(path) as f:
                        sys.exit(f"{f.read()}\n{os.path.basename(path)}, seed {seed}: {end}")
                ends[end] += 1
            print(f"OK    {len(paths)} {what} give the same code or the same message, and do the same")
            print("      they end so: " + ", ".join(f"{end} {n}" for end, n in ends.most_common()))
    print(f"      the machine in C verifies the {verdicts[True]} programs that follow the rule, "
          f"and refuses the {verdicts[False]} others")
    for path in glob.glob(os.path.join(book, "samples", "*.out")):
        with open(path, "rb") as f:
            if run([basal, os.path.join(directory, os.path.basename(path)[:-4] + ".bas")])[1] != f.read():
                sys.exit(f"FAIL: {path}")


sys.dont_write_bytecode = True
with tempfile.TemporaryDirectory() as directory:
    if len(sys.argv) == 3:
        small(*sys.argv[1:], directory)
    else:
        compare(*sys.argv[1:5], int(sys.argv[5]), int(sys.argv[6]), directory)
