"""Tests for enkelcheck, on programs written here.

    tests.py ENKEL MACHINE                      what small programs print, and what is said of faulty ones
    tests.py ENKEL MACHINE BOOK VM SEED COUNT   compares it with the compiler in the directory BOOK, and with
                                                VM, the machine in C, on the book's programs and random ones

MACHINE is growcheck, which runs the code and says if the verifier accepts it.
"""
import collections, concurrent.futures, glob, os, random, re, struct, subprocess, sys, tempfile

# A program, what it prints, and what stops it.
PROGRAMS = [
    ("var n; procedure square[x]; return x * x; begin n is 1; while n <= 5 do begin call square[n]; "
     "print rval; n is n + 1 end end.", "1 4 9 16 25", ""),
    ("procedure f[n]; if n < 2 then return 1 else begin call f[n - 1]; return n * rval end; "
     "begin call f[10]; print rval end.", "3628800", ""),
    ("const k = 3; array A:4, B:2; var i; begin A.k is 7; i is 4; A.i is 8; print A.3; print B.0; print B.(5 - 4) end.",
     "7 8 0", ""),
    ("var i; begin do begin print i; i is i + 1 end while i < 3; if i = 3 then print 9; if i # 3 then print 8 "
     "else print 7 end.", "0 1 2 9 7", ""),
    ("procedure p[a]; const c = 5; var x; begin print x; x is a + c; print x; return; print 0 end; "
     "begin call p[1]; call p[2]; print rval end.", "0 6 0 7 0", ""),
    ("begin print 100 - 10 - 1; print 2 + 3 * 4; print - 7 / 2; print -7 % 2; print 13 and 6; print 13 or 6; "
     "print 13 xor 6; print 2147483647 + 1 end.", "89 14 -3 -1 4 15 11 -2147483648", ""),
    ("begin print (1 = 1); end.", None, "1:16: expected ')', found '='"),
    ("begin emit 72; emit 105; emit 10 end.", "Hi", ""),
    ("begin print 1; return; print 2 end.", "1", ""),
    (".", "", ""),
    ("{ a comment {\n } print 5.", "5", ""),
    ("var x; begin print 1; print 1 / x end.", "1", "division by zero"),
    ("array A:1; print A.(-2).", "", "no such memory address"),
    ("emit 256.", "", "not a character"),
    # the machine has room for 256 values
    ("print " + "(1 + " * 255 + "1" + ")" * 255 + ".", "256", ""),
    ("print " + "(1 + " * 256 + "1" + ")" * 256 + ".", "257", "stack overflow"),
    # what is wrong, and where
    ("x is 1.", None, "1:1: 'x' is not declared"),
    ("var x,\n  x; .", None, "2:3: 'x' is declared twice"),
    ("const c = 1; c is 2.", None, "1:14: 'c' is a constant and cannot be changed"),
    ("array A:3; print A.3.", None, "1:20: 'A' has elements 0 to 2, not 3"),
    ("array A:3; print A.", None, "1:20: expected an index, found the end of the file"),
    ("array A:0; .", None, "1:9: an array needs at least one element"),
    ("array A:4096; .", None, "1:1: the arrays and variables do not fit in memory"),
    ("procedure f[a]; ; call f[].", None, "1:24: 'f' takes 1 argument, given 0"),
    ("print 2147483648.", None, "1:7: number too large: 2147483648"),
    ("print 1", None, "1:8: expected '.', found the end of the file"),
    ("print 1 ! 2.", None, "1:9: unexpected character '!'"),
    ("{ x", None, "1:1: comment is never closed"),
]
VERIFIED = "the code does what the program does, and is verified"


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


def small(enkel, machine, directory):
    source, target = os.path.join(directory, "program.p"), os.path.join(directory, "program.vm")
    for text, prints, wrong in PROGRAMS:
        write(source, text)
        code, out, err = run([enkel, source])
        said = why((code, out, err)).removeprefix(source + ":")
        if prints is None:
            if (code, said) != (1, wrong):
                sys.exit(f"FAIL: {text}: {said}")
            continue
        full = wrong == "stack overflow"
        if (" ".join(out.decode().split()), said) != (prints, "" if full else wrong):
            sys.exit(f"FAIL: {text}: {out} {said}")
        promise = run([enkel, "-c", source, target])[1].decode().strip()
        if promise.endswith(VERIFIED) == full:
            sys.exit(f"FAIL: {text}: {promise}")
        for how in [], ["-C"]:
            result = run([machine, *how, target])
            if why(result) != wrong or not full and result[1] != out:
                sys.exit(f"FAIL: {text} on the machine: {result}")
    refused = sum(prints is None for _, prints, _ in PROGRAMS)
    print(f"OK    {len(PROGRAMS) - refused} programs do the same before and after compiling, and {refused} are refused")


class Writer:
    """Random programs that the grammar allows and where the names are right."""

    def __init__(self, r):
        self.r = r
        self.arrays = {f"A{i}": r.randint(1, 6) for i in range(r.randint(0, 2))}
        self.vars = ["rval"] + [f"g{i}" for i in range(r.randint(1, 3))]
        self.consts = {f"c{i}": r.choice([0, 1, 2, 65, 2**31 - 1]) for i in range(r.randint(0, 2))}
        self.procs = {f"p{i}": r.randint(0, 3) for i in range(r.randint(0, 3))}
        self.locals, self.fresh = [], 0

    def number(self):
        return str(self.r.choice([0, 1, 1, 2, 3, 5, 10, 100, 2**31 - 1]))

    def element(self, depth):
        name = self.r.choice(list(self.arrays))
        x = self.r.random()
        if x < 0.4:
            return f"{name}.{self.r.randrange(self.arrays[name])}"
        if x < 0.7:
            return f"{name}.{self.r.choice(self.vars + self.locals)}"
        return f"{name}.({self.expression(depth - 1)} and 3)"

    def expression(self, depth):
        r, x = self.r, self.r.random()
        if depth <= 0 or x < 0.35:
            if self.arrays and x < 0.08:
                return self.element(depth)
            return r.choice([self.number(), r.choice(self.vars + self.locals + self.locals + list(self.consts))])
        if x < 0.42:
            return "-" + self.expression(0)
        if x < 0.5:
            return f"({self.expression(depth - 1)})"
        op = r.choice("+ + - - * and or xor / %".split())
        right = self.number() if op in "/%" and r.random() < 0.8 else self.expression(depth - 1)
        return f"{self.expression(depth - 1)} {op} {right}"

    def condition(self):
        if self.r.random() < 0.2:
            return self.expression(1)
        return f"{self.expression(1)} {self.r.choice('= # < <= > >='.split())} {self.expression(1)}"

    def statement(self, depth):
        r, x = self.r, self.r.random()
        if x < 0.25:
            target = self.element(1) if self.arrays and r.random() < 0.3 else r.choice(self.vars + self.locals)
            return f"{target} is {self.expression(2)}"
        if x < 0.42:
            return f"print {self.expression(3)}"
        if x < 0.45:
            return f"emit {self.expression(1)} and 127" if r.random() < 0.8 else f"emit {self.expression(1)}"
        if x < 0.58 and self.procs:
            name = r.choice(list(self.procs))
            return f"call {name}[{', '.join(self.expression(1) for _ in range(self.procs[name]))}]"
        if x < 0.62:
            return "return" if r.random() < 0.4 else f"return {self.expression(2)}"
        if x < 0.64 or depth <= 0:
            return ""
        if x < 0.75:
            return "begin " + "; ".join(self.statement(depth - 1) for _ in range(r.randint(1, 4))) + " end"
        if x < 0.88:
            s = f"if {self.condition()} then {self.statement(depth - 1)}"
            return s + f" else {self.statement(depth - 1)}" if r.random() < 0.5 else s
        # Most loops count, so that they come to an end.
        i = r.choice(self.vars + self.locals)
        body = f"begin {self.statement(depth - 1)}; {i} is {i} + 1 end"
        if r.random() < 0.6:
            return f"begin {i} is 0; while {i} < {r.randint(1, 6)} do {body} end"
        return f"do {body} while {i} {r.choice(['<', '#', '<='])} {r.randint(0, 6)}"

    def many(self, depth):
        return "begin\n  " + ";\n  ".join(self.statement(depth) for _ in range(self.r.randint(2, 7))) + "\nend"

    def program(self):
        r, text = self.r, ""
        if self.consts:
            text += "const " + ", ".join(f"{c} = {n}" for c, n in self.consts.items()) + ";\n"
        if self.arrays:
            text += "array " + ", ".join(f"{a}:{n}" for a, n in self.arrays.items()) + ";\n"
        if self.vars[1:]:
            text += "var " + ", ".join(self.vars[1:]) + ";\n"
        for name, n in self.procs.items():
            # Some local names hide global ones.
            names = r.sample(["x", "y", "z", "u", "g0", "c0"], n + r.randint(0, 2))
            self.locals = names
            text += f"procedure {name}[{', '.join(names[:n])}];\n"
            if names[n:]:
                text += "var " + ", ".join(names[n:]) + ";\n"
            hidden, self.arrays = self.arrays, {a: k for a, k in self.arrays.items() if a not in names}
            text += self.many(2) + ";\n"
            self.arrays, self.locals = hidden, []
        return text + self.many(3) + ".\n"


def damage(r, text):
    """Removes, repeats or changes a few words of a program."""
    words = re.findall(r"\w+|\s+|[<>]=|.", text)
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
            words[i] = " " + r.choice("; . , : ( ) [ ] { } ! = <= - begin end if else do while procedure array var const "
                                      "return is x 9 4096 2147483648".split()) + " "
    return "".join(words)


def compare(enkel, machine, book, vm, seed, count, directory):
    sys.path.insert(0, book)
    import asm, enkel as theirs

    def book_says(path):
        """The code that the compiler and the assembler of the book give, or what is wrong with the program."""
        with open(path) as f:
            text = f.read()
        try:
            tree = theirs.Parser(theirs.scan(text)).program()
            theirs.Resolver(tree).resolve()
            out = asm.Assembler("")
            _, code = out.assemble(theirs.Generator(text.splitlines()).program(tree))
            if out.errors:
                sys.exit(f"FAIL: {path}: {out.errors[0]}")
            return b"SVM\x01" + struct.pack(f"<{len(code) + 1}i", len(code), *code)
        except theirs.CompileError as error:
            return f"{path}:{error.line}:{error.col}: {error}"

    def translate(path):
        """The code from enkelcheck and whether the theorems hold for it, or what is wrong with the program."""
        target = path[:-2] + ".vm"
        code, out, err = run([enkel, "-c", path, target])
        if code:
            return err.decode().strip(), False
        with open(target, "rb") as f:
            return f.read(), out.decode().strip().endswith(VERIFIED)

    r = random.Random(seed)
    copied, good, bad = [], [], []
    for path in sorted(glob.glob(os.path.join(book, "samples", "*.p")) + glob.glob(os.path.join(book, "tests", "*.p"))):
        copied.append(os.path.join(directory, os.path.basename(path)))
        with open(path) as f:
            write(copied[-1], f.read())
    for i in range(count):
        text = Writer(r).program()
        good.append(os.path.join(directory, f"r{i}.p"))
        bad.append(os.path.join(directory, f"d{i}.p"))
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
        target = path[:-2] + ".vm"
        c = run([vm, "-v", target])
        first, _, rest = c[2].decode().partition("\n")
        if proved != first.endswith(": verified"):
            return f"FAIL: the theorems hold: {proved}, but the machine in C says {first}"
        if "stopped after" in rest:
            return "endless"
        c = c[0], c[1], rest.encode()
        if run([machine, target]) != c:
            return "FAIL: the model of the machine does something else"
        end = why(c) or "halted"
        full = end in ("stack overflow", "too many nested calls")
        source = run([enkel, path], 0.3 if full else 60)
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
    for path in glob.glob(os.path.join(book, "samples", "*.out")):
        with open(path, "rb") as f:
            if run([enkel, os.path.join(directory, os.path.basename(path)[:-4] + ".p")])[1] != f.read():
                sys.exit(f"FAIL: {path}")


sys.dont_write_bytecode = True
with tempfile.TemporaryDirectory() as directory:
    if len(sys.argv) == 3:
        small(*sys.argv[1:], directory)
    else:
        compare(*sys.argv[1:5], int(sys.argv[5]), int(sys.argv[6]), directory)
