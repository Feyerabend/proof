"""Tests for lambdacheck, on programs written here.

    tests.py LAMBDA MACHINE                      what small programs print, and what is said of faulty ones
    tests.py LAMBDA MACHINE BOOK VM SEED COUNT   compares it with the compiler in the directory BOOK, and with
                                                 VM, the machine in C, on the book's programs and random ones

MACHINE is growcheck, which runs the code and says if the verifier accepts it.
"""
import collections, concurrent.futures, glob, os, random, re, struct, subprocess, sys, tempfile

# A program, what it prints, and what stops it, or what is wrong with it.
PROGRAMS = [
    # the verifier accepts these: the main expression calls nothing
    ("print 1; print (2 + 3 * -4 % 3); print (7 / -2)", "1 2 -3", ""),
    ("let x = 5 in let f y = f0 y in x", None, "1:24: 'f0' is not defined"),
    ("let x = 5 in let f y = y x (y 1) in print x", "5", ""),
    ("let rec f x = f x in print (if f = f then 1 else 2); print (f <> 3)", "1 1", ""),
    ("let f x = x in let g x = x in print (f = g)", "0", ""),
    ("print (if fun x -> x then 1 else 2)", "1", ""),
    ("print (1 < 2); print (2 <= 1); print (3 > 3); print (3 >= 3) # and no more", "1 0 0 1", ""),
    ("print ((print 4) / 0)", "4", "division by zero"),
    ("print (1 + (fun x -> x))", "", "not a number"),
    ("print fun x -> x", "", "not a number"),
    ("print (" + "1 + (" * 254 + "print 1" + ")" * 255, "1 255", ""),
    ("print (" + "1 + (" * 255 + "print 1" + ")" * 256, "1 256", "stack overflow"),
    # and refuses these
    ("let add x y = x + y in let add5 = add 5 in print (add5 10)", "15", ""),
    ("let rec fact n = if n < 2 then 1 else n * fact (n - 1) in let twice f x = f (f x) in print (twice fact 3)",
     "720", ""),
    ("let n = 1 in let f x = x + n in let n = 9 in print (f n); print n", "10 9", ""),
    ("let pair a b = fun f -> f a b in let p = pair (print 1) (print 2) in print (p (fun a b -> b - a))", "1 2 1", ""),
    ("(fun x' -> print x'; print (x' + 1)) (print 6)", "6 6 7", ""),
    ("let five = 5 in print (five (print 3))", "3", "not a reference"),
    ("let rec f x = 1 + f x in f 0", "", "stack overflow"),
    ("let rec f n x = if n = 0 then x else f (n - 1) (x + n) in print (f 100 0)", "5050", ""),
    # what is wrong, and where
    ("", None, "1:1: expected a value, found the end of the program"),
    ("print (1 + )", None, "1:12: expected a value, found ')'"),
    ("let x = 5\nprint x", None, "2:1: expected 'in', found 'print'"),
    ("let rec n = 5 in n", None, "1:9: only a function can be 'let rec'"),
    ("print (2 $ 3)", None, "1:10: unexpected character '$'"),
    ("1 < 2 < 3", None, "1:7: expected 'end', found '<'"),
    ("fun -> 1", None, "1:5: expected a name, found '->'"),
    ("(1; 2", None, "1:6: expected ')', found the end of the program"),
    ("print 2147483648", None, "1:7: number too large: 2147483648"),
    ("let f x = y + z + b in a", None, "1:19: 'b' is not defined"),
    ("(fun x -> (let y = 1 in y) + y) 2", None, "1:25: 'y' is not defined"),
    ("let x = x in x", None, "1:9: 'x' is not defined"),
]
VERIFIED = "and is verified"
REFUSED = "but the verifier refuses it, since it calls functions"
FULL = "stack overflow", "too many nested calls", "out of memory"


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


def small(tool, machine, directory):
    source, target = os.path.join(directory, "program.lam"), os.path.join(directory, "program.vm")
    for text, prints, wrong in PROGRAMS:
        write(source, text)
        if prints is None:
            code, _, err = run([tool, source])
            said = err.decode().strip().removeprefix(source + ":")
            if (code, said) != (1, wrong):
                sys.exit(f"FAIL: {text}: {said}")
            continue
        full = wrong in FULL
        promise = run([tool, "-c", source, target])[1].decode().strip()
        verdict = run([machine, "-n", target])[1].decode()
        if promise.endswith(REFUSED) != ("CALLI" in verdict):
            sys.exit(f"FAIL: {text}: {promise}, but {verdict}")
        if promise.endswith(VERIFIED) != ("not verified" not in verdict):
            sys.exit(f"FAIL: {text}: {promise}, but {verdict}")
        for how in [], ["-C"]:
            result = run([machine, *how, target])
            if why(result) != wrong or not full and " ".join(result[1].decode().split()) != prints:
                sys.exit(f"FAIL: {text} on the machine: {result}")
        if "in f 0" in text:
            continue        # the program itself never ends
        result = run([tool, source])
        if (" ".join(result[1].decode().split()), why(result)) != (prints, "" if full else wrong):
            sys.exit(f"FAIL: {text}: {result}")
    refused = sum(prints is None for _, prints, _ in PROGRAMS)
    print(f"OK    {len(PROGRAMS) - refused} programs do the same before and after compiling, and {refused} are refused")


class Writer:
    """Random programs. A type is None for a number, and (a, b) for a function from a to b. Most programs keep
    to the types, but a few take a value of the wrong type now and then."""

    def __init__(self, r):
        self.r = r
        self.wrong = r.choice([0, 0, 0, 0.03])
        self.quiet = r.random() < 0.2       # no calls outside the functions
        self.inside = 0

    def type(self, depth=2):
        r = self.r
        return None if depth == 0 or r.random() < 0.5 else (self.type(depth - 1), self.type(depth - 1))

    def name(self):
        return self.r.choice(["x", "y", "f", "g", "h", "n", "a'", "_b", "long_name"])

    def bind(self, names, x, t):
        return [(y, u) for y, u in names if y != x] + [(x, t)]

    def number(self):
        return str(self.r.choice([0, 1, 1, 2, 3, 5, 10, 100, 2**31 - 1]))

    def function(self, names, t, depth):
        """The parameters of a function of type t, and its body."""
        params = []
        while t is not None and (not params or self.r.random() < 0.7):
            x = self.name()
            params.append(x)
            names = self.bind(names, x, t[0])
            t = t[1]
        self.inside += 1
        body = self.expression(names, t, depth - 1)
        self.inside -= 1
        return " ".join(params), body

    def atom(self, names, t):
        """Something small of type t."""
        if self.r.random() < self.wrong:
            t = self.type()
        known = [x for x, u in names if u == t]
        if known and self.r.random() < 0.75:
            return self.r.choice(known)
        if t is None:
            return self.number()
        x = self.name()
        self.inside += 1
        body = self.atom(self.bind(names, x, t[0]), t[1])
        self.inside -= 1
        return f"(fun {x} -> {body})"

    def expression(self, names, t, depth):
        r, x = self.r, self.r.random()
        if depth <= 0 or x < 0.1:
            return self.atom(names, t)
        sub = lambda t: self.expression(names, t, depth - 1)
        if x < 0.35 and (self.inside or not self.quiet):
            known = [(y, u) for y, u in names if u is not None and u[1] == t]
            if known and r.random() < 0.8:
                f, u = r.choice(known)
                return f"({f} ({sub(u[0])}))"
            a = self.type(1)
            return f"(({sub((a, t))}) ({sub(a)}))"
        if x < 0.5:
            u, y = self.type(), self.name()
            if u is not None and r.random() < 0.7:
                params, body = self.function(names, u, depth)
                return f"(let {y} {params} = {body} in {self.expression(self.bind(names, y, u), t, depth - 1)})"
            return f"(let {y} = {sub(u)} in {self.expression(self.bind(names, y, u), t, depth - 1)})"
        if x < 0.6:
            # it counts down, so it ends if nobody calls it with a large number
            f, n = r.sample(["f", "g", "h", "n", "x"], 2)
            self.inside += 1
            inner = self.expression(self.bind(self.bind(names, f, (None, t)), n, None), t, depth - 2)
            stop = self.expression(self.bind(names, n, None), t, 1)
            self.inside -= 1
            step = f"{f} ({n} - 1)" if r.random() < 0.6 or t is not None else f"{inner} + {f} ({n} - 1)"
            rest = self.expression(self.bind(names, f, (None, t)), t, depth - 1)
            return f"(let rec {f} {n} = if {n} < 1 then {stop} else {step} in {rest})"
        if x < 0.7:
            return f"(if {sub(self.type(1))} then {sub(t)} else {sub(t)})"
        if x < 0.78:
            return f"({sub(self.type(1))}; {sub(t)})"
        if t is not None:
            params, body = self.function(names, t, depth)
            return f"(fun {params} -> {body})"
        if x < 0.86:
            return f"(print {sub(None)})"
        if x < 0.9:
            return f"(-{sub(None)})"
        if x < 0.92:
            u = self.type()
            return f"({sub(u)} {r.choice(['=', '<>'])} {sub(u)})"
        op = r.choice("+ + - - * / % < > = <> <= >=".split())
        return f"({sub(None)} {op} {self.number() if op in '/%' and r.random() < 0.8 else sub(None)})"

    def program(self):
        lines = [f"print {self.expression([], None, 5)}" for _ in range(self.r.randint(1, 3))]
        return ";\n".join(lines) + "\n"


def damage(r, text):
    """Removes, repeats or changes a few words of a program."""
    words = re.findall(r"[\w']+|\s+|[<>]=|<>|->|.", text)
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
            words[i] = " " + r.choice("let rec in fun if then else print -> <> <= < = + - * / % ( ) ; # ? ' x y f "
                                      "nobody 7 2147483648".split()) + " "
    return "".join(words)


def compare(tool, machine, book, vm, seed, count, directory):
    sys.path.insert(0, book)
    import asm
    theirs = __import__("lambda")

    def book_says(path):
        """The code that the compiler and the assembler of the book give, or what is wrong with the program."""
        with open(path) as f:
            text = f.read()
        try:
            text = theirs.Generator().program(theirs.Parser(theirs.scan(text)).program())
            out = asm.Assembler("")
            _, code = out.assemble(text)
            if out.errors:
                sys.exit(f"FAIL: {path}: {out.errors[0]}")
            return b"SVM\x01" + struct.pack(f"<{len(code) + 1}i", len(code), *code)
        except theirs.CompileError as error:
            return f"{path}:{error.line}:{error.col}: {error}"

    def translate(path):
        """The code from lambdacheck and what it says about it, or what is wrong with the program."""
        target = path[:-4] + ".vm"
        code, out, err = run([tool, "-c", path, target])
        if code:
            return err.decode().strip(), ""
        with open(target, "rb") as f:
            return f.read(), out.decode().strip()

    r = random.Random(seed)
    copied, good, bad = [], [], []
    verdicts = collections.Counter()
    for path in sorted(glob.glob(os.path.join(book, "samples", "*.lam")) + glob.glob(os.path.join(book, "tests", "*.lam"))):
        copied.append(os.path.join(directory, os.path.basename(path)))
        with open(path) as f:
            write(copied[-1], f.read())
    for i in range(count):
        text = Writer(r).program()
        good.append(os.path.join(directory, f"r{i}.lam"))
        bad.append(os.path.join(directory, f"d{i}.lam"))
        write(good[-1], text)
        write(bad[-1], damage(r, text))

    def one(path):
        """Compiles a program, runs it in C and as the language says, and gives how it ended."""
        want = book_says(path)
        got, promise = translate(path)
        if got != want:
            return f"FAIL: {got[:200]!r}, but in the book {want[:200]!r}"
        if isinstance(got, str):
            return "refused"
        target = path[:-4] + ".vm"
        c = run([vm, "-v", target])
        first, _, rest = c[2].decode().partition("\n")
        accepted = first.endswith(": verified")
        if accepted != promise.endswith(VERIFIED):
            return f"FAIL: {promise}, but the machine in C says {first}"
        verdicts[accepted] += 1
        if "stopped after" in rest:
            return "endless"
        c = c[0], c[1], rest.encode()
        if run([machine, *([] if accepted else ["-C"]), target]) != c:
            return "FAIL: the model of the machine does something else"
        end = why(c) or "halted"
        full = end in FULL
        source = run([tool, path], 0.3 if full else 60)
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
    print(f"      the machine in C verifies the {verdicts[True]} programs that call no function in the main expression, "
          f"and refuses the {verdicts[False]} others")
    for path in glob.glob(os.path.join(book, "samples", "*.out")):
        with open(path, "rb") as f:
            if run([tool, os.path.join(directory, os.path.basename(path)[:-4] + ".lam")])[1] != f.read():
                sys.exit(f"FAIL: {path}")


sys.dont_write_bytecode = True
with tempfile.TemporaryDirectory() as directory:
    if len(sys.argv) == 3:
        small(*sys.argv[1:], directory)
    else:
        compare(*sys.argv[1:5], int(sys.argv[5]), int(sys.argv[6]), directory)
