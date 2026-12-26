"""Writes the chapters of the book with the code from the Lean files put in.

    python3 build.py OUT      writes OUT/book.tex and OUT/chapters/*.tex

The chapters are LaTeX, with these commands, each on a line of its own:

    \\code{X, Y}       the declarations X and Y, without their comments
    \\statement{X}     a theorem without its proof
    \\eval{N}{e}       the expression e after #eval in namespace N, and its answer
    \\source{F}       the whole file F, for files that are not Lean
    \\source{F}{x, y} only the functions and theorems x and y of the Lark file F
    \\says{X}          what Lean says about the declaration X, from the test above it.
                       X may also be a command, as #print axioms Y
    \\run{X a b}        one of the programs here, run with these arguments, and what it says. Files that it
                       writes are not kept
    \\theorem{X}{t}    a line in the list of theorems, where t says in words what X says. The file, the
                       chapters that show X and the axioms are put in. The list must have the same
                       theorems as Audit.lean

and in the text \\lean{X} for a name, which must exist. All names are complete,
as Book.Sums.compile_right. \\index{X} puts X in the index with the place where it stands, and
\\index{X|see{Y}} sends the reader from X to Y, which must be in the index. An unknown name is an error, and so is a line that
is wider than the page, and a label that is used twice.
"""
import itertools
import pathlib
import re
import subprocess
import sys
import tempfile
import textwrap
import unicodedata

HERE = pathlib.Path(__file__).resolve().parent
TOP = HERE.parent
WIDTH = 73
LONG = 30  # lines, after which code may go on over a page break

# Declarations that refer to each other stand together, and any of their names gives all of them.
DECL = re.compile(r"^(?:@\[[^]]*\] *)?(?:(?:private|protected|noncomputable|partial) +)*"
                  r"(?:theorem|def|abbrev|inductive|structure|class|instance) +([^\s:({\[]+)")
# The colours of code. For each language: its words, those that a name to be defined follows, and how a remark begins.
LEAN = """mutual end theorem def abbrev inductive structure class instance fn where by with match fun if then else do let
    return deriving induction generalizing calc have obtain intro rintro at show exact refine rfl simp simpa rw omega using
    unfold split cases constructor decide"""
LARK = """module import type measure fn theorem match with end if then else let in by induction compute rewrite arith and or
    not implies true false"""
WORDS = {kind: (set(words.split()), set(names.split()), remark) for kind, words, names, remark in [
    ("code", LEAN, "theorem def abbrev inductive structure class", r"/-.*?-/|--[^\n]*"),
    ("lark", LARK, "fn theorem type measure module", r"\(\*.*?\*\)"),
    ("prove", LARK, "theorem", r"--[^\n]*"),
    ("while", "requires ensures while invariant measure do end if then else skip and or not true false", "", r"--[^\n]*"),
    ("p", "var procedure return begin end while do if then else call print is", "procedure", r"(?!)"),
    ("lcore", ":let", ":let", r"--[^\n]*"),
    ("cub", ":let", ":let", r"--[^\n]*"),
    ("command", "", "", r"(?!)")]}
TOKEN = r"""(?P<remark>%s)|(?P<string>"[^"\n]*")|(?P<command>\#\w+)|(?P<case>(?<![\w)\]}'])\.[^\W\d][\w']*)
    |(?P<name>:?[^\W\d][\w'!?]*(?:\.[\w'!?]+)*)|(?P<number>\d+)|(?P<other>.)"""


def blocks(text):
    """The pieces of a file: (namespace, comment or test above, the piece itself)."""
    space, above, lines, i = [], [], text.split("\n"), 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("namespace "):
            space.append(line.split()[1])
        elif line.startswith("end ") and space and line.split()[1] == space[-1]:
            space.pop()
        elif line.startswith("/-"):
            above = [line]
            while "-/" not in lines[i]:
                i += 1
                above.append(lines[i])
        elif line.startswith("#guard_msgs"):
            pass
        elif line.strip():
            piece = [line]
            while i + 1 < len(lines) and lines[i + 1].strip():
                i += 1
                piece.append(lines[i])
            yield ".".join(space), "\n".join(above), "\n".join(piece)
            above = []
        i += 1


def index():
    names, evals = {}, {}
    for path in sorted(TOP.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        for space, above, piece in blocks(path.read_text(encoding="utf-8")):
            piece = re.sub(r"^variable [^\n]* in\n(?:/--.*?-/\n)?", "", piece, flags=re.S)
            found = DECL.match(piece)
            if found:
                names[f"{space}.{found[1]}" if space else found[1]] = (above, piece, path)
            elif piece.startswith("mutual\n"):
                piece = re.sub(r"^/--.*?-/\n", "", piece, flags=re.M | re.S)
                for name in filter(None, map(DECL.match, piece.split("\n"))):
                    names[f"{space}.{name[1]}" if space else name[1]] = (above, piece, path)
            elif piece.startswith("#eval "):
                evals[space, piece[6:]] = above
            elif piece.startswith("#"):
                names[piece] = (above, piece, path)
    return names, evals


def number(path):
    """What a chapter is called: 7 for 07-reading.tex, and A for a-lean.tex."""
    first = path.stem.split("-")[0]
    return str(int(first)) if first.isdigit() else first.upper()


def shown():
    """The chapters where each name stands in one of the commands above."""
    where = {}
    for path in sorted((HERE / "chapters").glob("[0-9]*.tex")):
        text = path.read_text(encoding="utf-8")
        for m in re.finditer(r"\\(?:code|statement|says|lean)\{([^}]*)\}", text):
            for name in m[1].replace("\\_", "_").split(","):
                found = where.setdefault(name.strip(), [])
                if number(path) not in found:
                    found.append(number(path))
    return where


def message(above):
    """What Lean answers, from the comment above #guard_msgs."""
    text = re.sub(r"\s*-/$", "", above)
    return re.sub(r"^/--\s*(info|error): ", "", text)


def mark(text, kind, styles, escape):
    """The text with colours. styles has a pattern for each sort of word, and escape is for the rest."""
    words, defining, remark = WORDS[kind]
    out, last = [], ""
    for m in re.finditer(TOKEN % remark, text, re.X | re.S):
        sort, word = m.lastgroup, m[0]
        if sort == "name" and word[0] == ":" and word not in words:
            out.append(escape(":"))
            word = word[1:]
        if sort == "name":
            final = word.split(".")[-1]
            sort = ("keyword" if word in words else "defined" if last in defining else
                    "type" if final[:1].isupper() and words else "other")
        if word.strip():
            last = word
        sort = {"command": "keyword", "case": "type"}.get(sort, sort)
        out.append("\n".join(styles[sort] % escape(line) if line else "" for line in word.split("\n"))
                   if sort in styles else escape(word))
    return "".join(out)


STYLES = {"keyword": r"\kw{%s}", "defined": r"\df{%s}", "type": r"\ty{%s}", "string": r"\str{%s}",
          "number": r"\nr{%s}", "remark": r"\rem{%s}"}


def escape(text):
    return re.sub(r"[\\{}]", lambda m: "\\" + {"\\": "bs", "{": "lb", "}": "rb"}[m[0]] + "{}", text)


def listing(text, kind="code"):
    """Code, or an answer from Lean, as LaTeX."""
    for line in text.split("\n"):
        if len(line) > WIDTH:
            raise SystemExit(f"wider than the page: {line}")
    if kind in WORDS:
        panel = "longcode" if text.count("\n") >= LONG else "shortcode"
        return (f"\\begin{{panel}}{{{panel}}}\n\\begin{{codetext}}\n{mark(text, kind, STYLES, escape)}"
                "\n\\end{codetext}\n\\end{panel}")
    return f"\\begin{{panel}}{{answer}}\n\\begin{{answertext}}\n{escape(text)}\n\\end{{answertext}}\n\\end{{panel}}"


def join(text):
    """Puts code and its answer in one panel."""
    return text.replace("\\end{panel}\n\\joined\n\n\\begin{panel}{answer}", "\\tcblower")


def runs(text, listing):
    """Runs the programs in the text, from a directory that looks like the top but may be written in."""
    with tempfile.TemporaryDirectory() as there:
        for path in TOP.iterdir():
            (pathlib.Path(there) / path.name).symlink_to(path)

        def one(m):
            name, *rest = m[1].split()
            done = subprocess.run([TOP / ".lake/build/bin" / name, *rest], cwd=there, text=True, timeout=60,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            lines = done.stdout.rstrip().split("\n") if done.stdout.strip() else []
            command = listing("lake exe " + m[1], "command")
            if not lines:
                return command
            answer = "\n".join(textwrap.fill(line, WIDTH, subsequent_indent="    ") if len(line) > WIDTH else line
                               for line in lines)
            return command + "\n\\joined\n\n" + listing(answer, "answer")

        return re.sub(r"^\\run\{(.*)\}$", one, text, flags=re.M)


def theorems(text, find):
    """The list of theorems, which must have the same ones as Audit.lean."""
    audit = {name: above for above, name in re.findall(
        r"/-- (info: [^/]*) -/\n#guard_msgs in #print axioms (\S+)", (TOP / "Audit.lean").read_text(encoding="utf-8"))}
    listed, where, last = [], shown(), None

    def plain(name):
        return name.replace("_", "\\_")

    def one(m):
        nonlocal last
        name, words = m[1], m[2]
        listed.append(name)
        path = find(name)[2].relative_to(TOP).as_posix()
        heading = "" if path == last else f"\\infile{{{plain(path)}}}\n\n"
        last = path
        axioms = re.search(r"\[(.*)\]", audit.get(name, ""), re.S)
        count = len(axioms[1].split(",")) if axioms else 0
        if count < 3:
            words += " \\emph{Needs " + ("no axioms" if count == 0 else f"{count} axioms") + ".}"
        chapters = where.get(name, [])
        note = f"chapter{'s' if len(chapters) > 1 else ''}~{' and '.join(chapters)}" if chapters else ""
        return f"{heading}\\entry{{{plain(name)}}}{{{note}}}{{{words}}}\n"

    text = re.sub(r"^\\theorem\{([^}]*)\}\{(.*)\}$", one, text, flags=re.M)
    if listed and sorted(listed) != sorted(audit):
        wrong = sorted(set(listed) ^ set(audit)) or "one of them twice"
        raise SystemExit(f"the list of theorems is not that in Audit.lean: {wrong}")
    return text


def expand(text, names, evals, listing=listing):
    """The text of a chapter with the commands above carried out."""
    def find(name):
        if name not in names:
            raise SystemExit(f"not in the Lean files: {name}")
        return names[name]

    def code(m):
        return listing("\n\n".join(find(n.strip())[1] for n in m[1].split(",")))

    def statement(m):
        return listing(re.sub(r" :=(?: by)?(?:\n|$).*", "", find(m[1])[1], flags=re.S))

    def evaluate(m):
        if (m[1], m[2]) not in evals:
            raise SystemExit(f"not evaluated in {m[1]}: {m[2]}")
        question = listing("#eval " + m[2])
        return question + "\n\\joined\n\n" + listing(message(evals[m[1], m[2]]), "answer")

    def source(m):
        return listing((TOP / m[1]).read_text(encoding="utf-8").strip(), m[1].split(".")[-1])

    def pieces(m):
        """Some functions and theorems of a Lark file. They stand with an empty line between."""
        parts = (TOP / m[1]).read_text(encoding="utf-8").strip().split("\n\n")
        shown = []
        for name in map(str.strip, m[2].split(",")):
            start = re.compile(rf"(?:\(\*\|\n)?((?:fn|theorem|type) {re.escape(name)}\b)")
            part = next((p for p in parts if start.match(p)), None)
            if part is None:
                raise SystemExit(f"not in {m[1]}: {name}")
            shown.append(start.sub(r"\1", part, count=1).removesuffix("\n|*)"))
        return listing("\n\n".join(shown), "lark")

    def says(m):
        return listing(message(find(m[1])[0]), "answer")

    text = re.sub(r"^\\code\{(.*)\}$", code, text, flags=re.M)
    text = re.sub(r"^\\statement\{(.*)\}$", statement, text, flags=re.M)
    text = re.sub(r"^\\eval\{([\w.]+)\}\{(.*)\}$", evaluate, text, flags=re.M)
    text = re.sub(r"^\\source\{([^}]*)\}\{([^}]*)\}$", pieces, text, flags=re.M)
    text = re.sub(r"^\\source\{([^}]*)\}$", source, text, flags=re.M)
    text = re.sub(r"^\\says\{(.*)\}$", says, text, flags=re.M)
    text = runs(theorems(text, find), listing)
    for name in re.findall(r"\\lean\{([^}]*)\}", text):
        find(name.replace("\\_", "_"))
    return text


class Entries:
    """The index at the end of the book: each entry, and the places where it was marked."""
    MARK = re.compile(r"\\index\{((?:[^{}]|\{[^{}]*\})*)\}")

    def __init__(self):
        self.count, self.places, self.see = 0, {}, {}

    def take(self, text, mark, where=lambda text: None):
        """The text with every \\index changed to a mark with a number. where says, from the text before it, where it is."""
        def one(m):
            entry, _, other = m[1].partition("|")
            if other:
                self.see[entry] = re.fullmatch(r"see\{(.*)\}", other)[1]
                return ""
            self.count += 1
            self.places.setdefault(entry, []).append((self.count, where(text[:m.start()])))
            return mark % self.count
        return self.MARK.sub(one, text)

    @staticmethod
    def key(entry):
        """What an entry is sorted by: only its words, and without accents."""
        plain = unicodedata.normalize("NFKD", re.sub(r"\\\w+|[{}]", "", entry))
        return "".join(c for c in plain if not unicodedata.combining(c)).casefold()

    def groups(self, places):
        """The lines of the index, with one list for each letter. places writes the places of an entry."""
        lines = {entry: f"{entry}, {places(found)}" for entry, found in self.places.items()}
        for entry, other in self.see.items():
            if other not in self.places or entry in self.places:
                raise SystemExit(f"in the index: {entry}, see {other}")
            lines[entry] = f"{entry}, \\emph{{see}} {other}"
        for _, group in itertools.groupby(sorted(lines, key=self.key), lambda entry: self.key(entry)[0]):
            yield [lines[entry] for entry in group]


def main():
    out = pathlib.Path(sys.argv[1])
    (out / "chapters").mkdir(parents=True, exist_ok=True)
    names, evals = index()
    (out / "book.tex").write_text((HERE / "book.tex").read_text(encoding="utf-8"), encoding="utf-8")
    labels, entries = {}, Entries()
    for path in sorted((HERE / "chapters").glob("*.tex")):
        for label in re.findall(r"\\label\{([^}]*)\}", path.read_text(encoding="utf-8")):
            if label in labels:
                sys.exit(f"{path.name}: the label {label} is also in {labels[label]}")
            labels[label] = path.name
        text = join(expand(path.read_text(encoding="utf-8"), names, evals))
        text = re.sub(r"^(Proved|Tested|Assumed) &", r"\\\1 &", text, flags=re.M)
        (out / "chapters" / path.name).write_text(entries.take(text, r"\place{%d}"), encoding="utf-8")
    groups = entries.groups(lambda found: "\\pages{" + ",".join(str(n) for n, _ in found) + "}")
    text = "\n\\nextletter\n".join("".join(f"\\indexed{{{line}}}\n" for line in group) for group in groups)
    (out / "chapters" / "index.tex").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
