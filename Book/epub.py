"""Builds the ePub from the same chapters as the PDF.

    python3 epub.py DIR FILE      works in DIR and writes FILE

pandoc turns LaTeX into the pages of the ePub, and formulas into MathML. What it cannot do is
done here first: code and figures are replaced by marks, which epub.lua changes back, and the
chapters, sections and exercises get their numbers. A figure is drawn by tectonic, and needs a
line "% alt: ..." above it that says what it shows. At the end every page is read as XML, and
every link followed.
"""
import html
import itertools
import pathlib
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build  # noqa: E402

FIGURE = re.compile(r"^% alt: ([^\n]*)\n(\\begin\{tikzpicture\}.*?\\end\{tikzpicture\})", re.M | re.S)
MACROS = r"""\newcommand{\lean}[1]{\texttt{#1}}
\newcommand{\file}[1]{\texttt{#1}}
\newcommand{\term}[1]{\emph{#1}}
\newcommand{\infile}[1]{\texttt{#1}}
\newcommand{\entry}[3]{\textbf{\texttt{#1}} #2

#3}
"""


def run(command, folder):
    done = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    if done.returncode or "WARNING" in done.stderr:
        raise SystemExit(done.stdout + done.stderr)


def mark(text):
    return f"\\begin{{verbatim}}\n{text}\n\\end{{verbatim}}"


STYLES = {"keyword": "<b>%s</b>", "remark": "<i>%s</i>",
          **{sort: f'<span class="{sort}">%s</span>' for sort in ("defined", "type", "string", "number")}}
COLOURS = "\n".join(re.findall(r"^\\definecolor.*", (HERE / "book.tex").read_text(encoding="utf-8"), re.M))


class Chapter:
    labels = {}  # of the exercises in this chapter and those before it

    def __init__(self, path, number, out):
        self.path, self.number, self.out = path, number, out

    def listing(self, text, kind="code"):
        def escape(text):
            return html.escape(text, quote=False)

        if kind in build.WORDS:
            text = build.mark(text, kind, STYLES, escape)
            kind = "code"
        else:
            text = escape(text)
        name = f"{len(list(self.out.glob('*.html')))}.html"
        (self.out / name).write_text(f'<pre class="{kind}"><code>{text}</code></pre>', encoding="utf-8")
        return mark(f"%%html {name}")

    def figure(self, m):
        name = f"figure{len(list(self.out.glob('*.svg'))) + 1}"
        (self.out / f"{name}.tex").write_text(FIGURE_PAGE % (COLOURS, m[2]), encoding="utf-8")
        run(["tectonic", f"{name}.tex"], self.out)
        run(["pdftocairo", "-svg", f"{name}.pdf", f"{name}.svg"], self.out)
        return mark(f"%%figure {name}.svg {m[1]}")

    def where(self, before):
        """The section that comes last in this text, or else the chapter. Exercises have no section."""
        last = re.findall(r"\\section(?:\{(\S+) |\*)", before)
        return last[-1] if last and last[-1] else self.number

    def text(self, names, evals, entries):
        text = build.expand(self.path.read_text(encoding="utf-8"), names, evals, self.listing)
        text = FIGURE.sub(self.figure, text).replace("\\joined\n", "")
        text = re.sub(r"^\\(?:begin|end)\{panel\}.*\n", "", text, flags=re.M)
        if "tikzpicture" in text:
            raise SystemExit(f"{self.path.name}: a figure without a line \"% alt: ...\"")
        exercises, sections = itertools.count(1), itertools.count(1)
        text = text.replace("\\chapter{", "\\chapter{" + ("" if self.number.isdigit() else "Appendix ") + f"{self.number} ")
        text = re.sub(r"\\section\{", lambda m: f"\\section{{{self.number}.{next(sections)} ", text)
        text = entries.take(text, r"\hypertarget{ix-%d}{}", self.where)

        def exercise(m):
            number = self.labels[m[2]] = f"{self.number}.{next(exercises)}"
            return f"\\textbf{{{number} {m[1]}.}} "

        text = re.sub(r"\\exercise\{([^}]*)\}\\label\{([^}]*)\}", exercise, text)
        text = re.sub(r"\\answer\{([^}]*)\}\{([^}]*)\}", r"\\textbf{\\ref{\1} \2.} ", text)
        text = re.sub(r"\\ref\{(ex:[^}]*)\}", lambda m: self.labels[m[1]], text)
        text = re.sub(r"\\begin\{status\}(.*?)\\end\{status\}", status, text, flags=re.S)
        return text


def places(found):
    """Links to the places of an entry. In an ePub there are no pages, so they are called by their sections."""
    first = {}
    for n, section in found:
        first.setdefault(section, n)
    return ", ".join(f"\\hyperlink{{ix-{n}}}{{{section}}}" for section, n in first.items())


def index(entries):
    lists = ("\\begin{itemize}\n" + "".join(f"\\item {line}\n" for line in group) + "\\end{itemize}\n"
             for group in entries.groups(places))
    return ("\\chapter{Index}\n\nThe numbers are those of the sections.\n\n\\begin{entries}\n"
            + "\n".join(lists) + "\\end{entries}\n")


def status(m):
    rows = re.split(r"\\\\(?:\[\d+pt\])?\n", m[1].strip() + "\n")
    items = [row.split("&", 1) for row in rows if row.strip()]
    return "\\begin{description}\n" + "\n".join(
        f"\\item[{name.strip()}] {what.strip()}" for name, what in items) + "\n\\end{description}"


FIGURE_PAGE = r"""\documentclass[10pt,tikz,border=2pt]{standalone}
\usepackage{fontspec}
\setmainfont{IBMPlexSans-Regular.otf}
\setmonofont{IBMPlexMono-Regular.otf}[Scale=0.9]
\usetikzlibrary{arrows.meta}
%s
\tikzset{every picture/.append style={execute at begin picture={\pgfsetstrokecolor{accent}}}}
\begin{document}
%s
\end{document}
"""


def check(path):
    """Every page is well formed, and what it links to is in the file."""
    with zipfile.ZipFile(path) as book:
        names = set(book.namelist())
        pages = {n: ET.fromstring(book.read(n)) for n in names if n.endswith((".xhtml", ".opf", ".ncx"))}
    ids = {n: {e.get("id") for e in page.iter()} for n, page in pages.items()}
    for name, page in pages.items():
        for element in page.iter():
            for link in (element.get("href"), element.get("src")):
                if not link or re.match(r"\w+:", link):
                    continue
                target, _, anchor = link.partition("#")
                full = str(pathlib.PurePosixPath(name).parent / target) if target else name
                while re.search(r"[^/]+/\.\./", full):
                    full = re.sub(r"[^/]+/\.\./", "", full, count=1)
                if full not in names or anchor and anchor not in ids[full]:
                    raise SystemExit(f"{name}: a link to nothing: {link}")
    return len(pages)


def main():
    out, target = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]).resolve()
    out.mkdir(parents=True)
    names, evals = build.index()
    chapters = [Chapter(path, build.number(path), out) for path in sorted((HERE / "chapters").glob("*.tex"))]
    entries = build.Entries()
    text = "\n\n".join(chapter.text(names, evals, entries) for chapter in chapters)
    (out / "book.tex").write_text(MACROS + text + "\n\n" + index(entries), encoding="utf-8")
    run(["pandoc", "book.tex", "--from=latex", "--to=epub3", "--math-method=mathml", "--fail-if-warnings",
         f"--lua-filter={HERE / 'epub.lua'}", f"--css={HERE / 'epub.css'}",
         f"--metadata-file={HERE / 'epub.yaml'}", "--top-level-division=chapter",
         "--toc-depth=2",
         f"--output={target}"], out)
    check(target)
    print(f"{target.name}: built")


main()
