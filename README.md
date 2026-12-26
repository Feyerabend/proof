# proof

Machine-checked proofs about seven small languages: **Lark**, a functional language with
refinement types, **While**, a language with assignment and loops, the code of a **stack machine**
with a verifier, three languages that are compiled to that machine, and **lcore**, a proof kernel for Martin-Löf
type theory (MLTT) and homotopy type theory (HoTT). The three are **enkel/0**, with procedures and arrays,
**basal/0**, a small Basic, and **lambda/0**, where functions are values. Lark and lcore belong to the companion code
of a book, in the repository `stack`, and the machine and its three languages to that of another, *Growing a
Machine*, in `grow`.

The definitions and theorems about the languages are written out for people to read in
[spec/languages.pdf](spec/languages.pdf). A short summary in Swedish is in
[SAMMANFATTNING.md](SAMMANFATTNING.md).

## The folders

In a good order for reading, with the simplest language first. Each of the first eight has a `README.md`
that says what is proved there and what is not.

| Folder | Contents |
|---|---|
| [`Common/`](Common/README.md) | What a programming language is here, conditions on integers, and what readers have in common. How to add a language |
| [`While/`](While/README.md) | Assignment and loops. A checker for conditions at the start and end, a stack machine and a compiler to it |
| [`Grow/`](Grow/README.md) | The machine of *Growing a Machine*, its verifier, and its coroutines and threads |
| [`Enkel/`](Enkel/README.md) | enkel/0, with procedures and arrays, and its compiler to that machine |
| [`Basal/`](Basal/README.md) | basal/0, with `GOTO` and `GOSUB`, its compiler to the same machine, and which programs the verifier accepts |
| [`Lambda/`](Lambda/README.md) | lambda/0, with functions as values, its compiler to the same machine, and why its code needs no verifier |
| [`Lark/`](Lark/README.md) | Functions, datatypes and refinement types. A type checker, and theorems about programs |
| [`Lcore/`](Lcore/README.md) | The proof kernel: consistency, a proved checker, a proof language, univalence and the circle |
| [`Book/`](Book/README.md) | A book about the proofs, and the Lean files written for it |
| `spec/` | The specification in LaTeX: what a language is, and the rules and theorems of all but lcore |
| `tools/` | A page for reading all the files in a browser, and a script that checks the proofs once more with two other checkers |

The folders of the languages are divided in the same way: `Proof/` has the model and the theorems, `Check/`
the program that reads files, `tests/` or `tests.py` what it is tried on, and `run.sh` runs the tests. `Lcore/`
holds several programs, with the tests of each beside it. Paths in the text are from the top of the repository.

`Audit.lean` lists the main theorems. The build fails if one of them rests on `sorry` or an unexpected axiom.

## Reading it

Open `tools/proofview.html` in a browser. It holds all the files, with colours for each language, and needs no
network and no server. `make view` makes it anew after a change.

## Running it

You need Lean 4.37.1 (without Mathlib), a C compiler and Python 3.

```
make            # checks all the Lean proofs, and builds the programs in .lake/build/bin
make check      # runs all the tests that need nothing else; make -j4 check is faster
make recheck    # checks the main theorems once more, with two checkers other than Lean's own
make compare    # compares with the code of the two books
make spec       # builds the specification; needs tectonic
make book       # builds the book; needs tectonic, pandoc and poppler
```

Each `run.sh` can also be run on its own. `make compare` needs the repositories `stack` and `grow`, in
`../GitHub` or where the variables `STACK` and `GROW` say. It writes nothing there.

## The idea

- **lcore is the object of study.** It is small enough to read, and HoTT can be built into
  the kernel itself.
- **Lean is the metalanguage.** It is used to prove theorems *about* Lark and *about* the
  rules of lcore.

Lean cannot take the place of lcore as a kernel for HoTT. Identity proofs are unique in Lean,
so univalence with its computation rule is contradictory there (`Lcore/Proof/Identity.lean`). The
cubical kernel is therefore a program written in Lean, not a library of Lean theorems.
