# proof

*Machine-checked proofs about seven small programming languages, and a book that explains them, by Set Lonnert.*

A test shows that a program did the right thing once. A proof can say that it always does. This repository takes
seven small languages, with their compilers, checkers and machines, and proves things of that kind about them: that
the compiled code does what the program does, that a program the checker accepts never gets stuck, that a verifier
can be trusted when it lets a machine leave out its checks. The proofs are written in
[Lean](https://lean-lang.org), which checks every step.

The book, *What the Program Does*, tells how it all works and why the proofs look as they do. It is for readers who can
program but have not used Lean:

- [Book/book.pdf](Book/book.pdf), or [Book/book.epub](Book/book.epub) for a reading device

## Where it comes from

The languages were not made up for the proofs. They come from two books with code of their own, where they are built and
tested but, for the most part, not proved:

- [*The Language Stack*](https://github.com/Feyerabend/stack) builds **Lark**, a functional language with refinement
  types, and **lcore**, a small proof kernel for Martin-Löf type theory (MLTT) and homotopy type theory (HoTT).
- [*Growing a Machine*](https://github.com/Feyerabend/grow) builds a **stack machine** with a verifier, in C, and three
  languages that are compiled to it: **enkel/0**, with procedures and arrays, **basal/0**, a small Basic, and
  **lambda/0**, where functions are values.

The seventh, **While**, has only assignment and loops. It was added here as the simplest place to begin.

Those books ask how a language is built. This repository asks the next question: how do we know that it works? It can be
read without them. An early version of the proofs about Lark and lcore is also in `stack`, in `comp/proof`; this is where
they have grown since.

## What is proved

| Language | The main results |
|---|---|
| While | If the checker accepts a program, it ends as promised. The code for a stack machine gives the same answer. The reader takes exactly the files that its grammar allows |
| The machine | A program that the verifier accepts does the same without the checks as with them, and never reads or writes outside its arrays |
| enkel/0, basal/0 | The compiled code prints what the program prints, and stops when it stops and for the same reason, unless the machine is full first. It is also known which programs the verifier accepts |
| lambda/0 | The same for the compiler. The verifier refuses all code that calls a function, but the code is proved safe without it |
| Lark | An accepted program never gets stuck, and its answer has its type. Theorems about a program can be written in its file, and those the kernel accepts are true when the program runs |
| lcore | The type theory is consistent, without univalence and the circle. There is a checker where every yes comes with a proof |

There is also a kernel for cubical type theory, where univalence is a definition that one can compute with. It is tested,
and not proved right.

The proofs are about models written in Lean, and not about the C and Python code of the two books. The two are compared by
running them, on the programs of the books and on thousands of random ones. That a file is read as its grammar says
is proved for While and Lark, but only tested for the others. The `README.md` in each folder says what is proved there and what is not, and the last chapter of
the book is about what remains to be trusted.

The definitions and theorems are also written out in ordinary mathematical notation, for all but lcore, in
[spec/languages.pdf](spec/languages.pdf). A summary in Swedish is in [SAMMANFATTNING.md](SAMMANFATTNING.md).

## Other roads to the same place

Little here is new as mathematics. The methods are well known, and others have gone much further with each of them:

- **Proved compilers for real languages.** [CompCert](https://compcert.org) compiles C, and is proved in Rocq (once called
  Coq). [CakeML](https://cakeml.org) compiles a dialect of ML down to machine code, has a proved parser and type inference, and
  compiles itself. They are meant to be used, and are large. The compilers here fit in a few files, and stop at a machine
  that is itself a model.
- **Textbooks with proofs that run.** [Software Foundations](https://softwarefoundations.cis.upenn.edu), in Rocq, and
  [Concrete Semantics](http://concrete-semantics.org) by Nipkow and Klein, in Isabelle, are the nearest relatives of the book,
  and both begin with a language much like While. [The Hitchhiker's Guide to Logical
  Verification](https://lean-forward.github.io/hitchhikers-guide/2024) does it in Lean. They teach the subject broadly, with
  languages made for teaching. This book teaches less of the theory, and follows languages that already existed, with their
  limits: 32-bit numbers, and room for 256 values.
- **Verifiers for bytecode.** [Jinja](https://isabelle.in.tum.de/~nipkow/pubs/Jinja/), by Klein and Nipkow, has a language
  like Java, its virtual machine, a bytecode verifier and a compiler, all proved in Isabelle.
  [WasmCert](https://github.com/WasmCert) does the same kind of work for WebAssembly. The machine here is far smaller, and has no
  types: its verifier counts values on the stack.
- **Checkers for conditions and refinement types.** [Dafny](https://dafny.org) and
  [Liquid Haskell](https://ucsd-progsys.github.io/liquidhaskell/) let one write what a program promises, and ask an SMT solver
  whether it holds. They accept far more programs than the checkers for While and Lark. Here the solver is a small
  procedure for linear inequalities, and it is proved that its yes is right.
- **Proof checkers that are proved.** [MetaRocq](https://github.com/MetaRocq/metarocq) and
  [Lean4Lean](https://arxiv.org/abs/2403.14064) do for Rocq and Lean what is done here for lcore. Their theories are much larger.
- **Univalence that computes.** [Cubical Agda](https://agda.readthedocs.io/en/latest/language/cubical.html) is a full proof
  assistant of the kind that `Lcore/Cubical/` is a small model of.

If you need a compiler or a checker for real work, use one of those.

## What is different here

1. **Several languages, one frame.** What a language is, and when one carries out another, is said once, in `Common/`.
   Imperative, functional and machine languages all fit in it, and `Common/README.md` tells how to add a new one.
2. **Proofs about code that was already there.** All the compilers but the one for While were written for another book, before there were any
   proofs. Those here give the same code, so what is awkward in them could not be tidied away. When a verifier refuses
   a program that is right, or a machine runs out of room, there is a theorem that says when.
3. **What is not proved is said.** The chapters of the book end by saying what has been proved, what has only been tested, and what is assumed.
4. **It is small enough to read.** It needs Lean and nothing else, not even its library Mathlib, and it is checked in a few minutes.
5. **The book cannot show code that fails.** Its code is fetched from the Lean files, and Lean's answers are checked each time it is built.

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

The book is the place to begin. To read the Lean files, download the repository and open `tools/proofview.html` in a browser.
It holds all the files, with colours for each language, and needs no network and no server. `make view` makes it anew after a change.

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

Each `run.sh` can also be run on its own. `make compare` needs the repositories
[stack](https://github.com/Feyerabend/stack) and [grow](https://github.com/Feyerabend/grow). If they lie beside this one:

```
make compare STACK=$PWD/../stack GROW=$PWD/../grow
```

Without the variables it looks in `../GitHub`. It writes nothing there.

## The idea behind lcore

lcore is the object of study, and Lean is the metalanguage, used to prove theorems *about* it. lcore is small enough to read,
and HoTT can be built into the kernel itself.

Lean cannot take the place of lcore as a kernel for HoTT. Identity proofs are unique in Lean,
so univalence with its computation rule is contradictory there (`Lcore/Proof/Identity.lean`). The
cubical kernel is therefore a program written in Lean, not a library of Lean theorems.
