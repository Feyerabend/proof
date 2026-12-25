# proof

Machine-checked proofs about four small languages: **Lark**, a functional language with
refinement types, **While**, a language with assignment and loops, the code of a **stack machine**
with a verifier, and **lcore**, a proof kernel for Martin-Löf type theory (MLTT) and homotopy type
theory (HoTT). Lark and lcore belong to the companion code of a book, in the repository `stack`, and
the machine to that of another, *Growing a Machine*, in `grow`.

The definitions and theorems about the languages are written out for people to read in
[spec/languages.pdf](spec/languages.pdf). A short summary in Swedish is in
[SAMMANFATTNING.md](SAMMANFATTNING.md).

## The idea

- **lcore is the object of study.** It is small enough to read, and HoTT can be built into
  the kernel itself.
- **Lean is the metalanguage.** It is used to prove theorems *about* Lark and *about* the
  rules of lcore.

Lean cannot take the place of lcore as a kernel for HoTT. Identity proofs are unique in Lean,
so univalence with its computation rule is contradictory there (`Proof/Identity.lean`). The
cubical kernel is therefore a program written in Lean, not a library of Lean theorems.

## Running it

You need Lean 4.37.1 (without Mathlib), a C compiler and Python 3.

```
lake build                 # checks all the Lean proofs
./lcore-hott/run.sh        # the extended kernel, and the loops on the circle
./lcore-cubical/run.sh     # the cubical kernel, where funext and ua are definitions
./lcore-check/run.sh       # the proved checker for lcore, compared with the C kernel
./lcore-prove/run.sh       # the proof language and its library, checked by both
./lark-check/run.sh        # checks Lark files with the proved type checker
./while-check/run.sh       # checks While files, with proofs by hand of what is left
./grow-check/run.sh        # verifies and runs small programs for the machine
./spec/run.sh              # builds the specification; needs tectonic too
```

These also need `stack` or `grow`, in `../GitHub` relative to this directory. They write nothing there.

```
./lcore-probes/run.sh      # tries three proofs of Empty on lcore, which must reject them
./lark-probes/run.sh       # runs a shadowing program in every Lark runtime
./lark-check/run.sh stack  # compares with Lark's own checker on every Lark file
./grow-check/run.sh grow   # runs the book's test suite, and compares with the machine in C
./grow-check/run.sh threads  # the same for the machine with coroutines and threads
```

## Contents

| Path | Contents |
|---|---|
| `Proof/Kernel.lean` | Three rules that would each make a kernel like lcore contradictory |
| `Proof/Identity.lean` | Identity proofs are unique in Lean; univalence with β gives `False` |
| `Proof/Language.lean` | What a programming language is here, and what holds for all of them: unique answers, and when one language carries out another |
| `Proof/Lark.lean` | The core of Lark with recursion, datatypes and arithmetic: substitution lemmas, progress, determinism |
| `Proof/Descend.lean` | The refinement relation in its ∀ form, and the safety theorems |
| `Proof/CEK.lean` | The CEK machine, with a proof that it follows the reduction relation `Step` |
| `Proof/Lists.lean` | Lists with refined fields; insertion sort is proved correct |
| `Proof/Quicksort.lean` | Quicksort: it always halts, and the answer is right |
| `Proof/Linear.lean` | A decision procedure for linear inequalities (Fourier–Motzkin), with a soundness proof |
| `Proof/Predicate.lean` | Conditions on integers for any language, and whether one follows from another |
| `Proof/Checker.lean` | The type checker for the Lark model. Whatever it accepts has a derivation |
| `Proof/Measure.lean` | Measures on datatypes, such as the length of a list, and proofs of what is promised about them |
| `Proof/Total.lean` | Functions that recurse on a part of their argument always give an answer |
| `Proof/Equations.lean` | Expressions whose value is certain to exist, and calculation with them |
| `Proof/Simplify.lean` | Simplification by unfolding definitions, choosing cases and using known equations |
| `Proof/Theorems.lean` | A small kernel for theorems about Lark programs. What it accepts is true when the program runs |
| `Proof/CheckerTests.lean` | Programs that the checker accepts, and faulty ones that it rejects |
| `Proof/Reading.lean` | What it means that a reader gives only what a grammar allows, and all of it. Shared by the readers for Lark and While |
| `Proof/While.lean` | A language with assignment and loops, and its steps |
| `Proof/WhileChecker.lean` | A checker for While programs with conditions at the start and end. What it accepts is proved to keep them |
| `Proof/WhileTests.lean` | While programs that the checker accepts, and faulty ones that it rejects |
| `Proof/Stack.lean` | A stack machine, and its steps |
| `Proof/Compile.lean` | A compiler from While to the stack machine, with a proof that the code does what the program does |
| `Proof/CompileTests.lean` | The While programs again, run on the machine, and machines that are stuck |
| `Proof/Grow.lean` | The machine of *Growing a Machine*: calls, 32-bit numbers, a heap and traps, with its checks and without them |
| `Proof/GrowVerifier.lean` | The verifier for its programs. What it accepts is proved to do the same without the checks |
| `Proof/GrowThreads.lean` | Coroutines and threads for the same machine: a coroutine leaves the stack of its caller alone, and goes on where it was |
| `Proof/Substitution.lean` | The terms of lcore, and substitution in them |
| `Proof/TypeTheory.lean` | The type theory of lcore as an object: computation steps and rules |
| `Proof/Model.lean` | A model in which types are relations between terms |
| `Proof/Consistency.lean` | Every rule holds in the model, so `Empty` has no closed proof |
| `Proof/Conversion.lean` | Comparison of types and terms. A yes carries a proof that the two are equal in the model |
| `Proof/LcoreChecker.lean` | A type checker for lcore. A yes carries a proof that the term has its type in the model |
| `Proof/LcoreInt.lean` | The functions on integers in lcore's library compute what they should |
| `Proof/WhileQuestion.lean` | A question about a While program as a type in lcore. If lcore accepts a proof of it, the question is true |
| `Proof/LarkCalls.lean` | The calls that a computation in Lark makes. Values that those calls cannot tell apart give results that cannot be told apart |
| `Proof/LarkQuestion.lean` | What a theorem about a Lark program says, as types in lcore. If lcore accepts a proof of each, the theorem is true |
| `Proof/Audit.lean` | The build fails if a listed theorem rests on `sorry` or an unexpected axiom |
| `spec/` | The specification in LaTeX: what a language is, and the rules and theorems of Lark, While and the stack machines |
| `lark-check/` | Reads Lark files, translates them into programs for the checker, checks them and the theorems in them, can run them, and can write the theorems for lcore and let it judge them |
| `lark-check/Grammar.lean` | The grammar of Lark as rules, from characters to programs |
| `lark-check/GrammarProof.lean` | What the reader for Lark files gives is what the grammar allows |
| `while-check/` | Reads While files and checks them, with proofs in the proof language of what the arithmetic cannot show; its tests |
| `while-check/WhileGrammar.lean` | The grammar of While as rules, from characters to programs |
| `while-check/WhileGrammarProof.lean` | The reader for While files gives a program exactly when the grammar allows it |
| `grow-check/` | Reads program files for the machine of *Growing a Machine*, verifies them and runs them; its tests |
| `lcore-check/` | Reads files in the language of lcore and checks them with the proved checker; its tests |
| `lcore-prove/` | A language for definitions and proofs, which writes terms for the proved checker; its tests |
| `lcore-prove/LANGUAGE.md` | What the proof language is: grammar, terms, steps, files and limits |
| `lcore-prove/library/` | A small library in the proof language: equality, numbers, integers, order, lists and sorting |
| `lark-probes/` | A program where a parameter shadows its function, run in every copy of the CEK and TAC machines |
| `lcore-probes/` | Three closed terms that would prove `Empty` if a rule were too generous |
| `lcore-hott/` | A copy of lcore where `ua` and `S1` can be used, with a proof that the loops on the circle are the integers |
| `lcore-cubical/` | A cubical kernel written in Lean, where the same theorems are proved without axioms |

## What a language is

`Proof/Language.lean` says what the languages have in common: states, a step from one state to
the next, and answers. A new language must prove that an answer takes no step and that a state has at
most one next step. It then gets, among others:

- `Ev.unique`: a program has at most one answer.
- `Simulation.sound`, `Simulation.complete`: if each step of one language is either bookkeeping
  or a step of another, the two give the same answers.

Lark, its CEK machine, While and two stack machines are such languages. So is the
machine of *Growing a Machine*, with threads too, since its time slices are counted in instructions. Languages where
threads run in any order, or with random choices, do not fit, since their steps are not unique.

`Proof/Predicate.lean` is for the checkers. `entail p q` computes whether the condition `q` follows
from `p`, and `entail_sound` says that a yes is right. The variables may come from any type whose
elements can be compared, so each language decides what its conditions are about.

### Adding a language

1. Write the states and the steps in a new file in `Proof/`, with `Step` as an inductive relation.
   `Proof/Stack.lean` is the shortest example. A function `next` that computes the step is useful:
   `next_iff`, that it agrees with `Step`, gives that steps are unique, and programs can be run.
2. Give the `instance : Language`: `Step`, `Final`, and the proofs `final_stops` and `det`.
3. Prove what is special to the language, first of all when a program can get stuck.
4. For a checker, translate the conditions into `Predicate.P` and use `entail` and `entail_sound`, as
   `Proof/WhileChecker.lean` does. What `entail` cannot show can be written for lcore with
   `lcore-prove/ProveWrite.lean`, as in `while-check/WhileLcore.lean`.
5. To compare with a language that is already here, use `Simulation` if every step of one is a step of
   the other or bookkeeping (`Proof/CEK.lean`). If both skip steps of the other, compare whole runs as
   `follow` does in `Proof/Compile.lean`.
6. Add the files to `Proof.lean`, the main theorems to `Proof/Audit.lean`, and the rules to
   `spec/languages.tex` and the list in `spec/run.sh`.

`Proof/Language.lean` and `Proof/Predicate.lean` should not need to change.

`spec/languages.pdf` gives the rules in ordinary notation, with the same names as in Lean.
`spec/run.sh` checks that every name in it exists in Lean and that no rule is left out. It does not
check that a rule says the same thing in both places; Lean's version is what the proofs use.

## Lark

### The language and its machine

The model covers functions, `let`, `if`, recursion, pairs and recursive datatypes with
`match`. Arithmetic and comparisons are included, and a refinement may mention the integer
variables in the context, as in `max : (x : Int) → (y : Int) → {v : Int | x ≤ v ∧ y ≤ v}`.

- `safety`: a program with a derivation never gets stuck.
- `int_sound`: if it answers with an integer, the integer satisfies its type.
- `exists_form_fails`: with recursion, the ∃ form of the refinement relation is wrong. The
  theorems use the ∀ form.
- `cek_iff_step`: the machine halts with a value that reads back as `w` exactly when `Step`
  reduces the program to the value `w`.
- `stuck_iff_done`: the machine never gets stuck; if it has no next step, it is finished.
- `loop_never_halts`: a program that loops in `Step` loops in the machine too.

### Sorting

The fields of a datatype may have refinements with integer parameters, so `sorted n` can be the
type of a sorted list whose elements are at least `n`.

- `sort_correct`: insertion sort always gives an answer, and it is the input in ascending order.
- `join_sound`: joining two sorted lists on either side of a pivot gives a sorted list.
- `quick_correct`: the same as `sort_correct`, for quicksort.
- `quick_eq_sort`: the two give the same answers.
- `type_not_enough`: the type alone does not say that a sort is right. A program that always
  answers `Nil` has the same type. The rest is proved by following the evaluation.

### The type checker

`check e r` in `Proof/Checker.lean` is an ordinary program that answers yes or no.
`check_sound` says that every yes has a derivation, so `safety` applies. `check_int` states the
consequence for integers directly.

- A no means "no derivation found", not that the program is wrong. Nothing is proved about which
  programs are accepted.
- Only linear arithmetic is handled, and as if the numbers were fractions. Products of two
  variables, and conclusions that need the numbers to be whole, may be missed.

### Checking Lark files

`larkcheck FILE` reads an ordinary Lark file, translates it into a program for the checker, and
gives a verdict for each function and for the file as a whole: accepted, rejected or outside.
`larkcheck --run FILE` runs the program in the model. After `lake build` the program is
`.lake/build/bin/larkcheck`.

**What is proved.** `program_safe` says that an accepted program, once translated, never gets
stuck and that its answer satisfies its type. `matrix_correct` in `lark-check/Patterns.lean`
says that splitting up the patterns of a `match` always leads to the branch of the first row
that fits, with the right value for each name.

The reader is proved to follow the grammar, which is written as rules in `lark-check/Grammar.lean`:

- `parse_sound`, `parseThms_sound`: what is read from a text is a program that the text is a way of
  writing, by the rules for characters, tokens and declarations. The statements of theorems are
  included, but not the steps of their proofs. A step that is read wrongly can only make a proof fail.
- `program_iff`, `Program.unique`: tokens that the rules allow as a program are always read, and they
  have only one meaning.

Three things are not proved about the reader: that it divides every text into tokens when the rules
do, that it reads every file with theorems that the rules allow, and that the rules are those of Lark.
The first two could only make it turn down a file that it should take.

**What is tested but not proved.** The translation from what was read to the model is, apart from
the patterns, only tested: that the program in the model means the same as the one in the file. It
is tested against known verdicts for 130 functions, measures and global values, 7 uses of the minus
sign, and 43 runs that give the same answers as Lark's interpreter. The verdicts are also compared
with Lark's own checker (`comp/dev/08/src/refine.py` in `stack`) on 302 distinct files:

| | Lark accepts | Lark cannot show everything | Lark refutes or gives a type error |
|---|---|---|---|
| accepted as a whole | 96 | 0 | 11 |
| rejected | 16 | 58 | 34 |
| partly outside | 40 | 14 | 29 |
| cannot be read | 0 | 0 | 4 |

The 11 and the 16 are listed with reasons in `lark-check/compare.py`. The 11 break rules that are
not checked here: affine use, and the requirement of a `Show` instance.

**Strings.** A string is its bytes. A refinement of a string is about its length, so
`string_length(s)` may be used in conditions. `string_index` and `string_slice` require the
bounds to lie within the string.

**Measures and functions in conditions.** A condition may use a `measure` on a variable:

```
fn append(xs : List(a), ys : List(a)) : {v : List(a) | len(v) == len(xs) + len(ys)} = …
```

The measure is computed for each value in the model, and what is promised about its answer is
proved by structural induction. A non-recursive function in a condition is replaced by its body.

**Outside the translation:**

- comparisons of strings, and conditions on floating-point numbers
- `trait`/`impl`, `import` and mutual recursion
- measures with several parameters, or on anything but variables
- recursive functions, function parameters, products and quotients in conditions

**Assumptions and limits:**

- The types of the built-in functions are assumed. The program is proved safe if they hold.
- Division always has an answer in the model. The translation adds the requirement that the
  denominator is not 0.
- `Int` is unbounded in the model, and floating-point numbers have no values there.
- Whether a program halts is checked only for the functions that theorems use. Affine use is not
  checked.
- There is no proved connection between the model and the code of the Lark compiler.

### Theorems in Lark files

A Lark file can hold theorems about its functions, with proofs. They are written between `(*|`
and `|*)`, which is a comment to Lark itself, and `larkcheck` checks them:

```
(*|
theorem append_nil(xs : List(Int)) : append(xs, Nil) = xs
  by induction xs with
  | Nil => compute
  | Cons(h, t) => compute, rewrite append_nil(t)
  end
|*)
```

A theorem holds for all values of its parameters. `=` means that both sides give the same value.
A condition may stand in front: `if sorted(xs) then sorted(insert(x, xs)) = true`.

| Step | Meaning |
|---|---|
| `compute` | Both sides become the same when they are computed as far as possible |
| `arith` | The sides are equal by linear arithmetic and the known facts |
| `rewrite t(a, b)` | Use the theorem `t`, from left to right. `rewrite <- t(a, b)` goes from right to left |
| `cases e with … end` | One proof for each form that the value of `e` can have |
| `induction x with … end` | As `cases x`, but the theorem may be used for the parts of `x`. Only as the first step |

Steps are separated by commas. A proof that ends with `rewrite` ends with a silent `compute`. If a step
fails, the answer gives its line, the reason, and what remains of the two sides.

`lark-check/theorems.lark` has 12 theorems, among them that `append` is associative, that
`reverse(reverse(xs)) = xs`, and that insertion sort gives a sorted list with the same elements.
`lark-check/false.lark` has 23 theorems that must be turned down: false ones, circular proofs,
and three that could be shown only if a function without an answer had one.

**What is proved.** `checkThms_ok` says that when the program runs in the model, by the relation
`Step`, its functions become values for which every accepted theorem is true. That includes that
the functions the theorems use always give an answer.

**What is not proved.** A theorem is turned into a function that gives the left side for
`true` and the right side for `false`, and it is that function the kernel speaks about. This
translation is only tested.

**Limits:**

- Theorems are about functions at the top level, over `Int`, `Bool`, pairs and datatypes.
  Recursion must be on a part of the argument.
- A type variable cannot be a parameter type: `List(Int)`, but not `List(a)`.
- The type checker must accept both sides, so a division needs a denominator that is known not to
  be 0. The condition in front counts only for the left side.
- A parameter that is a function stands for functions that always give an answer.
- Global values that are not functions are not unfolded, and measures cannot be used.
- There is no search for proofs.

**A second kernel.** `larkcheck --lcore FILE` writes the theorems, with the types and functions they
use, as definitions for lcore. There a theorem is a type and its proof is a term: induction becomes
`indrec`, `rewrite` becomes transport along an equality, and `compute` becomes `refl`. Integers come
from the library of `lcoreprove`, whose `arith` also proves the steps with `arith`. A condition in
front of a theorem becomes an argument: a proof that it is `true`. lcore checks the terms from
scratch, so a proof that is written wrongly is turned down. Whether the types, the functions and the
statements in the output say the same as the Lark file has to be read, or asked with `--kernel`.

lcore accepts all 12 theorems in `lark-check/theorems.lark`, among them that
`reverse(reverse(xs)) = xs` and that insertion sort gives a sorted list with the same elements, and all
27 in `lark-check/lcore.lark`. Of the 23 in `false.lark` nine can be written, and lcore turns eight of
them down. The ninth says that `n / 0 - n / 0 = 0`, which holds in lcore, where `x / 0 = 0`. That a
divisor is not 0 is checked by `larkcheck`, and there the theorem is turned down. The others are left
out, with a comment that says why: a step does not go through, or something in them has no counterpart,
such as a function that calls itself on something other than a part of its argument.

Text is written as a list of bytes. `lark-check/text.lark` has 14 theorems about text and decimal numbers,
nine true and five false. The kernel in C takes about 2^n steps to compare two numbers of size n, which is
too much for letters, so the test does not give it the three theorems where a `match` compares text. Of the
others it accepts seven and turns down three, and one is left out. To check a file by hand:

```bash
cc -std=c11 -O2 -o /tmp/lcore lcore-hott/core/*.c
.lake/build/bin/larkcheck --lcore lark-check/theorems.lark | grep '^:let\|^data' | /tmp/lcore
```

`larkcheck --kernel FILE` settles that question. It takes the program in the model and works out
types in lcore: for each function in the program that is written for lcore, that the function there gives the
same answer as the body in the program, and for each theorem, that the two sides are equal. It builds
the proofs from what `--lcore` writes, and the proved checker for lcore judges them.

- `Book.theorems_true`: if lcore has accepted a proof of each of these types, the theorems are true
  when the program runs.

So `true, by lcore` means that Lean has a proof of `Runs`, the same promise as in `checkThms_ok`,
and a mistake in what is written for lcore can only lead to `no answer`. All 12 theorems in
`theorems.lark` get a yes, all 27 in `lcore.lark` and the 9 true ones in `text.lark`. None of the
false ones there or in `false.lark` does.

A theorem may have functions as parameters, and is then true for every Lark function that always gives an
answer, also one that cannot be written in lcore. The proof uses that the two sides call the function
only finitely many times: a table of those calls can be written in lcore, and there it does what the
function does. The functions may take functions themselves, and datatypes may hold functions, as in a list
of them. Text can be joined, measured and matched on, but there is no counterpart to `string_index`,
`string_slice` and `char_to_string`, or to comparing text outside a `match`. Nothing is known about a
decimal number, so it can only be passed on. Division is covered: `Proof/LcoreInt.lean` proves
that the division in lcore's library rounds towards zero, as in Lark. The
translation to the model is only tested, here too.

## While

A While program assigns to integer variables. It is written with a condition on where it starts and
one on where it ends, and each loop has an invariant. A loop may also have a measure, a number that
decreases in every round and never starts one below 0.

- `check_sound`: if the checker accepts a program and it halts, it ends as promised.
- `check_total`: if every loop has a measure, it does halt.
- `answered_sound`, `answered_total`: the same, if the questions that the checker leaves open have been
  answered with yes in some other way.
- `Question.accepted`: a question is true if lcore accepts a proof of the type that is written for it.
- `proved_sound`, `proved_total`: so if every question has such a proof, the program ends as promised.
- `progress`: no program gets stuck.

The checker computes what has to be true, going backwards through the program, and tries each
condition with `entail`. Products are multiplied out first, so that `s = i * (i + 1)` can be an
invariant. `Proof/WhileTests.lean` has a sum, multiplication, division with a remainder, square root,
a loop in a loop and Euclid's algorithm, and faulty variants that are rejected.

The conditions have no quantifiers and no division.

`while-check/` has a reader and a command for programs in files:

```
requires 0 <= n
ensures 0 <= p

i := 0; p := 1;
while i < n
  invariant 0 <= p
  measure n - i
do
  p := p * (x * x); i := i + 1
end
```

```bash
.lake/build/bin/whilecheck while-check/right/power.while
.lake/build/bin/whilecheck --run while-check/right/power.while x=3 n=4
```

`entail` knows nothing about the sign of `x * x`, so it cannot show that this invariant is kept. The
command then writes the question as a theorem `need1` about integers in lcore, and looks for a proof
in `power.prove` beside the program, in the language of `lcore-prove/LANGUAGE.md`. Without one the
program is not accepted, and the theorem is printed so that it can be copied and proved. The proof is
checked by the proved checker against the question, whatever the file says that it proves. With
`--lcore` the questions and proofs are written as terms, which the C kernel can check too.

The question is written as text for lcore, but nothing depends on the text being right. `whilecheck`
compares the type that lcore has read with `Question.term`, the type in the theorem above, and says no
if they differ. So when it accepts a program it has a proof in Lean of the promise.

The reader is proved to follow the grammar, which is written as rules in `while-check/WhileGrammar.lean`:

- `file_iff`: the reader gives a program for a text exactly when the text is a way of writing that program,
  by the rules for characters, tokens and commands. So it turns down only what the rules do not allow.
- `Text.unique`, `Program.unique`: a text is divided into tokens in only one way, and the tokens are a
  way of writing only one program.

The rules themselves have to be read to see that they say what is meant.

### On the stack machine

`Com.compile` translates a While program into code for the machine in `Proof/Stack.lean`, which has a
stack of integers and jumps to positions in the code.

- `compile_iff`: the program ends in a store exactly when its code does.
- `compile_progress`: the code never gets stuck, also when the program runs for ever.
- `compiled_sound`, `compiled_total`: what is shown about a program holds for its code.

```bash
.lake/build/bin/whilecheck --code while-check/right/power.while
.lake/build/bin/whilecheck --machine while-check/right/power.while x=3 n=4
```

The first writes the code and the second runs it. The proof is about the code as a value in Lean, not
about the text that `--code` writes. `while-check/run.sh` runs that text with a small interpreter in awk.

## The machine of *Growing a Machine*

`Proof/Grow.lean` is a model of the machine in version 4 of the book's specification, instructions 0 to
31: 32-bit numbers, jumps, calls with frames, memory, a heap and traps. The machine comes in two forms. One
makes every check. The other leaves out those that `ch21-verify` leaves out for a program that its verifier has
accepted, and has no next step where the C code would read or write outside its arrays.

`Proof/GrowVerifier.lean` is that verifier. It follows every path through a program once and counts the
values that a call has on the stack. For a program that it accepts:

- `verified_safe`: with the checks, only the traps that the verifier leaves can occur: a full stack, too
  many nested calls, no room on the heap, and those that depend on a value, such as division by zero, an
  index outside a block, or a number where there should be a reference.
- `verified_same`: after any number of steps, the machine without the checks is in the same state as the
  one with them, and has printed the same.
- `verified_total`: without the checks there is always a next step until the machine stops.

`fits` says that every number stays within 32 bits, and that every reference is to a block that exists, for
any program. The verifier refuses every program that comes to a `CALLI`, as the one in the book does, since
the address is not known beforehand. Such a program runs with the checks.

The specification leaves the size of the heap to each machine. In the model, `room` answers whether there
is room for a block, from the state of the machine, and the theorems hold whatever it answers. Garbage
collection is not modelled: a block that cannot be reached stays where it is. `growcheck` uses the rule of
the copying collector in `vm.c`: a block fits if it does so together with those that can be reached. For the
collector that marks and sweeps, it also matters where the free places are, which the model does not say.

```bash
.lake/build/bin/growcheck program.vm
```

This verifies a program file and runs it, without the checks if it is accepted. `-C` always makes the
checks, `-V` refuses to run a program that is not accepted, and `-n` before many files only says what the
verifier answers.

The proof is about the model, not about `vm.c`. `grow-check/run.sh grow` compares them: both forms pass
the book's test suite, and on 2000 random programs the two verifiers give the same answer and the same
reason at the same address, and the machines the same output, except for the few programs that do not end
within a million steps, which are left out.

### Coroutines and threads

`Proof/GrowThreads.lean` puts instructions 32 to 37 of chapters 16 and 17 on top: `CORO`, `RESUME`, `YIELD`,
`COSTATE`, `SLICE` and `TAS`. A coroutine keeps its stack and frames in blocks on the heap, which the program can
change like any others. So the theorems have to hold for programs that do, and they hold for every program:

- `threads_total`: there is always a next step until the machine stops.
- `threads_fits`: every number stays within 32 bits, and every reference is to a block that exists.
- `resume_returns`: a coroutine does not touch the stack of its caller. When it comes back, that stack is as
  it was, with one value more, and the caller goes on after its `RESUME`.
- `stopped`: when a turn is over, what is saved is exactly what the coroutine had, so it can go on from there.
- `turn`: with a time slice of `n`, a coroutine is stopped after at most `n` instructions, even if it never yields,
  unless it resumes another or changes the slice, which begins a new turn.
- `verified_plain`: a program that the verifier accepts does the same as on the machine without coroutines.

That a set of threads together do what was meant, such as never being in the same critical section, is not
proved here; it depends on the program. The verifier refuses the new instructions, as the book's does.

A program can change the block that a coroutine is saved in. When it is resumed, the locals of each saved
call must begin no higher than those of the call it has made, or the model traps with *not a coroutine*, as
`vm.c` does. Without that check the stack could end below the locals after `RET`, and `DROP` go on past its end.
The printed book lacks it; see `ERRATA.md` in the book's repository.

```bash
.lake/build/bin/growcheck -T program.vm
```

This runs a program on the machine with threads. `grow-check/run.sh threads` passes the test suite of
chapter 17, and compares 2000 random programs with the C code.

## lcore

### The type theory is consistent

`Proof/TypeTheory.lean` states the rules with a single judgement, `Γ ⊢ a ≡ b ∶ A`, where `a ∶ A`
means `a ≡ a ∶ A`. They cover universes at all levels, `Level` with `lzero` and `lsuc`, Π, Σ, W, `Nat`,
`Bool`, `Unit`, `Empty`, `Sum`, `Id` with `J`, truncation and `funext`, with computation rules, and η
for Π, Σ, `Unit`, `Empty` and `Sum`. A level is a term, so a function can take one. A type that
quantifies over all levels, such as `Π(l : Level). Type_l`, is a type but is in no universe.

A type in the model is a relation that says which terms are equal elements of it, and `sound`
says that every rule holds there. It follows that:

- `consistent`: `Empty` has no closed proof.
- `nat_canonical`, `sum_canonical`: a closed term of type `Nat` computes to a number, and one of
  type `Sum A B` to `inl` or `inr`.
- `tt_ne_ff`: `true = false` cannot be proved.
- `no_type_in_type`: `Type_i` does not have type `Type_i`.
- `no_univalence`: `Nat = Sum Unit Nat` cannot be proved, although the types are equivalent. So
  univalence does not follow from the rules.

This is not a proof about the C code. The rules are written by hand after `check.c` and `eval.c`,
and it is not proved that the code accepts only what they allow. The next section describes a
checker for which that is proved, in the sense given there. `ua`, `S1`, holes and type
annotations are not included. Nor is `data`, but the checker translates a declared type into
types that are.

### The proved checker

`lcorecheck FILE` reads the language of lcore, with the same commands, and says of each term that it
is accepted, rejected or outside. After `lake build` the program is `.lake/build/bin/lcorecheck`.

```
$ .lake/build/bin/lcorecheck lcore-check/library.lcore
accepted  trans : (Π(x0 : Type). (Π(x1 : x0). …
```

**What is proved.** `infer` in `Proof/LcoreChecker.lean` returns a type together with a proof that
the term has it in the model. For an accepted term it follows that:

- `Accepts.consistent`: its type is not `Empty`. `Accepts.consistent'` says the same of a type that
  computes to `Empty`.
- `Accepts.nat`: if its type is `Nat`, it computes to a number.
- `Accepts.id`: if its type is `Id A a b`, then `a` and `b` are equal elements of `A` in the model.

The statements are about the model, not about the rules in `Proof/TypeTheory.lean`: it is not proved
that an accepted term has a derivation there. The model allows more than the rules, for instance
that all proofs of the same equality are equal. The checker does not use that as a rule.

**Declared types.** A `data` declaration is turned into ordinary definitions: the type becomes a
W-type, with a condition on the index if it has indices, and each constructor and the eliminator
becomes a term. `lcore-check/LcoreData.lean` does this. It is not proved, and need not be: each of the
definitions goes through the proved checker, and so does the computation rule of each constructor. A
mistake in the translation can make a declaration fail, but cannot give a proof of `Empty`. Two
declarations that look the same give different types, as in the C kernel. A parameter that no
constructor uses makes no difference to the type, unlike in the C kernel.

**Levels.** A definition can be made once for all levels, as
`Π(l : Level). Π(A : Type_l). A → A`. A type over all levels can be named and used, but it is in no
universe, and no definition can take it as an argument of type `Type_l`. `trunc A` and the other
constants accept `A` at any level when they have all their arguments. The eliminator of a declared
type takes its level from the motive.

**What is not proved.** That a true yes is always found: computation and comparison stop after a
fixed number of steps, and a no may be wrong. That the file is read correctly: compare the type that is
printed with the one you meant. And, as for every program written in Lean, that Lean's compiler is
correct.

**What is tested.** `library.lcore` has 95 definitions, among them that addition is commutative, that
`true = false` is absurd, and that equality is symmetric and transitive at every level. Eleven of them
are declared types. `false.lcore` has 86 false claims. The checker
and the C kernel agree on all of them. They also agree on all but 4 of the 3935 definitions, made by
changing one word at a time in the library, that lie within what the checker covers. The checker
accepts those 4 and the C kernel does not. Two truncate a type above `Type_0`. The other two hold
because `star` is the only element of `Unit`, and because `Empty` has no elements.

The theorems about Lark programs that `larkcheck --lcore` can write go the same way: the checker accepts
the 12 from `theorems.lark`, the 27 from `lcore.lark` and the 9 true ones from `text.lark`. It rejects the 4
false ones from `text.lark` that can be written, and of the 9 from `false.lark` all but the one about
`n / 0`.

**Outside the checker:** `ua`, `S1`, `weaken`, `fix` and holes. Whatever uses them is reported as outside.
So are universes above `Type_1000`, declared types above `Type_0`, those with a parameter that changes in an
argument or a result, and those that occur in a later argument's type or inside a Σ or W in an
argument. Of the 63 definitions in `hott.lcore`, 24 are accepted and 39 are outside, all of them
because of `ua` or `S1`.

### The proof language

`lcoreprove FILE` reads definitions and proofs that are written more briefly than in lcore, turns
each of them into a term, and lets the proved checker judge it. The language is described in
[LANGUAGE.md](lcore-prove/LANGUAGE.md).

```
import list

def total (xs : List Nat) : Nat :=
  match xs with | nil => 0 | cons x xs => x + total xs end

theorem total_append (xs ys : List Nat) : total (append xs ys) = total xs + total ys
  by induction xs with
  | nil => compute
  | cons x xs => rewrite total_append xs ys, arith
  end
```

An argument in braces is found from the others, and `_` stands for a term to be found. A function may
call itself on a direct part of a parameter, and a theorem may use itself in the same way, as the
induction hypothesis. The call becomes the eliminator of the type. A proof is a term, or `by` and
these steps, with commas between them:

| Step | What it does |
|---|---|
| `compute` | Both sides of the goal compute to the same |
| `rewrite p`, `rewrite <- p` | Uses an equality from left to right, or the other way. `at h` rewrites a hypothesis |
| `induction e with …`, `cases e with …` | One arm for each constructor. `cases p : e` keeps the equality |
| `arith` | Linear equations and comparisons of natural numbers and integers, from the facts at hand |
| `have x : A := t`, `intro x`, `exact t` | A fact on the way, a name for an argument, a proof as a term |
| `absurd p` | `p` says that two different constructors are equal, or proves `Empty` |

**What must be trusted.** Not the language. `arith`, for instance, looks for a combination of the
facts and writes a proof of it from the lemmas in `base.prove`. A mistake there gives a term that
the checker rejects. What must be read is the statement: it is printed as it was understood, and
`lcoreprove --lcore FILE` writes the terms, which `lcorecheck` and the C kernel can check.

**The library** has 167 definitions and theorems in seven files: `equality`, `logic`, `nat`, `order`,
`int`, `list` and `sort`. `import nat` finds them from anywhere, since they are a part of the program.
The last one proves that insertion sort gives a sorted list with the same elements.

**What is tested.** The proved checker and the C kernel accept the library, the 41 definitions in
`base.prove`, which is always loaded first, and the 43 in `theorems.prove`. `false.prove` has 30 false
claims, circular proofs and faulty definitions. All are rejected. The examples in `LANGUAGE.md` are
run too, and those that it says are rejected must be rejected for the reason it gives.

**What it cannot do.** There is no recursion on a deeper part, such as `n` in `succ (succ n)`, or
through an argument that is a function into the type, since lcore gives no induction hypothesis there.
For the first of these there is `size_induction` in the library, where a function may be used for
everything of a smaller size, and `strong_induction`, which is the same for numbers.
`match` takes one constructor at a time. `arith` treats a product of two unknowns as an unknown, and
does not use that the numbers are whole: `2 * a = 1` is not refuted. Declared types lie in `Type_0`, so
there are lists of numbers but no lists of types.

### Univalence and the circle as axioms

In `lcore-hott/`, `ua` works at every level, `uabeta` says that transport along `ua e` is the
function in `e`, and `S1ind` with `S1indloop` gives the circle a dependent eliminator.
`hott.lcore` proves:

- `typenotset`: `Type` is not a set.
- `loopsAreZ`: `Id S1 base base` is equal to the integers.
- `hom`: composing loops is adding integers.
- `loopne`: `loop` is not equal to `refl`.

The rules for `loop` and `ua` are axioms: equalities to transport along, not computation steps.
That they are not contradictory follows from known models of HoTT, not from any proof here.
`checks.txt` has 13 false theorems that the kernel must reject.

### The cubical kernel

In `lcore-cubical/`, an equality `Path A a b` is a function from an interval, written `<i> e`,
and `p @ r` reads the path at the point `r`. With `transp`, `hcomp` and `Glue`, what was an axiom
becomes a definition:

```
funext = \A B f g h. <i> \x. h x @ i
ua     = \A B e. <i> Glue B [~i → (A, e), i → (B, idEquiv B)]
```

The circle has the point `base` and the loop `loop i`. `Id A x y` is the equality of lcore, and
`J` on `refl` computes to its starting value.

| File | Contents |
|---|---|
| `equivalence.cub` | 11 definitions that the others build on, such as `isoToEquiv` |
| `demo.cub` | 73 definitions, among them `funext`, `ua`, `ua_beta`, `true_false`, `add_comm`, and `encode`, which counts the turns of a loop |
| `hott.cub` | 78 definitions: the theorems of `hott.lcore`, without axioms |
| `rules.cub` | The computation rules set against the formulas in the literature, at arbitrary types |
| `false.txt`, `hott-false.txt` | 195 and 13 false theorems, all of which must fail with a type error |

With `--sides`, the kernel also compares every result with its sides and checks its own normal
forms again. For `hott.cub` this takes too long: it has been done for the first 54 definitions,
which do not include the four theorems above.

**Limits:**

- Full univalence, that `ua` is itself an equivalence, is not proved.
- `glue` needs a known type: write `(glue … : T)` where it is not clear from the context.
- `unglue g` is not accepted on a side where the Glue type has already become `T`. Write
  `fst e g` there.
- It is proved that interval expressions (`IExp.eq_iff`) and sides (`Side.le_iff`) are compared
  correctly. The rest of the kernel is an ordinary program: that it accepts only valid proofs is
  tested, not proved. When its rules were changed one at a time, the tests noticed 190 of 205
  changes.

The rules follow Cohen, Coquand, Huber and Mörtberg, *Cubical Type Theory*, and Coquand, Huber
and Mörtberg, *On Higher Inductive Types in Cubical Type Theory*.
