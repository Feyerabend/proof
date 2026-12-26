# Lark

A functional language with refinement types, from the repository [`stack`](https://github.com/Feyerabend/stack). Here are a model of it, a type
checker that is proved right, and a small kernel for theorems about Lark programs.

## The files

| File | Contents |
|---|---|
| `Proof/Language.lean` | The core of Lark with recursion, datatypes and arithmetic: substitution lemmas, progress, determinism |
| `Proof/Descend.lean` | The refinement relation in its ∀ form, and the safety theorems |
| `Proof/CEK.lean` | The CEK machine, with a proof that it follows the reduction relation `Step` |
| `Proof/Lists.lean` | Lists with refined fields; insertion sort is proved correct |
| `Proof/Quicksort.lean` | Quicksort: it always halts, and the answer is right |
| `Proof/Checker.lean` | The type checker for the Lark model. Whatever it accepts has a derivation |
| `Proof/CheckerTests.lean` | Programs that the checker accepts, and faulty ones that it rejects |
| `Proof/Measure.lean` | Measures on datatypes, such as the length of a list, and proofs of what is promised about them |
| `Proof/Total.lean` | Functions that recurse on a part of their argument always give an answer |
| `Proof/Equations.lean` | Expressions whose value is certain to exist, and calculation with them |
| `Proof/Simplify.lean` | Simplification by unfolding definitions, choosing cases and using known equations |
| `Proof/Theorems.lean` | A small kernel for theorems about Lark programs. What it accepts is true when the program runs |
| `Proof/Calls.lean` | The calls that a computation in Lark makes. Values that those calls cannot tell apart give results that cannot be told apart |
| `Proof/Question.lean` | What a theorem about a Lark program says, as types in lcore. If lcore accepts a proof of each, the theorem is true |
| `Check/Grammar.lean` | The grammar of Lark as rules, from characters to programs |
| `Check/Reader.lean` | The reader |
| `Check/GrammarProof.lean` | What the reader for Lark files gives is what the grammar allows |
| `Check/Base.lean` | What the next two share: errors, the names in scope, and expressions with their type |
| `Check/Patterns.lean` | Splits up the patterns of a `match`, with a proof that the right branch is chosen |
| `Check/Translate.lean` | From the tree that was read to a program for the checker |
| `Check/Program.lean` | Whole programs: one function at a time, and at last all of it once more |
| `Check/Run.lean` | Runs the program in the model |
| `Check/Theorems.lean` | The theorems in a file, for the small kernel |
| `Check/Lcore.lean` | Writes the theorems for lcore |
| `Check/Kernel.lean` | Lets lcore judge them, and brings its answer back |
| `Check/Cli.lean` | The program `larkcheck` |
| `tests/` | Lark files with known verdicts, and `compare.py`, which compares with Lark's own checker |
| `probes/` | A program where a parameter shadows its function, run in every copy of the CEK and TAC machines |
| `run.sh` | Runs `larkcheck` on them |

## The language and its machine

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

## Sorting

The fields of a datatype may have refinements with integer parameters, so `sorted n` can be the
type of a sorted list whose elements are at least `n`.

- `sort_correct`: insertion sort always gives an answer, and it is the input in ascending order.
- `join_sound`: joining two sorted lists on either side of a pivot gives a sorted list.
- `quick_correct`: the same as `sort_correct`, for quicksort.
- `quick_eq_sort`: the two give the same answers.
- `type_not_enough`: the type alone does not say that a sort is right. A program that always
  answers `Nil` has the same type. The rest is proved by following the evaluation.

## The type checker

`check e r` in `Lark/Proof/Checker.lean` is an ordinary program that answers yes or no.
`check_sound` says that every yes has a derivation, so `safety` applies. `check_int` states the
consequence for integers directly.

- A no means "no derivation found", not that the program is wrong. Nothing is proved about which
  programs are accepted.
- Only linear arithmetic is handled, and as if the numbers were fractions. Products of two
  variables, and conclusions that need the numbers to be whole, may be missed.

## Checking Lark files

`larkcheck FILE` reads an ordinary Lark file, translates it into a program for the checker, and
gives a verdict for each function and for the file as a whole: accepted, rejected or outside.
`larkcheck --run FILE` runs the program in the model. After `lake build` the program is
`.lake/build/bin/larkcheck`.

**What is proved.** `program_safe` says that an accepted program, once translated, never gets
stuck and that its answer satisfies its type. `matrix_correct` in `Lark/Check/Patterns.lean`
says that splitting up the patterns of a `match` always leads to the branch of the first row
that fits, with the right value for each name.

The reader is proved to follow the grammar, which is written as rules in `Lark/Check/Grammar.lean`:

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

The 11 and the 16 are listed with reasons in `Lark/tests/compare.py`. The 11 break rules that are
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

## Theorems in Lark files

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

`Lark/tests/theorems.lark` has 12 theorems, among them that `append` is associative, that
`reverse(reverse(xs)) = xs`, and that insertion sort gives a sorted list with the same elements.
`Lark/tests/false.lark` has 23 theorems that must be turned down: false ones, circular proofs,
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

lcore accepts all 12 theorems in `Lark/tests/theorems.lark`, among them that
`reverse(reverse(xs)) = xs` and that insertion sort gives a sorted list with the same elements, and all
27 in `Lark/tests/lcore.lark`. Of the 23 in `false.lark` nine can be written, and lcore turns eight of
them down. The ninth says that `n / 0 - n / 0 = 0`, which holds in lcore, where `x / 0 = 0`. That a
divisor is not 0 is checked by `larkcheck`, and there the theorem is turned down. The others are left
out, with a comment that says why: a step does not go through, or something in them has no counterpart,
such as a function that calls itself on something other than a part of its argument.

Text is written as a list of bytes. `Lark/tests/text.lark` has 14 theorems about text and decimal numbers,
nine true and five false. The kernel in C takes about 2^n steps to compare two numbers of size n, which is
too much for letters, so the test does not give it the three theorems where a `match` compares text. Of the
others it accepts seven and turns down three, and one is left out. To check a file by hand:

```bash
cc -std=c11 -O2 -o /tmp/lcore Lcore/hott/core/*.c
.lake/build/bin/larkcheck --lcore Lark/tests/theorems.lark | grep '^:let\|^data' | /tmp/lcore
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
decimal number, so it can only be passed on. Division is covered: `Lcore/Proof/Int.lean` proves
that the division in lcore's library rounds towards zero, as in Lark. The
translation to the model is only tested, here too.
