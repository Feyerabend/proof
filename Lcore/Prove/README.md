# The proof language

`lcoreprove FILE` reads definitions and proofs that are written more briefly than in lcore, turns
each of them into a term, and lets the proved checker judge it. The language is described in
[LANGUAGE.md](LANGUAGE.md).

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
`base.prove`, which is always loaded first, and the 43 in `tests/theorems.prove`. `tests/false.prove` has 30 false
claims, circular proofs and faulty definitions. All are rejected. The examples in `LANGUAGE.md` are
run too, and those that it says are rejected must be rejected for the reason it gives.

**What it cannot do.** There is no recursion on a deeper part, such as `n` in `succ (succ n)`, or
through an argument that is a function into the type, since lcore gives no induction hypothesis there.
For the first of these there is `size_induction` in the library, where a function may be used for
everything of a smaller size, and `strong_induction`, which is the same for numbers.
`match` takes one constructor at a time. `arith` treats a product of two unknowns as an unknown, and
does not use that the numbers are whole: `2 * a = 1` is not refuted. Declared types lie in `Type_0`, so
there are lists of numbers but no lists of types.

## The files

| File | Contents |
|---|---|
| `LANGUAGE.md` | What the proof language is: grammar, terms, steps, files and limits |
| `Syntax.lean`, `Text.lean` | The language as it is written, and terms as text |
| `Elab.lean`, `Core.lean` | From a definition or a proof to a term with everything written out |
| `Arith.lean` | The step `arith` |
| `File.lean`, `Library.lean`, `Run.lean` | Files, what they import, and the judgement of each term |
| `Write.lean` | What the programs for Lark and While use to write definitions for lcore |
| `Cli.lean` | The program `lcoreprove` |
| `base.prove` | Definitions that are always loaded first |
| `library/` | A small library in the proof language: equality, numbers, integers, order, lists and sorting |
| `tests/` | True and false theorems |
| `run.sh` | Checks all of it with the proved checker and the C kernel |
