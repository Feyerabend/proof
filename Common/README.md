# Common: what the languages share

| File | Contents |
|---|---|
| `Language.lean` | What a programming language is here, and what holds for all of them: unique answers, and when one language carries out another |
| `Predicate.lean` | Conditions on integers for any language, and whether one follows from another |
| `Linear.lean` | A decision procedure for linear inequalities (Fourier–Motzkin), with a soundness proof |
| `Reading.lean` | What it means that a reader gives only what a grammar allows, and all of it. Shared by the readers for Lark and While |

## What a language is

`Common/Language.lean` says what the languages have in common: states, a step from one state to
the next, and answers. A new language must prove that an answer takes no step and that a state has at
most one next step. It then gets, among others:

- `Ev.unique`: a program has at most one answer.
- `Simulation.sound`, `Simulation.complete`: if each step of one language is either bookkeeping
  or a step of another, the two give the same answers.

Lark, its CEK machine, While, enkel/0, basal/0, lambda/0 and two stack machines are such languages. So is the
machine of *Growing a Machine*, with threads too, since its time slices are counted in instructions. Languages where
threads run in any order, or with random choices, do not fit, since their steps are not unique.

`Common/Predicate.lean` is for the checkers. `entail p q` computes whether the condition `q` follows
from `p`, and `entail_sound` says that a yes is right. The variables may come from any type whose
elements can be compared, so each language decides what its conditions are about.

## Adding a language

1. Make a folder for it, with `Proof/` for the model and its theorems, and `Check/` for programs that
   read files. Give it a `lean_lib` in `lakefile.toml`, like the others. Write the states and the steps in
   `Proof/Language.lean`, with `Step` as an inductive relation.
   `While/Proof/Stack.lean` is the shortest example. A function `next` that computes the step is useful:
   `next_iff`, that it agrees with `Step`, gives that steps are unique, and programs can be run.
2. Give the `instance : Language`: `Step`, `Final`, and the proofs `final_stops` and `det`.
3. Prove what is special to the language, first of all when a program can get stuck.
4. For a checker, translate the conditions into `Predicate.P` and use `entail` and `entail_sound`, as
   `While/Proof/Checker.lean` does. What `entail` cannot show can be written for lcore with
   `Lcore/Prove/Write.lean`, as in `While/Check/Lcore.lean`.
5. To compare with a language that is already here, use `Simulation` if every step of one is a step of
   the other or bookkeeping (`Lark/Proof/CEK.lean`). If both skip steps of the other, compare whole runs as
   `follow` does in `While/Proof/Compile.lean`.
6. Add the main theorems to `Audit.lean`, the rules to `spec/languages.tex` and the list in
   `spec/run.sh`, and the tests to the `Makefile`.

`Common/Language.lean` and `Common/Predicate.lean` should not need to change.

`spec/languages.pdf` gives the rules in ordinary notation, with the same names as in Lean.
`spec/run.sh` checks that every name in it exists in Lean and that no rule is left out. It does not
check that a rule says the same thing in both places; Lean's version is what the proofs use.
