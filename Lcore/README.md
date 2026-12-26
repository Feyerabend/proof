# lcore

A proof kernel for type theory, from the repository [`stack`](https://github.com/Feyerabend/stack). Here its rules are proved consistent, and there
is a checker for it where every yes has a proof. Three folders have a README of their own:
[the proof language](Prove/README.md), [univalence and the circle as axioms](hott/README.md) and
[the cubical kernel](Cubical/README.md).

## The files

| File | Contents |
|---|---|
| `Proof/Kernel.lean` | Three rules that would each make a kernel like lcore contradictory |
| `Proof/Identity.lean` | Identity proofs are unique in Lean; univalence with β gives `False` |
| `Proof/Substitution.lean` | The terms of lcore, and substitution in them |
| `Proof/TypeTheory.lean` | The type theory of lcore as an object: computation steps and rules |
| `Proof/Model.lean` | A model in which types are relations between terms |
| `Proof/Consistency.lean` | Every rule holds in the model, so `Empty` has no closed proof |
| `Proof/Conversion.lean` | Comparison of types and terms. A yes carries a proof that the two are equal in the model |
| `Proof/Checker.lean` | A type checker for lcore. A yes carries a proof that the term has its type in the model |
| `Proof/Int.lean` | The functions on integers in lcore's library compute what they should |
| `Check/` | The program `lcorecheck`: reads files in the language of lcore and checks them with the proved checker; its tests |
| `Prove/` | The program `lcoreprove`: a language for definitions and proofs, which writes terms for the proved checker; its tests |
| `hott/` | A copy of lcore where `ua` and `S1` can be used, with a proof that the loops on the circle are the integers |
| `Cubical/` | A cubical kernel written in Lean, where the same theorems are proved without axioms |
| `probes/` | Three closed terms that would prove `Empty` if a rule were too generous |

## The type theory is consistent

`Lcore/Proof/TypeTheory.lean` states the rules with a single judgement, `Γ ⊢ a ≡ b ∶ A`, where `a ∶ A`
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

## The proved checker

`lcorecheck FILE` reads the language of lcore, with the same commands, and says of each term that it
is accepted, rejected or outside. After `lake build` the program is `.lake/build/bin/lcorecheck`.

```
$ .lake/build/bin/lcorecheck Lcore/Check/tests/library.lcore
accepted  trans : (Π(x0 : Type). (Π(x1 : x0). …
```

**What is proved.** `infer` in `Lcore/Proof/Checker.lean` returns a type together with a proof that
the term has it in the model. For an accepted term it follows that:

- `Accepts.consistent`: its type is not `Empty`. `Accepts.consistent'` says the same of a type that
  computes to `Empty`.
- `Accepts.nat`: if its type is `Nat`, it computes to a number.
- `Accepts.id`: if its type is `Id A a b`, then `a` and `b` are equal elements of `A` in the model.

The statements are about the model, not about the rules in `Lcore/Proof/TypeTheory.lean`: it is not proved
that an accepted term has a derivation there. The model allows more than the rules, for instance
that all proofs of the same equality are equal. The checker does not use that as a rule.

**Declared types.** A `data` declaration is turned into ordinary definitions: the type becomes a
W-type, with a condition on the index if it has indices, and each constructor and the eliminator
becomes a term. `Lcore/Check/Data.lean` does this. It is not proved, and need not be: each of the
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
argument. Of the 63 definitions in `hott/hott.lcore`, 24 are accepted and 39 are outside, all of them
because of `ua` or `S1`.
