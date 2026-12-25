# The proof language

This is the language that `lcoreprove` reads. A file in it has definitions and theorems, and the
program turns each of them into a term of lcore. The proved checker then judges the term.

`run.sh` runs the examples here. Those that are said to be rejected must be rejected, for the reason
that is given.

```prove
import equality
import int
import list
import order

-- The sum of a list
def total (xs : List Nat) : Nat :=
  match xs with | nil => 0 | cons x xs => x + total xs end

theorem total_append (xs ys : List Nat) : total (append xs ys) = total xs + total ys
  by induction xs with
  | nil => compute
  | cons x xs => rewrite total_append xs ys, arith
  end
```

## Running it

| Command | What it does |
|---|---|
| `lcoreprove FILE` | Writes `accepted` or `rejected` for each command in the file, with its type or the reason |
| `lcoreprove --lcore FILE` | Writes the terms of lcore instead, with those of everything the file imports. Errors go to standard error |

The program ends with 0 if everything is accepted, with 1 if something is rejected or cannot be read,
and with 64 if it is called in the wrong way. After a rejected command it goes on with the next, but
what was rejected cannot be used. A fault in the grammar stops the whole file.

## Words and symbols

- A comment begins with `--` and goes on to the end of the line. Line breaks mean nothing else.
- A name has letters `a`–`z` and `A`–`Z`, digits, `_` and `'`, and does not begin with a digit or `'`.
- A number is written with digits and is at most 1000. It stands for `succ (… zero)`.
- Keywords: `import def theorem data where match with end if then else by at Π Σ`.
- Some symbols have two forms: `→` or `->`, `≤` or `<=`, `←` or `<-`, `λ` or `\`.

The words of a step, such as `rewrite`, are not keywords. What lcore already has a meaning for, such as
`Nat` or `W`, cannot be defined again, and neither can a name that begins with `Type_` or one that is
defined already. A parameter may hide a definition.

## Grammar

`[x]` means that `x` may be left out, and `x*` that there may be any number of `x`.

```
file      = import* command*
import    = "import" name
command   = ("def" | "theorem") name group* ":" term (":=" term | "by" steps)
          | "data" name group* [":" term] "where" ("|" name ":" term)*
group     = "(" name name* ":" term ")" | "{" name name* ":" term "}"

term      = group group* "→" term
          | relation ["→" term]
          | ("Π" | "Σ") group "." term
          | "\" parameter parameter* "." term
          | "match" [name ":"] term "with" ("|" pattern "=>" term)* "end"
          | "if" term "then" term "else" term
          | "by" steps
parameter = name | "{" name "}" | group
pattern   = name (name | "{" name "}")* | "(" name "," name ")"
relation  = compare ["=" compare]
compare   = sum ["<=" sum]
sum       = product ("+" product)*
product   = apply ("*" apply)*
apply     = atom (atom | "{" term "}")*
atom      = name | number | "_" | "Type" | "Type_" level
          | "(" term ")" | "(" term "," term ")" | "(" term ":" term ")"
level     = name | number | atom

steps     = step ("," step)*
step      = "compute" | "arith" | "exact" term | "absurd" term
          | "rewrite" ["<-"] term ["at" name]
          | "have" name [":" term] ":=" term
          | "intro" name name*
          | ("cases" | "induction") [name ":"] term "with" ("|" pattern "=>" steps)* "end"
```

So `→` binds loosest and goes to the right, `+` and `*` go to the left, and application binds
tightest. There is no space between `Type_` and a level that is a name or a number. A `by` inside a
term takes all steps that follow, so it is put in parentheses if a comma after it belongs to something
else.

## Terms

| Term | Meaning |
|---|---|
| `f a` | Application |
| `f {a}` | Application where an implicit argument is written out |
| `\x (y : A) {z}. t` | A function. The types may be left out where they are known |
| `A → B`, `(x : A) → B`, `Π(x : A). B` | Functions. In the last two, `B` may mention `x` |
| `{x : A} → B` | Functions whose argument is implicit |
| `Σ(x : A). B` | Pairs, where the type of the second part may mention the first |
| `(a, b)`, `fst p`, `snd p` | A pair and its parts |
| `a = b` | Equality: `Id A a b`, where `A` is found |
| `m + n`, `m * n`, `m <= n` | `add m n`, `mul m n`, `leq m n`. The last is a `Bool` |
| `Type`, `Type_1`, `Type_l`, `Type_(lsuc l)` | Universes. `Type` is `Type_0`, and `l` is a `Level` |
| `(t : A)` | `t`, which is to have the type `A` |
| `_` | A term to be found |
| `match e with … end` | One arm for each constructor, as below |
| `if c then a else b` | `match c with \| true => a \| false => b end` |
| `by steps` | A proof, or any term, as steps |

A claim about order is thus an equation in `Bool`, such as `(m <= n) = true`. That `m` is less than `n`
is written `(succ m <= n) = true`. A relation that is false is written `= false`, or as a function into
`Empty`.

**Two terms are the same** when they compute to the same. Definitions are unfolded, functions are
applied, and a `match` on a constructor picks its arm. `\x. f x` is the same as `f`, and
`(fst p, snd p)` the same as `p`. A theorem is never unfolded: only what it says is known.

**Implicit arguments** are found from the other arguments and from the type that is wanted, and so is
`_`. If nothing decides one of them, the command is rejected. A hole is never filled by searching for a
proof.

```prove
def twice {A : Type} (f : A → A) (x : A) : A := f (f x)

def four : Nat := twice (\x. x + 1) 2

theorem four_is_4 : four = 4 by compute

theorem hole (a b : Nat) (p : a = b) : b = a := sym {_} {Nat} p
```

```prove-rejected
-- some arguments could not be found
theorem unknown_hole : 0 = 1 := _
```

### match

The term after `match` has a declared type, a number, a `Bool`, a `Unit`, `Empty`, a `Sum`, or a pair.
There is exactly one arm for each constructor, in any order, and a pattern is one constructor with a
name for each argument. An implicit argument may be named in braces, and `_` is a name that is not
used. Deeper cases are written as a `match` in a `match`. A pair has the single pattern `(x, y)`, and
`Empty` has no arms.

If the term is a variable, the result type and the types of other variables may depend on it, and they
change in each arm. `match h : e with …` also gives each arm the proof `h` that `e` equals its pattern.

```prove
def minus_two (n : Nat) : Nat :=
  match n with
  | zero => 0
  | succ m => match m with | zero => 0 | succ k => k end
  end

def nonzero (n : Nat) : Bool := match n with | zero => false | succ _ => true end
```

```prove-rejected
-- there is no arm for zero
def only_succ (n : Nat) : Nat := match n with | succ n => n end
```

## Commands

**`def`** gives a name to a term, and **`theorem`** does so without letting anyone look inside. Both
may be written with `:=` or with `by`. What a proof is needed for is a theorem, and what is calculated
with is a definition.

**`data`** declares a type. The parameters stand before the colon and are implicit in the constructors.
The indices stand after it, and may differ between constructors. Without a colon there are no indices.
The type lies in `Type`, so its constructors may not contain a `Type`. It may stand in the arguments
of its own constructors, but not to the left of an arrow there.

```prove
data Tree (A : Type) where
  | leaf : Tree A
  | node : Tree A → A → Tree A → Tree A

data Vec (A : Type) : Nat → Type where
  | vnil : Vec A 0
  | vcons : {n : Nat} → A → Vec A n → Vec A (succ n)

def vmap {A B : Type} {n : Nat} (f : A → B) (v : Vec A n) : Vec B n :=
  match v with | vnil => vnil | vcons x v => vcons (f x) (vmap f v) end
```

A `match` on a type with indices needs a variable, and its indices must be different variables. A
`Vec A n` can be taken apart, but not a `Vec A 0`.

```prove-rejected
-- every index must be a variable of its own
data Vec (A : Type) : Nat → Type where
  | vnil : Vec A 0
  | vcons : {n : Nat} → A → Vec A n → Vec A (succ n)

theorem only_nil {A : Type} (v : Vec A 0) : v = vnil
  by cases v with | vnil => compute | vcons x v => compute end
```

A declared type lies in `Type`, and so do its parameters and what its constructors take. There are
lists of numbers, but no lists of types. That is a limit of lcore itself. A row of `n` types can be written as
a function from the numbers below `n`:

```prove
def Types (n : Nat) : Type_1 := (k : Nat) → (succ k <= n) = true → Type

def two_types : Types 2 := \k _. match k with | zero => Nat | succ _ => Bool end
```

```prove-rejected
-- Type_0
data TypeList where
  | none : TypeList
  | more : Type → TypeList → TypeList
```

### Recursion

A command may use itself, with all its arguments, if one of its parameters is taken apart with `match`,
`cases` or `induction` and the call has a direct part of it in its place. In a theorem this is the
induction hypothesis. The other arguments may be anything:

```prove
def add_onto (m n : Nat) : Nat := match m with | zero => n | succ m => add_onto m (succ n) end

theorem add_onto_add (m n : Nat) : add_onto m n = m + n
  by induction m with
  | zero => compute
  | succ m => rewrite add_onto_add m (succ n), rewrite add_succ
  end
```

A direct part is an argument of the constructor. This does not cover

- a part of a part, such as `k` in `succ (succ k)`
- the values of a function that a constructor takes, as in `limit : (Nat → Ord) → Ord`
- a call where now one parameter is smaller, now another
- a call inside `match h : e` for the variable `e`, since the equation is in the way
- two commands that use each other.

```prove-rejected
-- calls itself, but not on a direct part of a parameter
def half (n : Nat) : Nat :=
  match n with
  | zero => 0
  | succ m => match m with | zero => 0 | succ k => succ (half k) end
  end
```

For numbers, `strong_induction` in the library makes up for the first and the third of these. The step gets a
function for all smaller numbers, and a proof that the number is smaller. `strong_step` says that the
definition does what its step says:

```prove
def half_step (n : Nat) (half : (m : Nat) → (succ m <= n) = true → Nat) : Nat :=
  match n with
  | zero => 0
  | succ m => match m with | zero => 0 | succ k => succ (half k (by arith)) end
  end

def half (n : Nat) : Nat := strong_induction (\_. Nat) half_step n

theorem half_ten : half 10 = 5 by compute

theorem half_two_more (k : Nat) : half (succ (succ k)) = succ (half k)
  := strong_step (\_. Nat) half_step (succ (succ k))
```

`size_induction` and `size_step` are the same for any type in `Type`, with a function `size` into the
numbers. The step gets what it may use for everything of a smaller size. The size of a pair can be
that of its two parts together, so that now one and now the other gets smaller. `in_turn` in
`theorems.prove`, which takes from two lists in turn, is written in this way.

## Steps

The goal is the type that remains to be proved. A list of steps changes it from left to right. If the
last step does not end the proof, `compute` is added.

| Step | What it does |
|---|---|
| `compute` | Ends the proof if the goal is `a = b` and the two compute to the same, or if it is `Unit`. Before other steps it does nothing |
| `exact t` | Ends the proof with the term `t` |
| `arith` | Ends the proof by linear arithmetic, as below |
| `absurd t` | Ends any proof. `t` proves `Empty`, or an equation between two different constructors |
| `rewrite t` | `t` proves `a = b`. Every `a` in the goal becomes `b` |
| `rewrite <- t` | The same from right to left |
| `rewrite t at h` | Rewrites the type of `h`. The goal is as before |
| `have x : A := t` | Adds `x`, whose type is `A`. Only the type is known, not that `x` is `t`. `: A` may be left out if it is known |
| `intro x y` | Names the arguments, if the goal is a function |
| `cases e with …` | As `match`, with steps in the arms. Ends the list |
| `induction e with …` | Another word for `cases`. It is the use of the theorem itself that makes an induction |

**rewrite** finds the arguments that are left out of `t`: `rewrite add_comm` takes the first sum that it
finds, and all others that are the same. It looks at the goal as it is written, and where that is not
enough it unfolds definitions a little. If it says that there is no such term, `have` can state the goal in the
right form first. It cannot rewrite under a `\` where the term mentions the variable that is bound
there; `funext` can.

```prove
theorem rewrite_both (a b c : Nat) (p : a = b) (q : a = c) : b = c
  by rewrite p at q, exact q

theorem split_goal (b : Bool) (n : Nat) : (if b then n + 0 else 0 + n) = n
  by cases b with | true => rewrite add_zero | false => compute end
```

**arith** proves `a = b`, `(a <= b) = true` and `(a <= b) = false` for natural numbers, also with the
sides changed, or finds that the facts contradict each other and proves anything. The facts are all
variables whose types have one of these forms, so what a theorem says must be brought in with `have`.
It knows `succ`, `+`, numbers, and `*` with a number to the right. With `import nat` it also takes
`same a b = true` and `same a b = false`. Every other term, such as `m * n`,
is an unknown that is at least 0. It uses that `a < b` means `a + 1 <= b`, but not that a half is not a
number: from `2 * a = 1` it finds nothing.

```prove
theorem between (a b c : Nat) (p : (a + 2 <= b) = true) (q : b + b = c) : (a * 2 + 4 <= c) = true
  by arith

theorem with_product (m n : Nat) : m * n + n * m = m * n * 2
  by have h := mul_comm n m, arith
```

With `import int` it does the same for `a = b` in `Int`, and for `int_leq a b` and `int_same a b`. There it
knows `int_add`, `int_sub`, `int_minus`, and `int_mul` with a number on either side. The integer `n` is
written `inl n`, and `-(n + 1)` is written `inr n`, so `inr 0` is -1.

```prove
theorem back_again (x y : Int) : int_sub (int_add x y) y = x by arith

theorem below_zero (x y : Int) (p : int_leq x y = true) (q : int_leq y (inr 0) = true) :
  int_same x (inl 0) = false := by arith
```

```prove-rejected
-- arith cannot show
theorem no_half (a : Nat) (p : a * 2 = 1) : Empty by arith
```

## Files

`import x` reads `x.prove`, first beside the file that imports it and then in the library, which is a
part of the program. A file is read once, even if several others import it. All names end up in the same
place, so two files cannot define the same name. If anything in an imported file is rejected, the
program stops. So it does if a file is missing or imports itself in a circle.

A file of one's own hides a file of the library with the same name, but not for the library itself.

## What is always known

These come from lcore. `l` and `m` are levels, and are always found.

| Name | Type |
|---|---|
| `Nat`, `zero`, `succ` | `Type`, `Nat`, `Nat → Nat` |
| `Bool`, `true`, `false` | `Type`, `Bool`, `Bool` |
| `Unit`, `star` | `Type`, `Unit` |
| `Empty` | `Type` |
| `Sum`, `inl`, `inr` | `Type → Type → Type`, `A → Sum A B`, `B → Sum A B` |
| `Level`, `lzero`, `lsuc` | `Type`, `Level`, `Level → Level` |
| `Id` | `(A : Type_l) → A → A → Type_l` |
| `refl` | `(a : A) → a = a` |
| `J` | `(P : (y : A) → x = y → Type_m) → P x (refl x) → (p : x = y) → P y p` |
| `fst`, `snd` | `(Σ(x : A). B x) → A`, `(p : Σ(x : A). B x) → B (fst p)`, both for `A` and `B x` in `Type` |
| `funext` | `((x : A) → f x = g x) → f = g` |
| `trunc`, `trint`, `squash` | `Type_l → Type_l`, `A → trunc A`, `(x y : trunc A) → x = y` |
| `truncrec` | `((x y : B) → x = y) → (A → B) → trunc A → B` |

`funext` and `squash` are axioms of lcore: they have a type but do not compute. The model in
`Lcore/Proof/Model.lean` covers them.

`base.prove` is read before every file. It defines `add`, `mul` and `leq`, and proves what `rewrite` and
`arith` need. Of use to others are `sym`, `trans`, `cong`, `add_zero`, `add_succ`, `add_comm`,
`add_assoc`, `mul_zero`, `mul_succ`, `add_mul`, `mul_assoc`, `leq_refl`, `leq_of_eq`, `leq_succ`,
`leq_add` and `leq_antisym`.

## The library

| File | Contents | Imports |
|---|---|---|
| `equality` | Transport along an equality, the laws of `trans` and `sym`, functions put together | |
| `logic` | `Not`, `Both`, choices with `Sum`, and `not`, `and`, `or` with their laws | |
| `nat` | Multiplication, powers, subtraction, `same`, and division with a remainder | `logic` |
| `order` | The order of numbers, `min` and `max`, `strong_induction` and `size_induction` | `nat` |
| `int` | Integers: `int_add`, `int_sub`, `int_mul`, `int_leq` and `int_same`, with their laws, and `int_div` | `nat` |
| `list` | `List` with `append`, `length`, `reverse`, `map`, `fold`, `filter` and `all` | `nat` |
| `sort` | Insertion sort: the answer is sorted, and each number occurs as often as before | `list`, `order` |

## How it becomes lcore

`def` and `theorem` become `:let name = (term : type)`, and `data` becomes the declaration `data` of
lcore. In the term

- implicit arguments and the types of functions are written out
- `match`, `cases` and `induction` become the eliminator of the type, such as `natrec`, and a call of
  the command itself becomes the answer that the eliminator gives for that part. The parameters that
  change in the call are bound again in the arms
- `rewrite` and `absurd` become `J`
- `arith` looks for a combination of the facts that gives a contradiction, and becomes a use of
  `arith_contradiction` with that combination.

There is no recursion left, and no steps.

## What must be trusted

Not `lcoreprove`, and not the library. A fault in them gives a term that the checker rejects, or a
theorem that is true but says something else. What must be read is therefore the statement, with the
definitions that it uses. It is printed as it was understood.

What must be trusted is the checker, which is proved in Lean to accept only what holds in a model where
`Empty` has no proof, and the program that reads its input. `lcoreprove` hands the terms over as text,
so that `lcorecheck` and the C kernel can judge the same terms.

```
lcoreprove --lcore FILE > terms.lcore
lcorecheck terms.lcore
```
