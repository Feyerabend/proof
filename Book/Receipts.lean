import Book.Proofs
import Lark.Check.Kernel
import Lcore.Prove.Run

/-!
# A checker with a proof

The code of chapter 20 of the book: a checker that gives a proof with every
yes, a comparison that does the same, a program that searches for proofs and
need not be trusted, and what lcore says about the theorems of chapter 18.
The checker for lcore is in `Lcore/Proof/Checker.lean`, its comparison in
`Lcore/Proof/Conversion.lean`, and the way back to Lark in
`Lark/Check/Kernel.lean`.
-/

namespace Book.Receipts
open Book.Proofs Claim

/-! ## A slip -/

/-- Print the claim, if there is one. -/
def tell : Option Claim → IO Unit
  | some a => IO.println a.text
  | none => IO.println "not a proof"

/-- `Term.proves` for three kinds of terms, with a mistake in the last. -/
def careless (known : List Claim) : Term → Option Claim
  | .var n => known[n]?
  | .fn a body => (careless (a :: known) body).map (implies a)
  | .call f x =>
    match careless known f, careless known x with
    | some (implies _ b), some _ => some b
    | _, _ => none
  | _ => none

/-- The function wants a proof of `never`, and gets something else. -/
def bluff : Term :=
  .call (.fn never (.var 0)) (.fn a (.var 0))

/-- info: never -/
#guard_msgs in
#eval tell (careless [] bluff)

/-- info: not a proof -/
#guard_msgs in
#eval tell (bluff.proves [])

/-! ## A yes with its proof -/

/-- In every row where all that is known is true, the claim is true. -/
def Follows (known : List Claim) (a : Claim) : Prop :=
  ∀ row, (∀ k ∈ known, k.holds row) → a.holds row

section
variable {known : List Claim} {a b c : Claim}

theorem Follows.var {n : Nat} (h : known[n]? = some a) : Follows known a :=
  fun _ all => all a (List.mem_of_getElem? h)

theorem Follows.fn (h : Follows (a :: known) b) :
    Follows known (implies a b) := by
  intro row all
  have := h row
  cases e : a.holds row <;> simp_all [holds]

theorem Follows.call (hf : Follows known (implies a b))
    (hx : Follows known a) : Follows known b := by
  intro row all
  have := hf row all
  have := hx row all
  simp_all [holds]

theorem Follows.pair (hs : Follows known a) (ht : Follows known b) :
    Follows known (both a b) := by
  intro row all
  simp [holds, hs row all, ht row all]

theorem Follows.first (h : Follows known (both a b)) :
    Follows known a := by
  intro row all
  have := h row all
  simp_all [holds]

theorem Follows.second (h : Follows known (both a b)) :
    Follows known b := by
  intro row all
  have := h row all
  simp_all [holds]

theorem Follows.left (b : Claim) (h : Follows known a) :
    Follows known (either a b) := by
  intro row all
  simp [holds, h row all]

theorem Follows.right (a : Claim) (h : Follows known b) :
    Follows known (either a b) := by
  intro row all
  simp [holds, h row all]

theorem Follows.cases (h : Follows known (either a b))
    (hl : Follows (a :: known) c) (hr : Follows (b :: known) c) :
    Follows known c := by
  intro row all
  have := h row all
  have := hl row
  have := hr row
  simp only [holds, Bool.or_eq_true] at *
  rcases ‹_ ∨ _› with h | h <;> simp_all

theorem Follows.absurd (a : Claim) (h : Follows known never) :
    Follows known a := by
  intro row all
  simpa [holds] using h row all

end

/-- A claim, with a proof that it follows from what is known. -/
abbrev Shown (known : List Claim) :=
  {a : Claim // Follows known a}

def infer (known : List Claim) : Term → Option (Shown known)
  | .var n =>
    match h : known[n]? with
    | some a => some ⟨a, .var h⟩
    | none => none
  | .fn a body => do
    let ⟨b, h⟩ ← infer (a :: known) body
    return ⟨implies a b, .fn h⟩
  | .call f x => do
    let ⟨implies a b, hf⟩ ← infer known f | none
    let ⟨c, hx⟩ ← infer known x
    if same : c = a then return ⟨b, .call hf (same ▸ hx)⟩ else none
  | .pair s t => do
    let ⟨a, hs⟩ ← infer known s
    let ⟨b, ht⟩ ← infer known t
    return ⟨both a b, .pair hs ht⟩
  | .first t => do
    let ⟨both a _, h⟩ ← infer known t | none
    return ⟨a, .first h⟩
  | .second t => do
    let ⟨both _ b, h⟩ ← infer known t | none
    return ⟨b, .second h⟩
  | .left t b => do
    let ⟨a, h⟩ ← infer known t
    return ⟨either a b, .left b h⟩
  | .right a t => do
    let ⟨b, h⟩ ← infer known t
    return ⟨either a b, .right a h⟩
  | .cases t l r => do
    let ⟨either a b, h⟩ ← infer known t | none
    let ⟨c, hl⟩ ← infer (a :: known) l
    let ⟨d, hr⟩ ← infer (b :: known) r
    if same : d = c then return ⟨c, .cases h hl (same ▸ hr)⟩ else none
  | .absurd t a => do
    let ⟨never, h⟩ ← infer known t | none
    return ⟨a, .absurd a h⟩

/-- info: ((a and b) → (b and a)) -/
#guard_msgs in
#eval tell ((infer [] both_turn).map (·.val))

/-- info: not a proof -/
#guard_msgs in
#eval tell ((infer [] bluff).map (·.val))

theorem never_shown (x : Shown []) : x.val ≠ never := by
  intro e
  have := x.property (fun _ => true) (by simp)
  simp [e, holds] at this

/--
error: Application type mismatch: The argument
  hx
has type
  Follows known c
but is expected to have type
  Follows known a
in the application
  Follows.call hf hx
-/
#guard_msgs in
def slip (known : List Claim) (f x : Term) : Option (Shown known) := do
  let ⟨implies a b, hf⟩ ← infer known f | none
  let ⟨c, hx⟩ ← infer known x
  return ⟨b, .call hf hx⟩

/-! ## Are they the same? -/

inductive Sum
  | var (n : Nat)
  | zero
  | succ (t : Sum)
  | add (s t : Sum)
  deriving DecidableEq

namespace Sum

def value (row : Nat → Nat) : Sum → Nat
  | var n => row n
  | zero => 0
  | succ t => t.value row + 1
  | add s t => s.value row + t.value row

/-- Always the same number, whatever the variables are. -/
def Same (s t : Sum) : Prop := ∀ row, s.value row = t.value row

/-- `add`, as far as it can be run. -/
def plus : (s t : Sum) → {u // Same (add s t) u}
  | zero, t => ⟨t, fun row => by simp [value]⟩
  | succ s, t =>
    let ⟨u, h⟩ := plus s t
    ⟨succ u, fun row => by have := h row; simp only [value] at *; omega⟩
  | s, t => ⟨add s t, fun _ => rfl⟩

def compute : (t : Sum) → {u // Same t u}
  | var n => ⟨var n, fun _ => rfl⟩
  | zero => ⟨zero, fun _ => rfl⟩
  | succ t =>
    let ⟨u, h⟩ := compute t
    ⟨succ u, fun row => by simp [value, h row]⟩
  | add s t =>
    let ⟨s', hs⟩ := compute s
    let ⟨t', ht⟩ := compute t
    let ⟨u, h⟩ := plus s' t'
    ⟨u, fun row => by simp [← h row, value, hs row, ht row]⟩

/-- `some` comes with a proof, and `none` says nothing. -/
def same (s t : Sum) : Option (PLift (Same s t)) :=
  let ⟨u, hu⟩ := s.compute
  let ⟨v, hv⟩ := t.compute
  if e : u = v
  then some ⟨fun row => by rw [hu row, hv row, e]⟩
  else none

abbrev x := var 0
abbrev two := succ (succ zero)

/-- info: true -/
#guard_msgs in
#eval (same (add two x) (succ (succ x))).isSome

/-- info: false -/
#guard_msgs in
#eval (same (add x zero) x).isSome

theorem but_same : Same (add x zero) x := fun _ => rfl

end Sum

/-! ## Who wrote it? -/

mutual

/-- Look for a proof of `goal`, at most `n` steps deep. -/
def search : (n : Nat) → List Claim → (goal : Claim) → Option Term
  | 0, _, _ => none
  | n + 1, known, implies a b =>
    (search n (a :: known) b).map (.fn a)
  | n + 1, known, both a b => do
    return .pair (← search n known a) (← search n known b)
  | n + 1, known, goal =>
    known.zipIdx.findSome? fun (k, i) => reach n known goal (.var i) k

/-- `t` is a proof of `k`. Does it lead to the goal? -/
def reach : (n : Nat) → List Claim → (goal : Claim) → Term → Claim →
    Option Term
  | 0, _, _, _, _ => none
  | n + 1, known, goal, t, k =>
    if k = goal then some t else
    match k with
    | implies a b => do
      let x ← search n known a
      reach n known goal (.call t x) b
    | both a b =>
      reach n known goal (.first t) a <|>
      reach n known goal (.second t) b
    | _ => none

end

/-- Ask `writer` for a proof, and look at it before it is believed. -/
def checked (writer : Claim → Option Term) (goal : Claim) :
    Option (PLift (Follows [] goal)) := do
  let t ← writer goal
  let ⟨a, h⟩ ← infer [] t
  if e : a = goal then return ⟨e ▸ h⟩ else none

/-- The term as a program, where `n` variables are in use. -/
def _root_.Book.Proofs.Term.text (n : Nat) : Term → String
  | .var i => s!"x{n - 1 - i}"
  | .fn _ t => s!"fn x{n} => {t.text (n + 1)}"
  | .call f x => s!"{f.text n}({x.text n})"
  | .pair s t => s!"({s.text n}, {t.text n})"
  | .first t => s!"first({t.text n})"
  | .second t => s!"second({t.text n})"
  | .left t _ => s!"left({t.text n})"
  | .right _ t => s!"right({t.text n})"
  | .cases t l r =>
    s!"cases {t.text n} of x{n} => {l.text (n + 1)} | {r.text (n + 1)}"
  | .absurd t _ => s!"absurd({t.text n})"

/-- Print what the writer finds, if the checker says yes. -/
def ask (writer : Claim → Option Term) (goal : Claim) : IO Unit :=
  match writer goal, checked writer goal with
  | some t, some _ => IO.println (t.text 0)
  | some _, none => IO.println "found, but not a proof"
  | none, _ => IO.println "nothing found"

abbrev c := letter 2

abbrev chain :=
  implies (implies a b) (implies (implies b c) (implies a c))
abbrev apart :=
  implies (implies (both a b) c) (implies a (implies b c))

/-- info: fn x0 => fn x1 => fn x2 => x1(x0(x2)) -/
#guard_msgs in
#eval ask (search 12 []) chain

/-- info: fn x0 => fn x1 => fn x2 => x0((x1, x2)) -/
#guard_msgs in
#eval ask (search 12 []) apart

/-- info: nothing found -/
#guard_msgs in
#eval ask (search 12 []) (implies (either a b) (either b a))

/-- info: found, but not a proof -/
#guard_msgs in
#eval ask (fun _ => some bluff) never

/-- What `lcoreprove` says about the definitions and theorems in the text. -/
def written (text : String) : IO Unit := do
  let base ← Prove.Run.load (fun _ _ => pure ()) ["base.prove", ""] (.library "base")
    Prove.baseText { st := ← IO.ofExcept Prove.start }
  let mut s ← Prove.Run.load (fun _ _ => pure ()) ["the text"] (.library "the text") text base
  for (l, c) in (← IO.ofExcept (Prove.Parse.file text)).commands do
    match Prove.Run.step s l c with
    | .ok (_, s') => s := s'; IO.println s!"{c.name}: accepted"
    | .error e => IO.println s!"{c.name}: rejected\n  {e.replace "\n" "\n  "}"

/-- The theorems in the file as terms for lcore. -/
def translated (file : String) : Except String String := do
  let (ds, ts) ← LarkCheck.parseThms file
  let lines ← LarkCheck.Lcore.file (← LarkCheck.judge ds).env ds ts
  return "\n".intercalate lines

def again (file : String) : IO Unit := do
  judged (← IO.ofExcept (translated file))

/-- What Lean knows about the running program, thanks to lcore. -/
def vouched (file : String) : IO Unit := do
  let all ← IO.ofExcept do
    let (ds, ts) ← LarkCheck.parseThms file
    LarkKernel.answers ds ts (← LarkCheck.judge ds)
  for x in all do
    IO.println s!"{x.name}: {x.why.elim "true, by lcore" ("no answer, " ++ ·)}"

/-- The line of lcore that `lcoreprove` writes for a definition. -/
def term (name text : String) : IO Unit := do
  let base ← Prove.Run.load (fun _ _ => pure ()) ["base.prove", ""] (.library "base")
    Prove.baseText { st := ← IO.ofExcept Prove.start }
  for (l, c) in (← IO.ofExcept (Prove.Parse.file text)).commands do
    if c.name = name then
      let (r, _) ← IO.ofExcept (Prove.Run.step base l c)
      for part in Rewrites.fold 70 r.line do IO.println part

/--
info: nothing_added: accepted
too_quick: rejected
  line 7: the two sides differ:
      n + 0
      n
-/
#guard_msgs in
#eval written (include_str "programs/written.prove")

/--
info: :let nothing_added = ((\n. (natrec ((\n1. (Id Nat (add n1 zero) n1)) :
(Π(_ : Nat). Type)) ((refl (add zero zero)) : (Id Nat (add zero zero)
(add zero zero))) ((\n1. (\n_ih. (J Nat n1 ((\w. (\_. (Id Nat (succ w)
(succ n1)))) : (Π(w : Nat). (Π(_ : (Id Nat n1 w)). Type))) (refl (succ
n1)) (add n1 zero) (sym lzero Nat (add n1 zero) n1 n_ih)))) : (Π(n1 :
Nat). (Π(_ : (Id Nat (add n1 zero) n1)). (Id Nat (succ (add n1 zero))
(succ n1))))) n)) : (Π(n : Nat). (Id Nat (add n zero) n)))
-/
#guard_msgs in
#eval term "nothing_added" (include_str "programs/written.prove")

/--
info: Int: accepted
turn: accepted
tr: accepted
data List_Int: accepted
append: accepted
append_nil: accepted
append_assoc: accepted
reverse: accepted
reverse_append: accepted
reverse_reverse: accepted
-/
#guard_msgs in
#eval again (include_str "programs/reverse.lark")

/--
info: Int: accepted
turn: accepted
tr: accepted
data List_Int: accepted
append: accepted
reverse: accepted
at_once: rejected
  refl: these terms differ
      reverse (reverse x0)
      x0
by_parts: rejected
  refl: these terms differ
      reverse (append (reverse x2) (Cons x1 Nil))
      Cons x1 x2
by_itself: rejected
  refl: these terms differ
      reverse (append (reverse x2) (Cons x1 Nil))
      Cons x1 x2
-/
#guard_msgs in
#eval again (include_str "programs/twice.lark")

/--
info: append_nil: true, by lcore
append_assoc: true, by lcore
reverse_append: true, by lcore
reverse_reverse: true, by lcore
-/
#guard_msgs in
#eval vouched (include_str "programs/reverse.lark")

/--
info: at_once: no answer, lcore does not accept the proof
by_parts: no answer, lcore does not accept the proof
by_itself: no answer, lcore does not accept the proof
-/
#guard_msgs in
#eval vouched (include_str "programs/twice.lark")

/--
info: circle: no answer, it cannot be written for lcore
itself: no answer, it cannot be written for lcore
before: no answer, it cannot be written for lcore
after: no answer, it cannot be written for lcore
endless: no answer, it cannot be written for lcore
-/
#guard_msgs in
#eval vouched (include_str "programs/refused.lark")

end Book.Receipts
