import Book.Rewrites
import Lcore.Check.Reader
import Lcore.Proof.Kernel

/-!
# A proof is a program

The code of chapter 19 of the book: proofs that are written as programs in
Lean, a small language of proofs with its checker, why a contradiction has no
proof there, and what the checker for lcore says about some files. The rules
of lcore are in `Lcore/Proof/TypeTheory.lean`, and the proof that they are
consistent is in `Lcore/Proof/Consistency.lean`.
-/

namespace Book.Proofs

/-! ## The same program twice -/

def turn (α β : Type) : α × β → β × α :=
  fun p => (p.2, p.1)

theorem and_turn (a b : Prop) : a ∧ b → b ∧ a :=
  fun p => ⟨p.2, p.1⟩

/-! ## A small language of proofs -/

inductive Claim
  | letter (n : Nat)
  | never
  | both (a b : Claim)
  | either (a b : Claim)
  | implies (a b : Claim)
  deriving DecidableEq

open Claim

inductive Term
  | var (n : Nat)
  | fn (a : Claim) (body : Term)
  | call (f x : Term)
  | pair (s t : Term)
  | first (t : Term)
  | second (t : Term)
  | left (t : Term) (b : Claim)
  | right (a : Claim) (t : Term)
  | cases (t l r : Term)
  | absurd (t : Term) (a : Claim)

/-- What the term is a proof of, if `known` is what we may assume. -/
def Term.proves (known : List Claim) : Term → Option Claim
  | var n => known[n]?
  | fn a body => (body.proves (a :: known)).map (implies a)
  | call f x =>
    match f.proves known, x.proves known with
    | some (implies a b), some c => if a = c then some b else none
    | _, _ => none
  | pair s t =>
    match s.proves known, t.proves known with
    | some a, some b => some (both a b)
    | _, _ => none
  | first t =>
    match t.proves known with
    | some (both a _) => some a
    | _ => none
  | second t =>
    match t.proves known with
    | some (both _ b) => some b
    | _ => none
  | left t b => (t.proves known).map (either · b)
  | right a t => (t.proves known).map (either a)
  | cases t l r =>
    match t.proves known with
    | some (either a b) =>
      if l.proves (a :: known) = r.proves (b :: known)
      then l.proves (a :: known) else none
    | _ => none
  | absurd t a =>
    if t.proves known = some never then some a else none

/-- A claim as text, with letters from `a`. -/
def Claim.text : Claim → String
  | letter n => String.singleton (Char.ofNat (97 + n))
  | never => "never"
  | both a b => s!"({a.text} and {b.text})"
  | either a b => s!"({a.text} or {b.text})"
  | implies a b => s!"({a.text} → {b.text})"

/-- Print what the term proves. -/
def Term.show (t : Term) : IO Unit :=
  match t.proves [] with
  | some a => IO.println a.text
  | none => IO.println "not a proof"

abbrev a := letter 0
abbrev b := letter 1

def both_turn : Term :=
  .fn (both a b) (.pair (.second (.var 0)) (.first (.var 0)))

/-- info: ((a and b) → (b and a)) -/
#guard_msgs in
#eval both_turn.show

def either_turn : Term :=
  .fn (either a b)
    (.cases (.var 0) (.right b (.var 0)) (.left (.var 0) a))

/-- info: ((a or b) → (b or a)) -/
#guard_msgs in
#eval either_turn.show

/-- It gives back the first half where the second is asked for. -/
def no_function : Term :=
  .fn (both a b) (.call (.first (.var 0)) (.second (.var 0)))

/-- info: not a proof -/
#guard_msgs in
#eval no_function.show

/-! ## Why `never` has no proof -/

/-- Is the claim true, when `row` says which letters are true? -/
def Claim.holds (row : Nat → Bool) : Claim → Bool
  | letter n => row n
  | never => false
  | both a b => a.holds row && b.holds row
  | either a b => a.holds row || b.holds row
  | implies a b => !a.holds row || b.holds row

theorem proves_right (t : Term) (known : List Claim) (a : Claim)
    (yes : t.proves known = some a) (row : Nat → Bool)
    (all : ∀ k ∈ known, k.holds row) : a.holds row := by
  induction t generalizing known a with
  | var n => exact all a (List.mem_of_getElem? yes)
  | fn c body ih =>
    simp only [Term.proves, Option.map_eq_some_iff] at yes
    obtain ⟨b, yes, rfl⟩ := yes
    have := ih _ _ yes
    cases h : c.holds row <;> simp_all [holds]
  | call f x hf hx =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c b d ef ex
      have hf := hf _ _ ef all
      have hx := hx _ _ ex all
      split at yes <;> simp_all [holds]
    · simp at yes
  | pair s t hs ht =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c d es et
      have := hs _ _ es all
      have := ht _ _ et all
      simp_all
      simp_all [← yes, holds]
    · simp at yes
  | first t ih | second t ih =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i e
      have := ih _ _ e all
      simp_all [holds]
    · simp at yes
  | left t b ih | right b t ih =>
    simp only [Term.proves, Option.map_eq_some_iff] at yes
    obtain ⟨c, yes, rfl⟩ := yes
    have := ih _ _ yes all
    simp_all [holds]
  | cases t l r ht hl hr =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c d e
      split at yes
      · rename_i same
        have either := ht _ _ e all
        have := hl _ _ yes
        have := hr _ _ (same ▸ yes)
        simp only [holds, Bool.or_eq_true] at either
        rcases either with h | h <;> simp_all
      · simp at yes
    · simp at yes
  | absurd t c ih =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i e
      have := ih _ _ e all
      simp [holds] at this
    · simp at yes

theorem never_unproved (t : Term) : t.proves [] ≠ some never := by
  intro yes
  have := proves_right t [] never yes (fun _ => true) (by simp)
  simp [holds] at this

/-- One row where the claim is false is enough. -/
theorem no_proof (a : Claim) (row : Nat → Bool)
    (no : a.holds row = false) (t : Term) : t.proves [] ≠ some a := by
  intro yes
  simp [proves_right t [] a yes row (by simp)] at no

/-- To know that one of two is true is not to know that the first is. -/
theorem not_first (t : Term) :
    t.proves [] ≠ some (implies (either a b) a) :=
  no_proof _ (fun n => n == 1) rfl t

/-! ## Claims about numbers -/

def add : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => add m n + 1

theorem add_zero : (n : Nat) → add n 0 = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (add_zero n)

/--
error: fail to show termination for
  Book.Proofs.forever
with errors
failed to infer structural recursion:
no parameters suitable for structural recursion

well-founded recursion cannot be used, `Book.Proofs.forever` does not take any (non-fixed) arguments
-/
#guard_msgs in
theorem forever : False := forever

/-- What the checker for lcore says about the terms in the file. -/
def judged (file : String) : IO Unit :=
  Proof.Lcore.run file fun names name verdict =>
    match verdict with
    | .accepted _ => IO.println s!"{name}: accepted"
    | .outside word => IO.println s!"{name}: outside, it uses {word}"
    | .rejected why => do
      IO.println s!"{name}: rejected"
      for line in (why names).splitOn "\n" do IO.println s!"  {line}"

/--
info: add: accepted
up: accepted
add_zero: accepted
-/
#guard_msgs in
#eval judged (include_str "programs/addzero.lcore")

/--
info: too_quick: rejected
  refl: these terms differ
      x0
      zero
no_type: rejected
  x0
    is applied, but its type is
      Nat
forever: outside, it uses fix
itself: rejected
  the type is
      Type_1
    but expected
      Type
data Set: rejected
  Set does not fit in Type_0: the type is
      Type_1
    but expected
      Type
-/
#guard_msgs in
#eval judged (include_str "programs/rejected.lcore")

end Book.Proofs
