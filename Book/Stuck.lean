import Book.Turns
import Lark.Check.Run

/-!
# A program that cannot get stuck

The code of chapter 14 of the book: a small language with a check that
finds the programs that may get stuck, the promises in Lark's types, and
what they say about a program that never answers. The model of Lark is in
`Lark/Proof/Language.lean`, and what the promises mean in
`Lark/Proof/Descend.lean`.
-/

open Proof Proof.Lark

namespace Book.Stuck

/-! ## A small language that can get stuck -/

inductive Term
  | num (n : Int)
  | truth (b : Bool)
  | add (a b : Term)
  | less (a b : Term)
  | test (c a b : Term)

/-- The next step. An answer has none, and neither has a term that is stuck. -/
def Term.next : Term → Option Term
  | num _ => none
  | truth _ => none
  | add (num m) (num n) => some (num (m + n))
  | add (num m) b => b.next.map (add (num m) ·)
  | add a b => a.next.map (add · b)
  | less (num m) (num n) => some (truth (m < n))
  | less (num m) b => b.next.map (less (num m) ·)
  | less a b => a.next.map (less · b)
  | test (truth true) a _ => some a
  | test (truth false) _ b => some b
  | test c a b => c.next.map (test · a b)

def Term.text : Term → String
  | num n => toString n
  | truth b => toString b
  | add a b => s!"({a.text} + {b.text})"
  | less a b => s!"({a.text} < {b.text})"
  | test c a b => s!"(if {c.text} then {a.text} else {b.text})"

/-- Print the term, and what it comes to after each step. -/
def Term.run (t : Term) (limit : Nat := 9) : IO Unit := do
  IO.println t.text
  match limit, t.next with
  | n + 1, some t => t.run n
  | _, _ => return

open Term

/-- `if 1 < 2 then 3 else 4`, and 5 more. -/
def fine : Term :=
  add (test (less (num 1) (num 2)) (num 3) (num 4)) (num 5)

/-- The same, with the numbers in another place. -/
def wrong : Term := add (less (num 1) (num 2)) (num 5)

/--
info: ((if (1 < 2) then 3 else 4) + 5)
((if true then 3 else 4) + 5)
(3 + 5)
8
-/
#guard_msgs in
#eval fine.run

/--
info: ((1 < 2) + 5)
(true + 5)
-/
#guard_msgs in
#eval wrong.run

/-! ## A check before it runs -/

inductive Kind
  | int | bool
  deriving DecidableEq, Repr

def Term.kind : Term → Option Kind
  | num _ => some .int
  | truth _ => some .bool
  | add a b =>
    if a.kind = some .int ∧ b.kind = some .int then some .int else none
  | less a b =>
    if a.kind = some .int ∧ b.kind = some .int then some .bool else none
  | test c a b =>
    if c.kind = some .bool ∧ a.kind = b.kind then a.kind else none

/-- info: (some (Book.Stuck.Kind.int), none) -/
#guard_msgs in
#eval (fine.kind, wrong.kind)

def Term.Answer : Term → Prop
  | num _ => True
  | truth _ => True
  | _ => False

theorem int_answer {a : Term} (h : a.kind = some .int) (v : a.Answer) :
    ∃ n, a = num n := by
  cases a <;> simp_all [kind, Answer]

theorem bool_answer {a : Term} (h : a.kind = some .bool) (v : a.Answer) :
    a = truth true ∨ a = truth false := by
  cases a <;> simp_all [kind, Answer]

/-- The first half: a term with a kind is not stuck. -/
theorem not_yet_stuck {a : Term} (h : a.kind = some t) :
    a.Answer ∨ ∃ b, a.next = some b := by
  induction a generalizing t with
  | num | truth => exact .inl trivial
  | add a b ha hb | less a b ha hb =>
    simp only [kind, Option.ite_none_right_eq_some] at h
    refine .inr ?_
    rcases ha h.1.1 with va | ⟨a', sa⟩
    · obtain ⟨m, rfl⟩ := int_answer h.1.1 va
      rcases hb h.1.2 with vb | ⟨b', sb⟩
      · obtain ⟨n, rfl⟩ := int_answer h.1.2 vb
        exact ⟨_, rfl⟩
      · cases b <;> simp_all [next]
    · cases a <;> simp_all [next]
  | test c a b hc _ _ =>
    simp only [kind, Option.ite_none_right_eq_some] at h
    refine .inr ?_
    rcases hc h.1.1 with vc | ⟨c', sc⟩
    · rcases bool_answer h.1.1 vc with rfl | rfl <;> exact ⟨_, rfl⟩
    · cases c <;> simp_all [next]

/-- The second half: a step does not change the kind. -/
theorem same_kind {a b : Term} (h : a.kind = some t)
    (s : a.next = some b) : b.kind = some t := by
  fun_induction next a generalizing t b <;>
    simp only [kind, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h s
  all_goals first
    | (subst s; simp_all [kind]; done)
    | (subst s; exact h.1.2 ▸ h.2)
    | (obtain ⟨x, e, rfl⟩ := s; simp_all [kind]; done)
    | (obtain ⟨x, e, rfl⟩ := s; simp_all [kind]; exact h.1.2 ▸ h.2)

/-- `Comes a b`: some number of steps leads from `a` to `b`. -/
inductive Comes : Term → Term → Prop
  | here : Comes a a
  | step : a.next = some b → Comes b c → Comes a c

/-- Together: a term with a kind never comes to a place where it is stuck. -/
theorem never_stuck {a b : Term} (h : a.kind = some t) (r : Comes a b) :
    b.Answer ∨ ∃ c, b.next = some c := by
  induction r with
  | here => exact not_yet_stuck h
  | step s _ ih => exact ih (same_kind h s)

/-! ## Lark -/

/-- No datatypes are needed in this chapter. -/
instance decls : Decls where
  body _ := .unit

instance rdecls : RDecls where
  body _ _ := .top

instance sound : RDecls.Sound where
  weak_ok h := h.elim
  inv_ok _ := trivial

/--
error: Application type mismatch: The argument
  Expr.litBool true
has type
  Expr [] Ty.bool
but is expected to have type
  Expr [] Ty.int
in the application
  Expr.arith (fun x1 x2 => x1 + x2) (Expr.litInt 1) (Expr.litBool true)
-/
#guard_msgs (whitespace := lax) in
def no_such : Expr [] .int :=
  .arith (· + ·) (.litInt 1) (.litBool true : Expr [] .bool)

/-- In Lark the first half is the whole proof. -/
theorem goes_on (e : Expr [] t) : IsVal e ∨ ∃ e', Step e e' :=
  progress e

theorem lark_never_stuck {e e' : Expr [] t} (_ : Proof.Reach e e') :
    IsVal e' ∨ ∃ e'', Step e' e'' :=
  progress e'

/-! ## Running it -/

/-- Take steps until there is an answer, but not more than `limit`. -/
def answer (limit : Nat) (e : Expr [] .int) (taken : Nat := 0) :
    String :=
  match limit, LarkCheck.next e with
  | _, .val _ => match e with
    | .litInt n => s!"{n} after {taken} steps"
    | _ => "no number"
  | 0, _ => s!"no answer after {taken} steps"
  | l + 1, .step e' _ => answer l e' (taken + 1)

def max (m n : Int) : Expr [] .int :=
  .app (.app Examples.max (.litInt m)) (.litInt n)

def sum (n : Int) : Expr [] .int := .app Examples.sum (.litInt n)

/-- info: "7 after 4 steps" -/
#guard_msgs in
#eval answer 100 (max 3 7)

/-- info: "55 after 53 steps" -/
#guard_msgs in
#eval answer 100 (sum 10)

/-- info: "no answer after 100000 steps" -/
#guard_msgs in
#eval answer 100000 loop

/-! ## Promises -/

/-- What `larkcheck` says about each function in a file. -/
def verdicts (file : String) : IO Unit := do
  match LarkCheck.parseThms file >>= fun f => LarkCheck.judge f.1 with
  | .error e => IO.println e
  | .ok v => for r in v.reports do
    IO.println <| r.name ++ match r.v with
      | .ok => ": accepted"
      | .no why => ": rejected, " ++ why
      | .out why => ": outside, " ++ why

/--
info: max: accepted
sum: accepted
mix: rejected, a condition cannot be shown
never: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/promises.lark")

/-- What the types promise about the two calls. -/
theorem max_type (m n : Int) :
    Checks (max m n) (.int fun _ v => m ≤ v ∧ n ≤ v) :=
  .appDen (rb := .int fun η v => m ≤ v ∧ η .here 0 ≤ v)
    (.appDen Examples.max_ok (.sub (.den .lit) (.base fun _ _ _ _ => trivial)) .lit)
    (.sub (.den .lit) (.base fun _ _ _ _ => trivial)) .lit

theorem sum_type (n : Int) : Checks (sum n) (.int fun _ v => n ≤ v) :=
  .appDen (rb := .int fun η v => η .here 0 ≤ v)
    Examples.sum_ok (.sub (.den .lit) (.base fun _ _ _ _ => trivial)) .lit

/-! ## The first try -/

/-- It comes to an answer, and the answer keeps the promise. -/
def Delivers (p : Int → Prop) (e : Expr [] .int) : Prop :=
  ∃ n, Proof.Reach e (.litInt n) ∧ p n

/-- With a function that runs, the way to the answer need not be written. -/
theorem delivers_of {e : Expr [] .int} (limit : Nat) {n : Int}
    (h : (LarkCheck.value limit e).map (·.1) = some (.litInt n)) (hp : p n) :
    Delivers p e := by
  match hv : LarkCheck.value limit e with
  | none => simp [hv] at h
  | some ⟨v, _, r⟩ => simp [hv] at h; subst h; exact ⟨n, r, hp⟩

theorem sum_delivers : Delivers (3 ≤ ·) (sum 3) :=
  delivers_of 20 (n := 6) (by with_unfolding_all rfl) (by decide)

theorem loop_type : Checks loop (.int fun _ _ => False) :=
  loop_typed

/-- `loop` takes a step to itself, and there is no other. -/
theorem loop_stays (h : Proof.Reach loop e) : e = loop :=
  h.keeps (I := (· = loop)) (fun s i => by
    subst i; exact Step.det s loop_step) rfl

theorem never_delivers (p : Int → Prop) : ¬ Delivers p loop := by
  intro ⟨n, h, _⟩
  cases loop_stays h

theorem first_try_fails : ¬ ∀ (e : Expr [] .int) (p : Int → Prop),
    Checks e (.int fun _ => p) → Delivers p e :=
  fun h => never_delivers _ (h loop _ loop_type)

/-! ## The second try -/

/-- Wherever it comes, it is at a good answer or can go on. -/
def Keeps (p : Int → Prop) (e : Expr [] .int) : Prop :=
  ∀ e', Proof.Reach e e' →
    (∃ n, e' = .litInt n ∧ p n) ∨ ∃ e'', Step e' e''

theorem loop_keeps (p : Int → Prop) : Keeps p loop := by
  intro e' h
  cases loop_stays h
  exact .inr ⟨loop, loop_step⟩

/-- The same, but only for the first `k` steps. -/
def KeepsFor (k : Nat) (p : Int → Prop) (e : Expr [] .int) : Prop :=
  ∀ j e', j ≤ k → Proof.Steps j e e' →
    (∃ n, e' = .litInt n ∧ p n) ∨ ∃ e'', Step e' e''

theorem keeps_iff : Keeps p e ↔ ∀ k, KeepsFor k p e :=
  ⟨fun h _ _ e' _ s => h e' ⟨_, s⟩,
   fun h e' ⟨j, s⟩ => h j j e' (Nat.le_refl j) s⟩

/-- Good for no steps: it is not stuck at once, or wrong at once. -/
theorem keeps_zero (s : Step e e') : KeepsFor 0 p e := by
  intro j _ hj hs
  cases Nat.le_zero.mp hj
  cases hs; exact .inr ⟨_, s⟩

/-- A step costs one. -/
theorem keeps_step (s : Step e e') (h : KeepsFor k p e') :
    KeepsFor (k + 1) p e := by
  intro j x hj hs
  cases hs with
  | refl => exact .inr ⟨_, s⟩
  | cons s' hs => cases Step.det s s'; exact h _ x (by omega) hs

/-- `loop` once more, by counting steps. -/
theorem loop_keeps_for (k : Nat) : KeepsFor k p loop := by
  induction k with
  | zero => exact keeps_zero loop_step
  | succ k ih => exact keeps_step loop_step ih

/-- It is the form in the model, for an integer. -/
theorem keeps_model : KeepsFor k p e ↔
    Lark.SemE (fun _ v => ∃ n, v = .litInt n ∧ p n) k e := by
  constructor
  · intro h j e' hj hs
    exact (h j e' hj hs).imp_left fun ⟨n, h, hp⟩ => ⟨h ▸ .int, n, h, hp⟩
  · intro h j e' hj hs
    exact (h j e' hj hs).imp_left (·.2)

/-! ## Functions -/

/-- A function that keeps a promise for `k` steps, for every good argument. -/
def FnKeepsFor (k : Nat) (p : Int → Prop) (q : Int → Int → Prop)
    (f : Expr [] (.fn .int .int)) : Prop :=
  ∀ j, j ≤ k → ∀ n, p n → KeepsFor j (q n) (.app f (.litInt n))

/-- The argument for recursion. To show that `f` is good for `k` steps, it may
be used that it is good for every smaller number. -/
theorem by_steps {body : Expr [.int, .fn .int .int] .int}
    (h : ∀ k, FnKeepsFor k p q (.recfn body) → ∀ n, p n →
      KeepsFor k (q n) (body.inst₂ (.litInt n) (.recfn body))) :
    ∀ k, FnKeepsFor k p q (.recfn body) := by
  intro k
  induction k with
  | zero =>
    intro j hj n _
    cases Nat.le_zero.mp hj
    exact keeps_zero (.betaRec .int)
  | succ k ih =>
    intro j hj n hn
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact ih j (by omega) n hn
    · exact keeps_step (.betaRec .int) (h k ih n hn)

/-! ## The theorem -/

theorem promise_kept {e : Expr [] .int} {p : Int → Prop}
    (d : Checks e (.int fun _ => p)) : Keeps p e := by
  intro e' ⟨_, h⟩
  exact (safety d h).imp_left fun ⟨_, h⟩ => h 0

/-- What we know about every call of `max`, and of `sum`. -/
theorem max_keeps (m n : Int) : Keeps (fun v => m ≤ v ∧ n ≤ v) (max m n) :=
  promise_kept (max_type m n)

theorem sum_keeps (n : Int) : Keeps (n ≤ ·) (sum n) :=
  promise_kept (sum_type n)

/-- info: 'Book.Stuck.promise_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms promise_kept
