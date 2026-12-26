import Book.Sorted
import Lark.Check.GrammarProof
import Lark.Check.Run

/-!
# From a file to a verdict

The code of chapter 17 of the book: what a verdict from `larkcheck` says, how
the patterns of a `match` are split up, and a translation from names to places.
The type checker is in `Lark/Proof/Checker.lean`, and what is done before it in
`Lark/Check/`.
-/

open Proof Proof.Lark Proof.Lark.Checker

namespace Book.Verdicts

/-! ## Three verdicts -/

/-- What `larkcheck` says about each function, and about the file. -/
def judged (file : String) : IO Unit := do
  Stuck.verdicts file
  match LarkCheck.parseThms file >>= fun f => LarkCheck.judge f.1 with
  | .error _ => pure ()
  | .ok v => IO.println <| "the file: " ++
    if v.whole = some true then "accepted" else "not accepted"

/--
info: share: accepted
guarded: accepted
careless: rejected, a condition cannot be shown
square: rejected, a condition cannot be shown
same: outside, == on strings
the file: not accepted
-/
#guard_msgs in
#eval judged (include_str "programs/shares.lark")

/-! ## Patterns -/

/-- The values of `type Tree = | Leaf | Node of Tree, Tree`. -/
inductive Value
  | leaf
  | node (x y : Value)
  deriving DecidableEq, Repr

inductive Pattern
  | any
  | leaf
  | node (p q : Pattern)
  deriving DecidableEq, Repr

/-- Does the pattern fit the value? -/
def Pattern.fits : Pattern → Value → Bool
  | .any, _ => true
  | .leaf, .leaf => true
  | .node p q, .node x y => p.fits x && q.fits y
  | _, _ => false

/-- One pattern for each value. -/
def fitAll : List Pattern → List Value → Bool
  | [], [] => true
  | p :: ps, v :: vs => p.fits v && fitAll ps vs
  | _, _ => false

/-- The patterns of a branch, and its number. -/
abbrev Row := List Pattern × Nat

/-- The number of the first branch that fits. -/
def first (rows : List Row) (vs : List Value) : Option Nat :=
  (rows.find? fun r => fitAll r.1 vs).map (·.2)

/-- The branches of `pick`. -/
def pick : List Row := [
  ([.leaf, .any], 1),
  ([.any, .leaf], 2),
  ([.node .leaf .any, .any], 3),
  ([.any, .node .any .any], 4)]

/-! ## Questions -/

/-- What to do with a row of values. -/
inductive Plan
  | fail
  | take (branch : Nat)
  /-- Go on without the first value. -/
  | drop (next : Plan)
  /-- Look at the first value. A node is replaced by its two parts. -/
  | look (ifLeaf ifNode : Plan)
  deriving DecidableEq, Repr

def Plan.run : Plan → List Value → Option Nat
  | .take n, [] => some n
  | .drop t, _ :: vs => t.run vs
  | .look t _, .leaf :: vs => t.run vs
  | .look _ t, .node x y :: vs => t.run (x :: y :: vs)
  | _, _ => none

/-- What is left of a row when the first value is a leaf. -/
def leafRow : Row → Option Row
  | (.any :: ps, n) => some (ps, n)
  | (.leaf :: ps, n) => some (ps, n)
  | _ => none

/-- What is left of a row when the first value is a node. -/
def nodeRow : Row → Option Row
  | (.any :: ps, n) => some (.any :: .any :: ps, n)
  | (.node p q :: ps, n) => some (p :: q :: ps, n)
  | _ => none

/-- What is left of a row when the first value is not looked at. -/
def dropRow : Row → Option Row
  | (.any :: ps, n) => some (ps, n)
  | _ => none

/-! ### Why it comes to an end -/

def Pattern.size : Pattern → Nat
  | .any => 0
  | .leaf => 1
  | .node p q => p.size + q.size + 1

def rowSize (r : Row) : Nat := (r.1.map Pattern.size).sum
def size (rows : List Row) : Nat := (rows.map rowSize).sum

/-- Does the row ask something about the first value? -/
def asks : Row → Bool
  | (.leaf :: _, _) => true
  | (.node _ _ :: _, _) => true
  | _ => false

theorem size_le {f : Row → Option Row}
    (hf : ∀ r r', f r = some r' → rowSize r' ≤ rowSize r) :
    ∀ rows, size (rows.filterMap f) ≤ size rows
  | [] => Nat.le_refl _
  | r :: rows => by
    have ih := size_le hf rows
    cases h : f r with
    | none => simp [size, h] at *; omega
    | some r' => have := hf r r' h; simp [size, h] at *; omega

theorem size_lt {f : Row → Option Row}
    (hf : ∀ r r', f r = some r' → rowSize r' ≤ rowSize r)
    (ha : ∀ r, asks r = true → 0 < rowSize r ∧
      ∀ r', f r = some r' → rowSize r' < rowSize r) :
    ∀ rows, rows.any asks = true → size (rows.filterMap f) < size rows
  | r :: rows, h => by
    have le := size_le hf rows
    simp only [List.any_cons, Bool.or_eq_true] at h
    cases hr : f r with
    | none =>
      rcases h with h | h
      · have := (ha r h).1; simp [size, hr] at *; omega
      · have := size_lt hf ha rows h; simp [size, hr] at *; omega
    | some r' =>
      rcases h with h | h
      · have := (ha r h).2 r' hr; simp [size, hr] at *; omega
      · have := size_lt hf ha rows h; have := hf r r' hr
        simp [size, hr] at *; omega

theorem leaf_smaller (rows : List Row) (h : rows.any asks = true) :
    size (rows.filterMap leafRow) < size rows := by
  refine size_lt ?_ ?_ rows h
  · intro r r' h
    unfold leafRow at h
    split at h <;> cases h <;> simp [rowSize, Pattern.size]
  · intro r h
    unfold asks at h
    split at h
    · exact ⟨by simp [rowSize, Pattern.size]; omega, fun r' h => by
        cases h; simp [rowSize, Pattern.size]⟩
    · exact ⟨by simp [rowSize, Pattern.size]; omega, fun r' h => by cases h⟩
    · cases h

theorem node_smaller (rows : List Row) (h : rows.any asks = true) :
    size (rows.filterMap nodeRow) < size rows := by
  refine size_lt ?_ ?_ rows h
  · intro r r' h
    unfold nodeRow at h
    split at h <;> cases h <;> simp [rowSize, Pattern.size] <;> omega
  · intro r h
    unfold asks at h
    split at h
    · exact ⟨by simp [rowSize, Pattern.size]; omega, fun r' h => by cases h⟩
    · exact ⟨by simp [rowSize, Pattern.size]; omega, fun r' h => by
        cases h; simp [rowSize, Pattern.size]; omega⟩
    · cases h

/-- With a value less, the rows are no larger. -/
theorem drop_smaller (rows : List Row) (n : Nat) :
    Prod.Lex (· < ·) (· < ·) (size (rows.filterMap dropRow), n)
      (size rows, n + 1) := by
  have : size (rows.filterMap dropRow) ≤ size rows := by
    refine size_le (fun r r' h => ?_) _
    unfold dropRow at h
    split at h <;> cases h
    simp [rowSize, Pattern.size]
  rcases Nat.lt_or_eq_of_le this with h | h
  · exact .left _ _ h
  · rw [h]; exact .right _ (Nat.lt_succ_self n)

/-! ### The plan -/

/-- A plan for `n` values. -/
def plan (n : Nat) (rows : List Row) : Plan :=
  match n, rows with
  | _, [] => .fail
  | 0, r :: _ => .take r.2
  | n + 1, r :: rs =>
    if h : (r :: rs).any asks then
      .look (plan n ((r :: rs).filterMap leafRow))
        (plan (n + 2) ((r :: rs).filterMap nodeRow))
    else .drop (plan n ((r :: rs).filterMap dropRow))
termination_by (size rows, n)
decreasing_by
  · exact .left _ _ (leaf_smaller _ h)
  · exact .left _ _ (node_smaller _ h)
  · exact drop_smaller _ n

/-- The plan, one question on each line. -/
def Plan.lines (indent : String) : Plan → List String
  | .fail => [indent ++ "no branch"]
  | .take n => [indent ++ "branch " ++ toString n]
  | .drop t => (indent ++ "drop") :: t.lines indent
  | .look t u => (indent ++ "leaf:") :: t.lines (indent ++ "  ") ++
      (indent ++ "node:") :: u.lines (indent ++ "  ")

def Plan.show (t : Plan) : IO Unit := (t.lines "").forM IO.println

/--
info: leaf:
  leaf:
    branch 1
  node:
    drop
    drop
    branch 1
node:
  leaf:
    drop
    leaf:
      branch 2
    node:
      drop
      drop
      branch 3
  node:
    drop
    drop
    drop
    leaf:
      branch 2
    node:
      drop
      drop
      branch 4
-/
#guard_msgs in
#eval (plan 2 pick).show

/-! ### The plan is right -/

/-- If each row fits before exactly when what is left of it fits after, then
the first row is the same. -/
theorem first_step {f : Row → Option Row} {vs ws : List Value}
    (h : ∀ r, match f r with
      | none => fitAll r.1 vs = false
      | some r' => r'.2 = r.2 ∧ fitAll r'.1 ws = fitAll r.1 vs) :
    ∀ rows, first (rows.filterMap f) ws = first rows vs
  | [] => rfl
  | r :: rows => by
    have ih := first_step h rows
    have hr := h r
    unfold first at *
    cases hf : f r with
    | none =>
      simp only [hf] at hr
      rw [List.filterMap_cons_none hf, ih, List.find?_cons, hr]
    | some r' =>
      simp only [hf] at hr
      rw [List.filterMap_cons_some hf, List.find?_cons, List.find?_cons, hr.2]
      cases fitAll r.1 vs
      · exact ih
      · simp [hr.1]

theorem leaf_step (vs : List Value) (rows : List Row) :
    first (rows.filterMap leafRow) vs = first rows (.leaf :: vs) :=
  first_step (f := leafRow) (vs := .leaf :: vs) (ws := vs) (fun
    | ([], _) => rfl
    | (.any :: _, _) => ⟨rfl, rfl⟩
    | (.leaf :: _, _) => ⟨rfl, rfl⟩
    | (.node _ _ :: _, _) => rfl) rows

theorem node_step (x y : Value) (vs : List Value) (rows : List Row) :
    first (rows.filterMap nodeRow) (x :: y :: vs) =
      first rows (.node x y :: vs) :=
  first_step (f := nodeRow) (vs := .node x y :: vs) (ws := x :: y :: vs) (fun
    | ([], _) => rfl
    | (.any :: _, _) => ⟨rfl, rfl⟩
    | (.leaf :: _, _) => rfl
    | (.node _ _ :: _, _) => ⟨rfl, (Bool.and_assoc ..).symm⟩) rows

/-- If no row asks about the first value, we may leave it out. -/
theorem drop_step (v : Value) (vs : List Value) :
    ∀ rows, rows.any asks = false →
      first (rows.filterMap dropRow) vs = first rows (v :: vs) := by
  intro rows h
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have ih := ih h.2
    match r, h.1 with
    | ([], _), _ =>
      simpa [first, dropRow, fitAll] using ih
    | (.any :: ps, n), _ =>
      unfold first at *
      rw [List.filterMap_cons_some (f := dropRow) (b := (ps, n)) rfl,
        List.find?_cons, List.find?_cons]
      simp only [fitAll, Pattern.fits, Bool.true_and]
      cases fitAll ps vs
      · exact ih
      · rfl

/-- What is left of the rows has one pattern for each value again. -/
theorem lengths {f : Row → Option Row} {n m : Nat} {rows : List Row}
    (hf : ∀ r r', f r = some r' → r.1.length = n → r'.1.length = m)
    (hr : ∀ r ∈ rows, r.1.length = n) :
    ∀ r ∈ rows.filterMap f, r.1.length = m := by
  intro r' h
  obtain ⟨r, h, e⟩ := List.mem_filterMap.1 h
  exact hf r r' e (hr r h)

/-- For all rows and all values, the plan leads to the first branch that
fits. -/
theorem plan_right (n : Nat) (rows : List Row) (vs : List Value)
    (hn : vs.length = n) (hr : ∀ r ∈ rows, r.1.length = n) :
    (plan n rows).run vs = first rows vs := by
  fun_induction plan n rows generalizing vs with
  | case1 => rfl
  | case2 r rs =>
    cases vs with
    | cons => cases hn
    | nil =>
      have := hr r (by simp)
      obtain ⟨ps, k⟩ := r
      cases ps with
      | cons => cases this
      | nil => rfl
  | case3 n r rs h ih1 ih2 =>
    match vs, hn with
    | .leaf :: vs, hn =>
      rw [← leaf_step]
      refine ih1 vs (Nat.succ.inj hn) (lengths (fun r r' h l => ?_) hr)
      unfold leafRow at h
      split at h <;> cases h <;> simpa using l
    | .node x y :: vs, hn =>
      rw [← node_step]
      refine ih2 (x :: y :: vs) (by simpa using hn)
        (lengths (fun r r' h l => ?_) hr)
      unfold nodeRow at h
      split at h <;> cases h <;> simpa using l
  | case4 n r rs h ih =>
    match vs, hn with
    | v :: vs, hn =>
      rw [← drop_step v vs _ (by simpa using h)]
      refine ih vs (Nat.succ.inj hn) (lengths (fun r r' h l => ?_) hr)
      unfold dropRow at h
      split at h <;> cases h
      simpa using l

/-- No branch is missing in the plan. -/
def Plan.full : Plan → Bool
  | .fail => false
  | .take _ => true
  | .drop t => t.full
  | .look t u => t.full && u.full

theorem full_iff (n : Nat) (rows : List Row) :
    (plan n rows).full = true ↔
      ∀ vs, vs.length = n → ((plan n rows).run vs).isSome = true := by
  fun_induction plan n rows with
  | case1 n =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h (List.replicate n .leaf) (by simp)
  | case2 r rs =>
    refine ⟨fun _ vs hn => ?_, fun _ => rfl⟩
    cases vs with
    | nil => rfl
    | cons => cases hn
  | case3 n r rs h ih1 ih2 =>
    simp only [Plan.full, Bool.and_eq_true, ih1, ih2]
    constructor
    · rintro ⟨h1, h2⟩ vs hn
      match vs, hn with
      | .leaf :: vs, hn => exact h1 vs (Nat.succ.inj hn)
      | .node x y :: vs, hn => exact h2 (x :: y :: vs) (by simpa using hn)
    · refine fun h => ⟨fun vs hn => h (.leaf :: vs) (by simp [hn]), ?_⟩
      intro vs hn
      match vs, hn with
      | x :: y :: vs, hn => exact h (.node x y :: vs) (by simpa using hn)
  | case4 n r rs h ih =>
    simp only [Plan.full, ih]
    constructor
    · intro h vs hn
      match vs, hn with
      | _ :: vs, hn => exact h vs (Nat.succ.inj hn)
    · exact fun h vs hn => h (.leaf :: vs) (by simp [hn])

/-- A match is accepted exactly when each row of values has a branch. -/
theorem covers (n : Nat) (rows : List Row)
    (hr : ∀ r ∈ rows, r.1.length = n) :
    (plan n rows).full = true ↔
      ∀ vs, vs.length = n → (first rows vs).isSome = true := by
  rw [full_iff n rows]
  constructor <;> intro h vs hn
  · rw [← plan_right n rows vs hn hr]; exact h vs hn
  · rw [plan_right n rows vs hn hr]; exact h vs hn

/-- info: true -/
#guard_msgs in
#eval (plan 2 pick).full

/-- info: false -/
#guard_msgs in
#eval (plan 2 (pick.take 3)).full

/-! ### The same in Lark -/

/--
info: pick: accepted
gap: rejected, the match does not cover all cases
the file: not accepted
-/
#guard_msgs in
#eval judged (include_str "programs/branches.lark")

/--
info: part: accepted
late: rejected, a condition cannot be shown
the file: not accepted
-/
#guard_msgs in
#eval judged (include_str "programs/order.lark")

/-! ## What an accepted file is worth -/

open LarkCheck (Dats AOf SOf declsOf rdeclsOf soundOf Verdicts judge parseThms)

/-- A program in the model, with its datatypes and its type. -/
abbrev Program := (D : Dats) × (t : Ty) × AOf D t

/-- What `p` promises is `r`. A program that uses `p`, and only counts on what
`r` says, never gets stuck: it is finished, or can take another step. -/
def Safe (p : Program) (r : SOf p.1 p.2.1) : Prop :=
  letI := declsOf p.1
  letI := rdeclsOf p.1
  ∀ {u : Ty} (use : Expr [] (.fn p.2.1 u)) (s : RTy [] u),
    Checks use (.fn (r.sem fun _ => 0) s.wk) →
      ∀ j e', Lark.Steps j (.app use p.2.2.erase) e' →
        IsVal e' ∨ ∃ e'', Step e' e''

/-- If the file is accepted there is a program, and a derivation that the
checker has said yes to. -/
def Backed (v : Verdicts) : Prop :=
  v.whole = some true →
    ∃ p : Program, v.prog = some p ∧
      ∃ r, LarkCheck.checkOf p.1 p.2.2 r = true

/-- If `x` gives something, it has the property `P`. -/
def Always (P : α → Prop) (x : Except ε α) : Prop := ∀ a, x = .ok a → P a

theorem Always.pure {P : α → Prop} (h : P a) :
    Always (ε := ε) P (pure a) := by
  intro b hb; cases hb; exact h

theorem Always.bindIn {P : β → Prop} {x : Except ε α}
    {f : α → Except ε β}
    (h : ∀ a, x = .ok a → Always P (f a)) : Always P (x >>= f) := by
  intro b hb
  cases x with
  | error => cases hb
  | ok a => exact h a rfl b hb

theorem Always.bind {P : β → Prop} {x : Except ε α}
    {f : α → Except ε β}
    (h : ∀ a, Always P (f a)) : Always P (x >>= f) :=
  .bindIn fun a _ => h a

theorem goAll_checked {D : Dats} {E : LarkCheck.Env}
    {items : List LarkCheck.Item} {rs : List LarkCheck.Report}
    {p : (t : Ty) × AOf D t}
    (h : LarkCheck.goAll D E items = .ok (rs, some (true, p))) :
    ∃ r, LarkCheck.checkOf D p.2 r = true := by
  unfold LarkCheck.goAll at h
  simp only [Except.map] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨u, a, s⟩, _, h⟩ := Option.map_eq_some_iff.1 h.2
    have h1 := congrArg Prod.fst h
    cases congrArg Prod.snd h
    exact ⟨s, h1⟩

theorem round_checked : Always Backed (LarkCheck.round E fs insts) := by
  unfold LarkCheck.round
  refine .bind fun _ => ?_
  extract_lets
  refine .bind fun _ => ?_
  extract_lets
  refine .bind fun ⟨E', D⟩ => .bind fun _ => .bindIn fun ⟨rs, w⟩ h => ?_
  refine .pure fun hw => ?_
  obtain ⟨hm, hw⟩ := Option.ite_none_right_eq_some.1 hw
  obtain ⟨⟨ok, p⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 hw
  refine ⟨⟨D, p⟩, ?_, goAll_checked h⟩
  simp only [Option.bind_some, hm, Bool.and_self, ite_true]

theorem rounds_checked :
    ∀ n E insts, Always Backed (LarkCheck.rounds fs n E insts)
  | 0, _, _ => by intro _ h; cases h
  | n + 1, E, insts => by
    unfold LarkCheck.rounds
    split
    · next v h => intro w hw; cases hw; exact round_checked v h
    · exact rounds_checked n _ _
    · split
      · intro _ h; cases h
      · exact rounds_checked n _ _

/-- What is accepted has a derivation, for each file. -/
theorem judge_checked : Always Backed (judge ds) := by
  unfold judge
  extract_lets
  rename_i go
  have hgo : ∀ u, Always Backed (go u) := by
    intro u
    unfold go
    refine .bind fun _ => ?_
    extract_lets
    refine .bind fun _ => ?_
    extract_lets
    rename_i more
    have hmore : ∀ u, Always Backed (more u) := by
      intro u
      unfold more
      extract_lets
      refine .bind fun _ => ?_
      extract_lets
      refine .bindIn fun v h => .pure fun hw => ?_
      obtain ⟨hs, hw⟩ := Option.ite_none_right_eq_some.1 hw
      obtain ⟨p, hp, hr⟩ := rounds_checked _ _ _ v h hw
      exact ⟨p, by simp only [hs, ite_true]; exact hp, hr⟩
    split
    · exact .bind fun u => hmore u
    · exact hmore _
  split
  · exact .bind fun u => hgo u
  · exact hgo ()

/-- What `larkcheck` has read is what is written, by the rules. -/
theorem read_right (h : parseThms s = .ok file) :
    ∃ ts, LarkCheck.Grammar.Text true s.toList ts ∧
      LarkCheck.Grammar.ProgramT ts file :=
  LarkCheck.Grammar.parseThms_sound h

theorem checked_safe (p : Program) (r : SOf p.1 p.2.1)
    (h : LarkCheck.checkOf p.1 p.2.2 r = true) : Safe p r := by
  letI := declsOf p.1; letI := rdeclsOf p.1; letI := soundOf p.1
  intro u use s hu j e' hs
  have hp := (LarkCheck.program_safe p.1 p.2.2 r h).1
  exact (safety (.app hu hp) hs).imp And.left id

/-- If `larkcheck` accepts a file, it has a program that keeps a promise. -/
theorem accepted_safe (h : judge ds = .ok v) (hw : v.whole = some true) :
    ∃ p r, v.prog = some p ∧ Safe p r := by
  obtain ⟨p, hp, r, hr⟩ := judge_checked v h hw
  exact ⟨p, r, hp, checked_safe p r hr⟩

/-! ## The gap -/

/-- A translation that does not read the file. -/
def idle (_ : List LarkCheck.Decl) : Program :=
  let D : Dats := { bodies := #[] }
  ⟨D, .unit, @A.unit (declsOf D) []⟩

theorem idle_safe (ds : List LarkCheck.Decl) : ∃ r, Safe (idle ds) r :=
  ⟨@S.top (declsOf _) _ _, checked_safe _ _ rfl⟩

/-! ### From names to places -/

/-- What is written: a variable is a name. -/
inductive Named
  | num (n : Int)
  | var (x : String)
  | sub (a b : Named)
  | letE (x : String) (a b : Named)

/-- What is run: a variable is a place, counted from the inside. -/
inductive Placed
  | num (n : Int)
  | var (i : Nat)
  | sub (a b : Placed)
  | letE (a b : Placed)
  deriving Repr

/-- The value of a name is the latest one it was given. -/
def Named.value : Named → List (String × Int) → Option Int
  | .num n, _ => some n
  | .var x, env => env.lookup x
  | .sub a b, env => do return (← a.value env) - (← b.value env)
  | .letE x a b, env => do b.value ((x, ← a.value env) :: env)

def Placed.value : Placed → List Int → Option Int
  | .num n, _ => some n
  | .var i, env => env[i]?
  | .sub a b, env => do return (← a.value env) - (← b.value env)
  | .letE a b, env => do b.value ((← a.value env) :: env)

/-- Look for the name from the inside. -/
def inner (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else (inner x ys).map (· + 1)

/-- Look for the name from the outside. -/
def outer (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => match outer x ys with
    | some i => some (i + 1)
    | none => if x == y then some 0 else none

/-- The translation, given a way to look for names. -/
def Named.place (find : String → List String → Option Nat) :
    Named → List String → Option Placed
  | .num n, _ => some (.num n)
  | .var x, xs => (find x xs).map .var
  | .sub a b, xs => do
    return .sub (← a.place find xs) (← b.place find xs)
  | .letE x a b, xs => do
    return .letE (← a.place find xs) (← b.place find (x :: xs))

/-- `let x = 10 in let x = x - 3 in x - 1` -/
def twice : Named :=
  .letE "x" (.num 10) <| .letE "x" (.sub (.var "x") (.num 3)) <|
    .sub (.var "x") (.num 1)

/-- info: some 6 -/
#guard_msgs in
#eval twice.value []

/-- info: some 6 -/
#guard_msgs in
#eval (twice.place inner []).bind (·.value [])

/-- info: some 9 -/
#guard_msgs in
#eval (twice.place outer []).bind (·.value [])

/-- `find` only answers with places that there are. -/
def InRange (find : String → List String → Option Nat) : Prop :=
  ∀ x xs i, find x xs = some i → i < xs.length

theorem inner_in : InRange inner := by
  intro x xs
  induction xs with
  | nil => intro i h; cases h
  | cons y ys ih =>
    intro i h
    unfold inner at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using ih j hj

theorem outer_in : InRange outer := by
  intro x xs
  induction xs with
  | nil => intro i h; cases h
  | cons y ys ih =>
    intro i h
    unfold outer at h
    split at h
    · next j hj => cases h; simpa using ih j hj
    · split at h <;> cases h; simp

/-- What comes out always has a value, however the names are found. -/
theorem place_safe (hf : InRange find) (e : Named) :
    ∀ xs p env, e.place find xs = some p → env.length = xs.length →
      (p.value env).isSome = true := by
  induction e with
  | num n => intro xs p env h _; cases h; rfl
  | var x =>
    intro xs p env h hl
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Placed.value, hl] using hf x xs i hi
  | sub a b iha ihb =>
    intro xs p env h hl
    simp only [Named.place, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (iha _ _ _ ha hl)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (ihb _ _ _ hb hl)
    simp [Placed.value, hm, hn]
  | letE x a b iha ihb =>
    intro xs p env h hl
    simp only [Named.place, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (iha _ _ _ ha hl)
    have := ihb (x :: xs) b' (m :: env) hb (by simp [hl])
    simpa [Placed.value, hm] using this

theorem inner_right (x : String) : ∀ (env : List (String × Int)) i,
    inner x (env.map (·.1)) = some i →
      (env.map (·.2))[i]? = env.lookup x := by
  intro env
  induction env with
  | nil => intro i h; cases h
  | cons b env ih =>
    intro i h
    obtain ⟨y, n⟩ := b
    simp only [List.map_cons, inner] at h
    split at h
    · next hx => cases h; simp [List.lookup, hx]
    · next hx =>
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa [List.lookup, hx] using ih j hj

/-- If names are looked for from the inside, the value is that of what is
written. -/
theorem place_right (e : Named) :
    ∀ (env : List (String × Int)) p,
      e.place inner (env.map (·.1)) = some p →
        p.value (env.map (·.2)) = e.value env := by
  induction e with
  | num n => intro env p h; cases h; rfl
  | var x =>
    intro env p h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    exact inner_right x env i hi
  | sub a b iha ihb =>
    intro env p h
    simp only [Named.place, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp [Placed.value, Named.value, iha _ _ ha, ihb _ _ hb]
  | letE x a b iha ihb =>
    intro env p h
    simp only [Named.place, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Placed.value, Named.value, iha _ _ ha]
    cases a.value env with
    | none => rfl
    | some m => exact ihb ((x, m) :: env) b' hb

/-! ### Trying it on Lark -/

/-- The answers of the functions without parameters. -/
def answers (file : String) : IO Unit := do
  match parseThms file >>= fun f => judge f.1 with
  | .error e => IO.println e
  | .ok v => for (f, x) in LarkCheck.runWhole 1000 v do
    IO.println (f ++ "() = " ++ x)

/-- info: answer() = 6 -/
#guard_msgs in
#eval answers (include_str "programs/names.lark")

/--
info: 'Book.Verdicts.accepted_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms accepted_safe

/--
info: 'Book.Verdicts.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms covers

end Book.Verdicts
