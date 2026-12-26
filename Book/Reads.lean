import Book.Sums
import Book.Loops
import While.Check.GrammarProof
import While.Proof.Compile

/-!
# From text to tree

The code of chapter 7 of the book: a grammar for sums that says too little, a
better one, a reader for it, and the proof that the reader gives exactly what
the grammar allows. Then some texts for the reader of While, whose rules and
proof are in `While/Check/`.
-/

open Proof

namespace Book.Reads

open Book.Sums (Exp)

/-! ## A grammar -/

inductive Tok where
  | num (n : Int)
  | plus
  | left
  | right
  deriving DecidableEq

/-- `Loose u a`: the tokens `u` are a way of writing the sum `a`. -/
inductive Loose : List Tok → Exp → Prop
  | num : Loose [.num n] (.num n)
  | add : Loose u a → Loose v b → Loose (u ++ .plus :: v) (.add a b)
  | group : Loose u a → Loose (.left :: (u ++ [.right])) a

/-- `1 + 2 + 3` -/
def three : List Tok := [.num 1, .plus, .num 2, .plus, .num 3]

theorem two_ways :
    Loose three (.add (.add (.num 1) (.num 2)) (.num 3)) ∧
      Loose three (.add (.num 1) (.add (.num 2) (.num 3))) :=
  ⟨.add (u := [.num 1, .plus, .num 2]) (.add (u := [_]) .num .num) .num,
    .add (u := [_]) .num (.add (u := [_]) .num .num)⟩

mutual
/-- A number, or a sum in parentheses. -/
inductive Part : List Tok → Exp → Prop
  | num : Part [.num n] (.num n)
  | group : Sum u a → Part (.left :: (u ++ [.right])) a
/-- Parts with `+` between them, grouped to the left. -/
inductive Sum : List Tok → Exp → Prop
  | one : Part u a → Sum u a
  | add : Sum u a → Part v b → Sum (u ++ .plus :: v) (.add a b)
end

/-! ## A reader -/

mutual
/-- Reads one part. -/
def part : Nat → List Tok → Option (Exp × List Tok)
  | _ + 1, .num k :: ts => some (.num k, ts)
  | n + 1, .left :: ts =>
    match part n ts with
    | some (a, ts) =>
      match more n a ts with
      | some (b, .right :: ts) => some (b, ts)
      | _ => none
    | none => none
  | _, _ => none
/-- Has read `a`, and goes on as long as there is a `+`. -/
def more : Nat → Exp → List Tok → Option (Exp × List Tok)
  | n + 1, a, .plus :: ts =>
    match part n ts with
    | some (b, ts) => more n (.add a b) ts
    | none => none
  | 0, _, .plus :: _ => none
  | _, a, ts => some (a, ts)
end

def sum (n : Nat) (ts : List Tok) : Option (Exp × List Tok) :=
  match part n ts with
  | some (a, ts) => more n a ts
  | none => none

/-- Reads a sum that is to take up all the tokens. -/
def read (ts : List Tok) : Option Exp :=
  match sum ts.length ts with
  | some (a, []) => some a
  | _ => none

/-- The sum with parentheses round every addition. -/
def full : Exp → String
  | .num n => toString n
  | .add a b => s!"({full a} + {full b})"

/-- info: some "((1 + 2) + 3)" -/
#guard_msgs in
#eval (read three).map full

/-- `1 + (2 + 3)` -/
def grouped : List Tok :=
  [.num 1, .plus, .left, .num 2, .plus, .num 3, .right]

/-- info: some "(1 + (2 + 3))" -/
#guard_msgs in
#eval (read grouped).map full

/-- info: none -/
#guard_msgs in
#eval (read [.num 1, .plus]).map full

/-! ## What it reads is allowed -/

theorem sound (n : Nat) :
    (∀ ts a r, part n ts = some (a, r) →
      ∃ u, ts = u ++ r ∧ Part u a) ∧
    (∀ ts a b r u, more n a ts = some (b, r) → Sum u a →
      ∃ v, ts = v ++ r ∧ Sum (u ++ v) b) := by
  induction n with
  | zero =>
    constructor
    · intro ts a r h
      simp [part] at h
    · intro ts a b r u h have_a
      unfold more at h
      split at h
      · contradiction
      · cases h
      · cases h
        exact ⟨[], rfl, by simpa using have_a⟩
  | succ n ih =>
    obtain ⟨ihp, ihm⟩ := ih
    constructor
    · intro ts a r h
      unfold part at h
      split at h
      · cases h
        exact ⟨[_], rfl, .num⟩
      · cases ‹n + 1 = _›
        split at h
        · next e =>
          split at h <;> cases h
          next e' =>
          obtain ⟨u, rfl, hu⟩ := ihp _ _ _ e
          obtain ⟨v, rfl, hv⟩ := ihm _ _ _ _ _ e' (.one hu)
          exact ⟨.left :: ((u ++ v) ++ [.right]), by simp, .group hv⟩
        · cases h
      · cases h
    · intro ts a b r u h have_a
      unfold more at h
      split at h
      · cases ‹n + 1 = _›
        split at h
        · next e =>
          obtain ⟨v, rfl, hv⟩ := ihp _ _ _ e
          obtain ⟨w, rfl, hw⟩ := ihm _ _ _ _ _ h (.add have_a hv)
          exact ⟨.plus :: (v ++ w), by simp, by simpa using hw⟩
        · cases h
      · cases h
      · cases h
        exact ⟨[], rfl, by simpa using have_a⟩

theorem read_sound (h : read ts = some a) : Sum ts a := by
  unfold read sum at h
  split at h <;> cases h
  next e =>
  split at e
  · next e' =>
    obtain ⟨u, same, hu⟩ := (sound _).1 _ _ _ e'
    obtain ⟨v, rfl, hv⟩ := (sound _).2 _ _ _ _ _ e (.one hu)
    rw [same]
    simpa using hv
  · cases e

/-! ## What is allowed is read -/

/-- With nothing more to add, `more` gives back what it has. -/
theorem more_stop (h : r.head? ≠ some .plus) :
    more n a r = some (a, r) := by
  unfold more
  split <;> simp_all

mutual
theorem part_reads (h : Part u a) (n : Nat) (r : List Tok)
    (enough : (u ++ r).length ≤ n) : part n (u ++ r) = some (a, r) := by
  match h, n with
  | .num, 0 => simp at enough
  | .num, n + 1 => simp [part]
  | .group _, 0 => simp at enough
  | .group (u := u) hu, n + 1 =>
    obtain ⟨m, _, e⟩ := sum_reads hu n (.right :: r)
      (by simp at enough ⊢; omega)
    rw [more_stop (by simp)] at e
    unfold sum at e
    simp only [List.cons_append, List.append_assoc, List.nil_append,
      part]
    split at e
    · simp [e]
    · cases e
theorem sum_reads (h : Sum u a) (n : Nat) (r : List Tok)
    (enough : (u ++ r).length ≤ n) :
    ∃ m, r.length ≤ m ∧ sum n (u ++ r) = more m a r := by
  match h with
  | .one hu =>
    refine ⟨n, by simp at enough; omega, ?_⟩
    simp [sum, part_reads hu n r enough]
  | .add (u := u) (v := v) hu hv =>
    obtain ⟨m, left, e⟩ := sum_reads hu n (.plus :: (v ++ r))
      (by simpa using enough)
    match m with
    | 0 => simp at left
    | m + 1 =>
      refine ⟨m, by simp at left; omega, ?_⟩
      simp only [List.append_assoc, List.cons_append, e, more]
      simp [part_reads hv m r (by simpa using left)]
end

theorem read_complete (h : Sum ts a) : read ts = some a := by
  obtain ⟨m, _, e⟩ := sum_reads h ts.length [] (by simp)
  rw [more_stop (by simp), List.append_nil] at e
  simp [read, e]

theorem read_iff : read ts = some a ↔ Sum ts a :=
  ⟨read_sound, read_complete⟩

theorem one_way (h : Sum ts a) (h' : Sum ts b) : a = b := by
  rw [← read_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

/-! ## Words and signs in While -/

open Proof.While (Name Store Spec Com)
open Proof.While.Read (Tok.word Tok.num Tok.sym)

/-- The tokens of a text. -/
def tokens (text : String) : Except String (List String) :=
  (While.Read.tokens text.length 1 text.toList).map fun ts =>
    ts.map fun
      | (.word s, _) => s
      | (.num n, _) => toString n
      | (.sym s, _) => s

/-- info: Except.ok ["whiles", "<=", "10"] -/
#guard_msgs in
#eval tokens "whiles<=10 -- a comment"

/-- info: Except.ok ["while", "s", "<", "=", "10"] -/
#guard_msgs in
#eval tokens "while s< =10"

/-! ## How While is read -/

def fullExp : While.Exp Name → String
  | .lit n => toString n
  | .var x => x
  | .add a b => s!"({fullExp a} + {fullExp b})"
  | .sub a b => s!"({fullExp a} - {fullExp b})"
  | .mul a b => s!"({fullExp a} * {fullExp b})"

/-- The number that an assignment to `x` gives it, with all parentheses. -/
def reads (text : String) : Except String String := do
  match (← While.Read.file ("x := " ++ text)).body with
  | .assign _ a => return fullExp a
  | _ => throw "not only an assignment"

/-- info: Except.ok "((10 - 3) - 2)" -/
#guard_msgs in
#eval reads "10 - 3 - 2"

/-- info: Except.ok "(a + (b * c))" -/
#guard_msgs in
#eval reads "a + b * c"

/-- info: Except.error "line 1: expected a number, but found a condition" -/
#guard_msgs in
#eval reads "y < 2"

/-! ## The whole way -/

/-- If a text is read and accepted, the text is a way of writing the program,
and its code halts and keeps the promise. -/
theorem whole {text : String} {p : Spec} {σ : Store}
    (read : While.Read.file text = .ok p)
    (yes : p.check = true) (measured : p.body.total = true)
    (start : p.pre.eval σ = true) :
    (∃ ts, While.Read.Grammar.Text text.toList ts ∧
      While.Read.Grammar.Program ts p) ∧
    ∃ σ', Ev (p.body.start σ) (p.body.stop σ') ∧
      p.post.eval σ' = true := by
  obtain ⟨σ', run, promise⟩ := While.check_total yes measured start
  exact ⟨While.Read.Grammar.file_iff.1 read,
    σ', While.compile_iff.1 run, promise⟩

end Book.Reads
