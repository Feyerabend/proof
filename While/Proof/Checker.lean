import While.Proof.Language
import Common.Predicate

/-!
# A checker for While

A program is written with a condition on where it starts and one on where it ends. `Spec.needs`
computes what has to be true for the program to keep its promise, going backwards from the end
(Hoare logic), and `check` tries each of these conditions with `entail`.

* `check_sound`: if a checked program halts, it ends as promised.
* `check_total`: if every loop also has a measure, it does halt.
* `answered_sound`, `answered_total`: the same if `check` says no, but each of the conditions that
  it could not show (`Spec.questions`) is true.

After a loop the checker knows the invariant, that the test is false, and that variables which
the loop does not assign to are as before. The invariant need not repeat the last part.

The proof has two halves. `Safe c Q σ` says in Lean's own logic what it takes for `c` to end in
`Q` from `σ`. `Safe.reach` and `Safe.halts` show that it is enough, and `needs_safe` that it
follows from the computed conditions.
-/

namespace Proof.While
open Predicate

/-! ## What it takes for a command to end well -/

/-- What a loop must do in each round, if `σ` is the store at the start of the round. -/
def Less (dec : Option (Exp Name)) (σ σ' : Store) : Prop :=
  ∀ m ∈ dec, m.eval σ' < m.eval σ

def Safe : Com → (Store → Prop) → Store → Prop
  | .skip,             Q, σ => Q σ
  | .assign x a,       Q, σ => Q (σ.set x (a.eval σ))
  | .seq c d,          Q, σ => Safe c (Safe d Q) σ
  | .ite b c d,        Q, σ => (b.eval σ = true → Safe c Q σ) ∧ (b.eval σ = false → Safe d Q σ)
  | .loop b inv dec c, Q, σ => inv.eval σ = true ∧
      ∀ σ', Agree c.sets σ σ' → inv.eval σ' = true →
        (b.eval σ' = true → (∀ m ∈ dec, 0 ≤ m.eval σ') ∧
          Safe c (fun σ'' => inv.eval σ'' = true ∧ Less dec σ' σ'') σ') ∧
        (b.eval σ' = false → Q σ')

/-- What holds at the end may be weakened, and only stores that agree with `σ` count. -/
theorem Safe.imp : ∀ {c : Com} {Q R : Store → Prop} {σ}, Safe c Q σ →
    (∀ σ', Agree c.sets σ σ' → Q σ' → R σ') → Safe c R σ
  | .skip,        _, _, _, h, f => f _ .refl h
  | .assign _ _,  _, _, _, h, f => f _ .set h
  | .seq c d,     Q, R, _, h, f =>
    Safe.imp (c := c) (Q := Safe d Q) (R := Safe d R) h fun _ a h => Safe.imp (c := d) h fun _ a' =>
      f _ ((a.mono fun _ => List.mem_append_left _).trans (a'.mono fun _ => List.mem_append_right _))
  | .ite _ _ _,   _, _, _, h, f =>
    ⟨fun hb => (h.1 hb).imp fun _ a => f _ (a.mono fun _ => List.mem_append_left _),
     fun hb => (h.2 hb).imp fun _ a => f _ (a.mono fun _ => List.mem_append_right _)⟩
  | .loop _ _ _ _, _, _, _, h, f =>
    ⟨h.1, fun σ' a i => ⟨(h.2 σ' a i).1, fun hb => f _ a ((h.2 σ' a i).2 hb)⟩⟩

/-- One round of a loop, and then the loop again. -/
theorem Safe.again {b inv dec c Q σ} (h : Safe (.loop b inv dec c) Q σ) (hb : b.eval σ = true) :
    Safe c (fun σ' => Safe (.loop b inv dec c) Q σ' ∧ Less dec σ σ') σ :=
  ((h.2 σ .refl h.1).1 hb).2.imp fun _ a h' =>
    ⟨⟨h'.1, fun σ'' a' => h.2 σ'' (a.trans a')⟩, h'.2⟩

theorem Safe.step {s s' : State} (h : Step s s') : ∀ {Q}, Safe s.1 Q s.2 → Safe s'.1 Q s'.2 := by
  induction h with
  | assign | done => exact id
  | seq _ ih => exact ih
  | yes hb => exact fun h => h.1 hb
  | no hb => exact fun h => h.2 hb
  | again hb => exact fun h => (h.again hb).imp fun _ _ h => h.1
  | leave hb => exact fun h => (h.2 _ .refl h.1).2 hb

/-- If the program halts, `Q` holds at the end. -/
theorem Safe.reach (h : Safe c Q σ) (r : Reach (c, σ) (Com.skip, σ')) : Q σ' :=
  Reach.keeps (I := fun s : State => Safe s.1 Q s.2) (fun s h => Safe.step s h) r h

/-- Every loop has a measure. -/
def Com.total : Com → Bool
  | .skip | .assign _ _ => true
  | .seq c d            => c.total && d.total
  | .ite _ c d          => c.total && d.total
  | .loop _ _ dec c     => dec.isSome && c.total

/-- With a measure in every loop the program does halt. -/
theorem Safe.halts : ∀ {c : Com} {Q : Store → Prop} {σ}, c.total = true → Safe c Q σ →
    ∃ σ', Reach (c, σ) (Com.skip, σ') ∧ Q σ'
  | .skip,       _, σ, _, h => ⟨σ, .refl, h⟩
  | .assign _ _, _, _, _, h => ⟨_, .step Step.assign .refl, h⟩
  | .seq c d,    _, _, t, h => by
    simp only [Com.total, Bool.and_eq_true] at t
    obtain ⟨_, r, h⟩ := Safe.halts t.1 h
    obtain ⟨σ', r', h⟩ := Safe.halts t.2 h
    exact ⟨σ', (Reach.seq r d).trans (.step Step.done r'), h⟩
  | .ite b _ _,  _, σ, t, h => by
    simp only [Com.total, Bool.and_eq_true] at t
    cases hb : b.eval σ with
    | true =>
      obtain ⟨σ', r, h⟩ := Safe.halts t.1 (h.1 hb)
      exact ⟨σ', .step (Step.yes hb) r, h⟩
    | false =>
      obtain ⟨σ', r, h⟩ := Safe.halts t.2 (h.2 hb)
      exact ⟨σ', .step (Step.no hb) r, h⟩
  | .loop _ _ none _, _, _, t, _ => by simp [Com.total] at t
  | .loop b inv (some m) c, Q, σ, t, h => by
    have tc : c.total = true := by simpa [Com.total] using t
    have body := @Safe.halts c
    suffices ∀ (n : Nat) σ, (m.eval σ + 1).toNat < n → Safe (.loop b inv (some m) c) Q σ →
        ∃ σ', Reach (Com.loop b inv (some m) c, σ) (Com.skip, σ') ∧ Q σ' from
      this _ σ (Nat.lt_succ_self _) h
    intro n
    induction n with
    | zero => intro _ hn; omega
    | succ n ih =>
      intro σ hn h
      cases hb : b.eval σ with
      | false => exact ⟨σ, .step (Step.leave hb) .refl, (h.2 σ .refl h.1).2 hb⟩
      | true =>
        have pos := ((h.2 σ .refl h.1).1 hb).1 m rfl
        obtain ⟨σ₁, r, h', less⟩ := body tc (h.again hb)
        have less := less m rfl
        obtain ⟨σ', r', q⟩ := ih σ₁ (by omega) h'
        exact ⟨σ', .step (Step.again hb) ((Reach.seq r _).trans (.step Step.done r')), q⟩

/-! ## Conditions about several stores -/

/-- What a condition can be about: a variable now, at the start of the round of the loop, or in
some store that nothing else is known about. -/
inductive Ref
  | now (x : Name)
  | old (x : Name)
  | any (k : Nat) (x : Name)
  deriving DecidableEq, Repr

/-- The values, given the stores. -/
def Ref.val (o σ : Store) (τ : Nat → Store) : Ref → Int
  | now x   => σ x
  | old x   => o x
  | any k x => τ k x

/-- `goal` has to follow from `hyp`. -/
structure Need where
  /-- Which part of the program it comes from, for messages. -/
  why  : String
  hyp  : Cond Ref
  goal : Cond Ref
  deriving DecidableEq, Repr

namespace Need

def Holds (o σ : Store) (n : Need) : Prop :=
  ∀ τ, n.hyp.eval (Ref.val o σ τ) = true → n.goal.eval (Ref.val o σ τ) = true

def bind (f : Ref → Exp Ref) (n : Need) : Need := ⟨n.why, n.hyp.bind f, n.goal.bind f⟩

/-- Add something that is known. -/
def given (p : Cond Name) (n : Need) : Need := { n with hyp := .and (p.bind (.var <| .now ·)) n.hyp }

/-- Go back over an assignment. -/
def put (x : Name) (a : Exp Name) : Need → Need := bind fun
  | .now y => if y = x then a.bind (.var <| .now ·) else .var (.now y)
  | r      => .var r

/-- Go back to the start of a round. -/
def start : Need → Need := bind fun
  | .old x => .var (.now x)
  | r      => .var r

/-- Forget the values of the variables `xs`. -/
def forget (xs : List Name) : Need → Need := bind fun
  | .now x   => .var (if x ∈ xs then .any 0 x else .now x)
  | .any k x => .var (.any (k + 1) x)
  | r        => .var r

theorem holds_given {p : Cond Name} (h : Holds o σ (given p n)) (hp : p.eval σ = true) :
    Holds o σ n := fun τ hh => h τ (by
  simp only [given, Cond.eval, Cond.eval_bind, Exp.eval, Ref.val, Bool.and_eq_true]
  exact ⟨hp, hh⟩)

theorem holds_bind {f : Ref → Exp Ref} (h : Holds o σ (bind f n))
    (hf : ∀ τ, ∃ τ', ∀ r, (f r).eval (Ref.val o σ τ') = Ref.val o' σ' τ r) : Holds o' σ' n := by
  intro τ hh
  obtain ⟨τ', e⟩ := hf τ
  have := h τ'
  simp only [bind, Cond.eval_bind, funext e] at this
  exact this hh

theorem holds_put (h : Holds o σ (put x a n)) : Holds o (σ.set x (a.eval σ)) n :=
  holds_bind h fun τ => ⟨τ, fun r => by
    cases r with
    | now y =>
      by_cases e : y = x <;> simp [e, Ref.val, Store.set, Exp.eval, Exp.eval_bind]
    | _ => rfl⟩

theorem holds_start (h : Holds o σ (start n)) : Holds σ σ n :=
  holds_bind h fun τ => ⟨τ, fun r => by cases r <;> rfl⟩

theorem holds_forget (h : Holds o σ (forget xs n)) (a : Agree xs σ σ') : Holds o σ' n :=
  holds_bind h fun τ => ⟨fun | 0 => σ' | k + 1 => τ k, fun r => by
    cases r with
    | now x =>
      by_cases e : x ∈ xs
      · simp [e, Ref.val, Exp.eval]
      · simp [e, Ref.val, Exp.eval, a x e]
    | _ => rfl⟩

end Need

/-! ## The conditions for a command -/

def All (o σ : Store) (ns : List Need) : Prop := ∀ n ∈ ns, n.Holds o σ

/-- What has to hold at the end of a round. -/
def round (inv : Cond Name) (dec : Option (Exp Name)) : List Need :=
  ⟨"the loop keeps the invariant", .tt, inv.bind (.var <| .now ·)⟩ ::
    dec.toList.map fun m =>
      ⟨"the measure decreases", .tt, .lt (m.bind (.var <| .now ·)) (m.bind (.var <| .old ·))⟩

/-- What must hold before `c`, for `ns` to hold after it. -/
def Com.needs : Com → List Need → List Need
  | .skip,             ns => ns
  | .assign x a,       ns => ns.map (·.put x a)
  | .seq c d,          ns => c.needs (d.needs ns)
  | .ite b c d,        ns => (c.needs ns).map (·.given b) ++ (d.needs ns).map (·.given (.not b))
  | .loop b inv dec c, ns =>
    ⟨"the invariant holds before the loop", .tt, inv.bind (.var <| .now ·)⟩ ::
      (((c.needs (round inv dec)).map Need.start ++ dec.toList.map fun m =>
          Need.mk "the measure is not negative" .tt (.le (.lit 0) (m.bind (.var <| .now ·)))).map
        (fun n => (n.given (.and inv b)).forget c.sets) ++
      ns.map fun n => (n.given (.and inv (.not b))).forget c.sets)

theorem needs_safe : ∀ {c : Com} {ns o σ}, All o σ (c.needs ns) → Safe c (All o · ns) σ
  | .skip,       _, _, _, h => h
  | .assign _ _, _, _, _, h => fun n hn => Need.holds_put (h _ (List.mem_map_of_mem hn))
  | .seq c d,    ns, o, _, h => Safe.imp (c := c) (R := Safe d (All o · ns)) (needs_safe h)
      fun _ _ => needs_safe (c := d)
  | .ite _ _ _,  _, _, _, h =>
    ⟨fun hb => needs_safe fun _ hn => Need.holds_given
        (h _ (List.mem_append_left _ (List.mem_map_of_mem hn))) hb,
     fun hb => needs_safe fun _ hn => Need.holds_given
        (h _ (List.mem_append_right _ (List.mem_map_of_mem hn))) (by simp [Cond.eval, hb])⟩
  | .loop b inv dec c, ns, o, σ, h => by
    simp only [Com.needs, All, List.mem_cons, List.mem_append, List.mem_map,
      Option.mem_toList] at h
    refine ⟨?_, fun σ' a i => ⟨fun hb => ⟨fun m hm => ?_, ?_⟩, fun hb n hn => ?_⟩⟩
    · have := h _ (.inl rfl) (fun _ => σ) rfl
      simpa [Cond.eval_bind, Exp.eval, Ref.val] using this
    · have := Need.holds_given (Need.holds_forget
        (h _ (.inr (.inl ⟨_, .inr ⟨m, hm, rfl⟩, rfl⟩))) a) (by simp [Cond.eval, i, hb])
        (fun _ => σ) rfl
      simpa [Cond.eval, Exp.eval_bind, Exp.eval, Ref.val] using this
    · have : All σ' σ' (c.needs (round inv dec)) := fun n hn => Need.holds_start
        (Need.holds_given (Need.holds_forget
          (h _ (.inr (.inl ⟨_, .inl ⟨n, hn, rfl⟩, rfl⟩))) a) (by simp [Cond.eval, i, hb]))
      refine (needs_safe this).imp fun σ'' _ q => ⟨?_, fun m hm => ?_⟩
      · have := q _ (List.mem_cons_self ..) (fun _ => σ) rfl
        simpa [Cond.eval_bind, Exp.eval, Ref.val] using this
      · have := q _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (Option.mem_toList.2 hm))) (fun _ => σ) rfl
        simpa [Cond.eval, Exp.eval_bind, Exp.eval, Ref.val] using this
    · exact Need.holds_given (Need.holds_forget (h _ (.inr (.inr ⟨n, hn, rfl⟩))) a)
        (by simp [Cond.eval, i, hb])

/-! ## From conditions to linear arithmetic

`entail` knows nothing of products of variables. Products are therefore multiplied out, and each
product of variables that is left counts as a variable of its own. Thus `(i + 1) * b` and
`i * b + b` are the same, but nothing is known about the sign of `x * x`. -/

/-- A product of variables, in a fixed order. -/
abbrev Mono := List Ref

def Mono.val (η : Ref → Int) : Mono → Int
  | []     => 1
  | r :: m => η r * val η m

/-- Any order will do. It only makes `x * y` and `y * x` the same. -/
def Ref.before : Ref → Ref → Bool
  | .now x,   .now y   => decide (x ≤ y)
  | .now _,   _        => true
  | .old _,   .now _   => false
  | .old x,   .old y   => decide (x ≤ y)
  | .old _,   .any _ _ => true
  | .any j x, .any k y => decide (j < k) || (decide (j = k) && decide (x ≤ y))
  | .any _ _, _        => false

def Mono.insert (r : Ref) : Mono → Mono
  | []     => [r]
  | s :: m => if r.before s then r :: s :: m else s :: insert r m

def Mono.mul : Mono → Mono → Mono
  | [],     m => m
  | r :: l, m => Mono.insert r (mul l m)

theorem Mono.val_insert (η : Ref → Int) (r : Ref) : ∀ m : Mono, (insert r m).val η = η r * m.val η
  | []     => rfl
  | s :: m => by
    simp only [insert]
    split
    · rfl
    · simp only [val, val_insert η r m, Int.mul_left_comm]

theorem Mono.val_mul (η : Ref → Int) : ∀ l m : Mono, (l.mul m).val η = l.val η * m.val η
  | [],     m => by simp [mul, val]
  | r :: l, m => by simp only [mul, val, val_insert, val_mul η l m, Int.mul_assoc]

/-- The value of a term. There are no bound numbers in these. -/
abbrev value (η : Ref → Int) (t : Tm Mono) : Int := t.eval (fun _ => 0) (Mono.val η)

/-- `m * t` -/
def scale (m : Mono) : Tm Mono → Tm Mono
  | .lit n   => .mul n (.var m)
  | .var l   => .var (m.mul l)
  | .gh _    => .lit 0
  | .add s t => .add (scale m s) (scale m t)
  | .sub s t => .sub (scale m s) (scale m t)
  | .mul n t => .mul n (scale m t)

/-- `s * t` -/
def times : Tm Mono → Tm Mono → Tm Mono
  | .lit n,   t => .mul n t
  | .var m,   t => scale m t
  | .gh _,    _ => .lit 0
  | .add r s, t => .add (times r t) (times s t)
  | .sub r s, t => .sub (times r t) (times s t)
  | .mul n s, t => .mul n (times s t)

theorem scale_ok (η : Ref → Int) (m : Mono) (t : Tm Mono) :
    value η (scale m t) = m.val η * value η t := by
  induction t with
  | lit n => simp only [scale, value, Tm.eval, Int.mul_comm]
  | var l => simp only [scale, value, Tm.eval, Mono.val_mul]
  | gh k => simp [scale, value, Tm.eval]
  | add s t hs ht => simp only [value] at *; simp only [scale, Tm.eval, hs, ht, Int.mul_add]
  | sub s t hs ht => simp only [value] at *; simp only [scale, Tm.eval, hs, ht, Int.mul_sub]
  | mul n t ht => simp only [value] at *; simp only [scale, Tm.eval, ht, Int.mul_left_comm]

theorem times_ok (η : Ref → Int) (s t : Tm Mono) :
    value η (times s t) = value η s * value η t := by
  induction s with
  | lit n => rfl
  | var m => exact scale_ok η m t
  | gh k => simp [times, value, Tm.eval]
  | add r s hr hs => simp only [value] at *; simp only [times, Tm.eval, hr, hs, Int.add_mul]
  | sub r s hr hs => simp only [value] at *; simp only [times, Tm.eval, hr, hs, Int.sub_mul]
  | mul n s hs => simp only [value] at *; simp only [times, Tm.eval, hs, Int.mul_assoc]

def Exp.linear : Exp Ref → Tm Mono
  | .lit n   => .lit n
  | .var r   => .var [r]
  | .add a b => .add a.linear b.linear
  | .sub a b => .sub a.linear b.linear
  | .mul a b => times a.linear b.linear

theorem Exp.linear_ok (η : Ref → Int) (a : Exp Ref) : value η a.linear = a.eval η := by
  induction a with
  | lit n => rfl
  | var r => simp [linear, value, Tm.eval, Mono.val, eval]
  | add a b ha hb | sub a b ha hb =>
    simp only [value] at *; simp only [linear, Tm.eval, eval, ha, hb]
  | mul a b ha hb => rw [linear, times_ok, ha, hb, eval]

/-- `p` if `yes`, and otherwise its negation. -/
def Cond.linear (yes : Bool) : Cond Ref → P Mono
  | .tt      => if yes then .tt else .le (.lit 1) (.lit 0)
  | .le a b  => if yes then .le a.linear b.linear else .lt b.linear a.linear
  | .eq a b  => if yes then .eq a.linear b.linear else .ne a.linear b.linear
  | .not p   => p.linear !yes
  | .and p q => if yes then .and (p.linear yes) (q.linear yes) else .or (p.linear yes) (q.linear yes)
  | .or p q  => if yes then .or (p.linear yes) (q.linear yes) else .and (p.linear yes) (q.linear yes)

theorem Cond.linear_ok (η : Ref → Int) : ∀ (p : Cond Ref) (yes : Bool),
    (p.linear yes).holds (fun _ => 0) (Mono.val η) ↔ p.eval η = yes := by
  have e (a : Exp Ref) : a.linear.eval (fun _ => 0) (Mono.val η) = a.eval η := a.linear_ok η
  intro p
  induction p with
  | tt => intro yes; cases yes <;> simp [linear, P.holds, Tm.eval, eval]
  | le a b => intro yes; cases yes <;> simp [linear, P.holds, Tm.eval, eval, e] <;> omega
  | eq a b => intro yes; cases yes <;> simp [linear, P.holds, eval, e]
  | not p ih => intro yes; cases yes <;> simp [linear, eval, ih]
  | and p q hp hq | or p q hp hq =>
    intro yes
    cases yes <;> simp [linear, P.holds, eval, hp, hq] <;> cases p.eval η <;> simp

/-! ## The checker -/

/-- Whether `q` follows from `p` by linear arithmetic. -/
def follows (p q : Cond Ref) : Bool :=
  entail (p.linear true) (q.linear true)

theorem follows_sound {p q : Cond Ref} (h : follows p q = true)
    {η : Ref → Int} (hp : p.eval η = true) : q.eval η = true :=
  (q.linear_ok η true).1 (entail_sound h ((p.linear_ok η true).2 hp))

/-- The variables that are part of a product. -/
def factors (p : Cond Ref) : List Ref :=
  ((p.linear true).vars.filter (1 < ·.length)).flatten.eraseDups

/-- The first of the variables `rs` that has to be equal to `r` if `p` is true. -/
def first (p : Cond Ref) (rs : List Ref) (r : Ref) : Ref :=
  (rs.find? fun s => s = r || follows p (.eq (.var s) (.var r))).getD r

theorem first_ok {p : Cond Ref} {rs : List Ref} {η : Ref → Int} (hp : p.eval η = true) (r : Ref) :
    η (first p rs r) = η r := by
  unfold first
  cases h : rs.find? _ with
  | none => rfl
  | some s =>
    have := List.find?_some h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with rfl | this
    · rfl
    · exact of_decide_eq_true (follows_sound this hp)

/-- Whether the arithmetic can show that the condition is true. When a loop ends it is often
known that `i = n`, but linear arithmetic does not see that then `i * i = n * n`. In a second
attempt variables that must be equal are therefore replaced by one of them. -/
def Need.met (n : Need) : Bool :=
  follows n.hyp n.goal ||
    let rs := (factors n.hyp ++ factors n.goal).eraseDups
    let f := fun r => if r ∈ rs then .var (first n.hyp rs r) else .var r
    !rs.isEmpty && follows (n.hyp.bind f) (n.goal.bind f)

theorem Need.met_sound {n : Need} (h : n.met = true) (o σ : Store) : n.Holds o σ := by
  intro τ hh
  simp only [Need.met, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact follows_sound h hh
  · have h := follows_sound (η := Ref.val o σ τ) h
    simp only [Cond.eval_bind] at h
    generalize (factors n.hyp ++ factors n.goal).eraseDups = rs at h
    have e : (fun r => (if r ∈ rs then Exp.var (first n.hyp rs r) else .var r).eval
        (Ref.val o σ τ)) = Ref.val o σ τ := by
      funext r
      split
      · exact first_ok hh r
      · rfl
    rw [e] at h
    exact h hh

/-! ## What is left to prove by hand -/

/-- What has to be true and what has to be false for `p` to have the value `v`. -/
def Cond.parts : Bool → Cond V → List (Cond V × Bool)
  | true,  .tt      => []
  | true,  .and p q => p.parts true ++ q.parts true
  | false, .or p q  => p.parts false ++ q.parts false
  | v,     .not p   => p.parts !v
  | v,     p        => [(p, v)]

theorem Cond.parts_ok {η : V → Int} : ∀ (v : Bool) (p : Cond V),
    (∀ q ∈ p.parts v, q.1.eval η = q.2) ↔ p.eval η = v
  | true,  .tt      => by simp [parts, eval]
  | true,  .and p q => by
    simp [parts, eval, List.mem_append, or_imp, forall_and, ← parts_ok true p, ← parts_ok true q]
  | false, .or p q  => by
    simp [parts, eval, List.mem_append, or_imp, forall_and, ← parts_ok false p, ← parts_ok false q]
  | true,  .not p   => by simp [parts, eval, ← parts_ok false p]
  | false, .not p   => by simp [parts, eval, ← parts_ok true p]
  | false, .tt | false, .and _ _ | true, .or _ _
  | true,  .le _ _ | false, .le _ _ | true, .eq _ _ | false, .eq _ _ => by simp [parts]

/-- One thing to prove: if the conditions in `known` have these values, then `goal` has its value. -/
structure Question where
  why   : String
  known : List (Cond Ref × Bool)
  goal  : Cond Ref × Bool
  deriving DecidableEq, Repr

def Question.Holds (q : Question) : Prop :=
  ∀ η, (∀ p ∈ q.known, p.1.eval η = p.2) → q.goal.1.eval η = q.goal.2

/-- The parts of the goal that the arithmetic does not show either when they are taken one at a time. -/
def Need.questions (n : Need) : List Question :=
  ((n.goal.parts true).filter fun g => !met ⟨n.why, n.hyp, if g.2 then g.1 else .not g.1⟩).map
    (⟨n.why, (n.hyp.parts true).eraseDups, ·⟩)

theorem Need.questions_ok {n : Need} (h : ∀ q ∈ n.questions, q.Holds) (o σ : Store) :
    n.Holds o σ := by
  intro τ hh
  refine (Cond.parts_ok true n.goal).1 fun g hg => ?_
  cases m : met ⟨n.why, n.hyp, if g.2 then g.1 else .not g.1⟩ with
  | true =>
    have := met_sound m o σ τ hh
    obtain ⟨g, v⟩ := g
    cases v <;> simpa [Cond.eval] using this
  | false =>
    refine h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hg, by simp [m]⟩)) _ fun p hp => ?_
    exact (Cond.parts_ok true n.hyp).2 hh p (List.mem_eraseDups.1 hp)

/-- A program with what it may assume and what it promises. -/
structure Spec where
  pre  : Cond Name
  body : Com
  post : Cond Name
  deriving DecidableEq, Repr

namespace Spec

/-- Everything that has to be true. -/
def needs (p : Spec) : List Need :=
  (p.body.needs [⟨"the promise holds at the end", .tt, p.post.bind (.var <| .now ·)⟩]).map
    (·.given p.pre)

/-- What the arithmetic could not show. -/
def left (p : Spec) : List Need := p.needs.filter (!·.met)

def check (p : Spec) : Bool := p.left.isEmpty

/-- It is enough that what is left is true, however that was found out. -/
theorem left_safe {p : Spec} (h : ∀ n ∈ p.left, ∀ o σ, n.Holds o σ) (hp : p.pre.eval σ = true) :
    Safe p.body (fun σ' => p.post.eval σ' = true) σ := by
  have all : ∀ n ∈ p.needs, ∀ o σ, n.Holds o σ := fun n hn o σ => by
    cases m : n.met with
    | true => exact n.met_sound m o σ
    | false => exact h n (List.mem_filter.2 ⟨hn, by simp [m]⟩) o σ
  have : All σ σ (p.body.needs [⟨_, .tt, p.post.bind (.var <| .now ·)⟩]) := fun n hn =>
    Need.holds_given (all _ (List.mem_map_of_mem hn) σ σ) hp
  refine (needs_safe this).imp fun σ' _ q => ?_
  have := q _ (List.mem_cons_self ..) (fun _ => σ) rfl
  simpa [Cond.eval_bind, Exp.eval, Ref.val] using this

/-- What is left, as questions. If there are none the program is checked. -/
def questions (p : Spec) : List Question := p.left.flatMap (·.questions)

theorem answered_safe {p : Spec} (h : ∀ q ∈ p.questions, q.Holds) (hp : p.pre.eval σ = true) :
    Safe p.body (fun σ' => p.post.eval σ' = true) σ :=
  left_safe (fun _ hn => Need.questions_ok fun q hq => h q (List.mem_flatMap.2 ⟨_, hn, hq⟩)) hp

theorem check_questions {p : Spec} (h : p.check = true) : ∀ q ∈ p.questions, q.Holds := by
  simp [questions, List.isEmpty_iff.1 h]

end Spec

/-- If the answer to every question is yes, however that was found out, and the program halts, it
ends as promised. -/
theorem answered_sound {p : Spec} (h : ∀ q ∈ p.questions, q.Holds) (hp : p.pre.eval σ = true)
    (e : Ev (p.body, σ) (c, σ')) : p.post.eval σ' = true := by
  obtain ⟨rfl, r⟩ := e
  exact (Spec.answered_safe h hp).reach r

/-- If every loop has a measure as well, the program halts and ends as promised. -/
theorem answered_total {p : Spec} (h : ∀ q ∈ p.questions, q.Holds)
    (t : p.body.total = true)
    (hp : p.pre.eval σ = true) :
    ∃ σ', Ev (p.body, σ) (Com.skip, σ') ∧ p.post.eval σ' = true := by
  obtain ⟨σ', r, q⟩ := (Spec.answered_safe h hp).halts t
  exact ⟨σ', ⟨rfl, r⟩, q⟩

/-- If a checked program halts, it ends as promised. -/
theorem check_sound {p : Spec} (h : p.check = true)
    (hp : p.pre.eval σ = true)
    (e : Ev (p.body, σ) (c, σ')) : p.post.eval σ' = true :=
  answered_sound (Spec.check_questions h) hp e

/-- If every loop has a measure as well, the program halts and ends as promised. -/
theorem check_total {p : Spec} (h : p.check = true)
    (t : p.body.total = true)
    (hp : p.pre.eval σ = true) :
    ∃ σ', Ev (p.body, σ) (Com.skip, σ') ∧ p.post.eval σ' = true :=
  answered_total (Spec.check_questions h) t hp

end Proof.While
