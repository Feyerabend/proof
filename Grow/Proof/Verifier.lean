import Grow.Proof.Machine
import Std.Data.HashMap.Lemmas

/-!
# The verifier of *Growing a Machine*

The verifier looks at a program before it runs, and keeps count of how many values the current call
has on the stack at every instruction. A program that it accepts can run without most of the checks.
This is `verify()` in `ch21-verify/vm.c`, for instructions 0 to 31: the same order of work and the same
answers, so it also refuses a program for the same reason at the same address. It refuses every program
that comes to a `calli`, since the address that is called is not known beforehand.

* `verified_safe`: an accepted program never fails a check that the verifier has made. The traps that
  are left depend on values, or on how deep the calls go: `Why.early` says which are which.
* `verified_total`: without the checks, the machine still always has a next step until it stops. It
  never reads or writes outside the stack, the code, the frames, the memory or the blocks.
* `verified_same`: without the checks, the machine does the same as with them, step by step.
-/

namespace Proof.Grow
open Std

/-! ## The verifier -/

/-- How many words follow the code of the instruction. -/
def Op.operands : Op → Nat
  | push | jmp | jz | load | store | calli => 1
  | call => 2
  | _ => 0

/-- How many values the instruction takes from the stack. For `call` and `calli` this is not used. -/
def Op.takes : Op → Nat
  | add | sub | mul | div | mod | and | or | xor | lt | eq | swap | over | storem | getf => 2
  | print | emit | jz | dup | drop | store | ret | loadm | new | len => 1
  | rot | setf => 3
  | halt | push | jmp | load | call | calli => 0

/-- How many values it leaves there. -/
def Op.leaves : Op → Nat
  | push | add | sub | mul | div | mod | and | or | xor | lt | eq | load | loadm | new | getf | len => 1
  | dup | swap => 2
  | over | rot => 3
  | halt | print | emit | jmp | jz | drop | store | storem | setf | call | calli | ret => 0

/-- Where a program can go from an instruction. -/
structure Flow where
  /-- Addresses in the same function, with the number of values there. -/
  next : List (Nat × Nat)
  /-- The function that is called, and with how many arguments. -/
  call : Option (Nat × Nat) := none

/-- What the instruction at `pc` does to a call that has `d` values and belongs to the function at
`fn`. The code of the program outside functions has `fn` 0. -/
def flow (code : Array Int) (pc d fn : Nat) : Except String Flow :=
  match Op.ofCode (code.getD pc (-1)) with
  | none => .error "an unknown instruction"
  | some op =>
    let next := pc + 1 + op.operands
    let a := code.getD (pc + 1) 0
    let b := code.getD (pc + 2) 0
    let after := d - op.takes + op.leaves
    if next > code.size then .error "an instruction without all its operands"
    else if op = .calli then .error "CALLI, whose target is not known before running"
    else if (op = .jmp ∨ op = .jz ∨ op = .call) ∧ ¬(0 ≤ a ∧ a.toNat < code.size) then
      .error "a jump outside the program"
    else if op = .call then
      if b < 0 then .error "a call with a negative number of arguments"
      else if b > d then .error "a call with more arguments than the frame holds"
      else .ok { next := [(next, d - b.toNat + 1)], call := some (a.toNat, b.toNat) }
    else if op = .ret ∧ fn = 0 then .error "RET outside a function"
    else if op = .load ∧ ¬(0 ≤ a ∧ a < d) then .error "LOAD of a local the frame does not have"
    else if d < op.takes then .error "a pop from a frame with too few values"
    else if op = .store ∧ ¬(0 ≤ a ∧ a + 1 < d) then .error "STORE to a local the frame does not have"
    else if after > limit then .error "more values than the stack has room for"
    else .ok <| match op with
      | .halt | .ret => { next := [] }
      | .jmp => { next := [(a.toNat, after)] }
      | .jz => { next := [(next, after), (a.toNat, after)] }
      | _ => { next := [(next, after)] }

/-- The addresses where an instruction begins when the program is read from the start. -/
def begins (code : Array Int) : HashMap Nat Unit := go code.size 0 {}
where
  go : Nat → Nat → HashMap Nat Unit → HashMap Nat Unit
  | 0, _, h => h
  | k + 1, a, h =>
    if a < code.size then
      go k (a + 1 + ((Op.ofCode (code.getD a (-1))).map Op.operands).getD 0) (h.insert a ())
    else h

/-- What is known about the program. -/
structure Table where
  /-- The number of values, and the function, at each address that has been visited. -/
  seen : HashMap Nat (Nat × Nat) := {}
  /-- The number of arguments of each function. -/
  args : HashMap Nat Nat := {}

/-- An address to visit, the number of values there and the function. -/
abbrev Work := List (Nat × Nat × Nat)

def visit (code : Array Int) (starts : HashMap Nat Unit) (t : Table)
    (pc d fn : Nat) (work : Work) : Except String (Table × Work) :=
  if pc ≥ code.size then .error "the program can run off its end"
  else if ¬pc ∈ starts then
    .error "a jump into the middle of an instruction"
  else match t.seen[pc]? with
    | some (d', fn') =>
      if d' ≠ d then
        .error "paths meet with different numbers of values"
      else if fn' ≠ fn then .error "code shared by two functions"
      else .ok (t, work)
    | none => match flow code pc d fn with
      | .error why => .error why
      | .ok fl =>
        let seen := t.seen.insert pc (d, fn)
        let work' := fl.next.map fun (p, d') => (p, d', fn)
        match fl.call with
        | none => .ok ({ t with seen }, work' ++ work)
        | some (f, k) => match t.args[f]? with
          | some k' =>
            if k' ≠ k then
              .error
                "a function called with different numbers of arguments"
            else .ok ({ t with seen }, work' ++ work)
          | none =>
            .ok ({ seen, args := t.args.insert f k },
              work' ++ (f, k, f) :: work)

/-- How many addresses have not been visited. -/
def Table.left (code : Array Int) (t : Table) : Nat :=
  (List.range code.size).countP fun a => !t.seen.contains a

theorem flow_next {code : Array Int} (h : flow code pc d fn = .ok fl) :
    fl.next.length + (if fl.call.isSome then 1 else 0) ≤ 2 := by
  unfold flow at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals simp

theorem countP_less {p q : α → Bool} (h : ∀ a, p a → q a) (hq : q a) (hp : p a = false) :
    ∀ {l : List α}, a ∈ l → l.countP p < l.countP q
  | b :: l, hl => by
    have hle := List.countP_mono_left (l := l) fun a _ => h a
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hl with rfl | hl
    · simp only [hq, hp]; simp; omega
    · have := countP_less h hq hp hl
      have := h b
      split <;> split <;> simp_all <;> omega

theorem left_insert {code : Array Int} {t : Table} (h1 : pc < code.size) (h2 : t.seen[pc]? = none) :
    Table.left code { seen := t.seen.insert pc v, args } < t.left code := by
  have h2 : pc ∉ t.seen := by simpa using h2
  refine countP_less (a := pc) (fun a => ?_) ?_ ?_ (List.mem_range.mpr h1)
  · simp [HashMap.contains_insert]
  · simpa using h2
  · simp

/-- Every visit that is made leaves less to do. -/
theorem visit_less
    (h : visit code starts t pc d fn work = .ok (t', work')) :
    work'.length + 2 * t'.left code < work.length + 1 + 2 * t.left code := by
  unfold visit at h
  split at h; · cases h
  next h1 =>
  split at h; · cases h
  split at h
  · split at h; · cases h
    split at h <;> cases h
    omega
  · next h2 =>
    have hl {v a} := left_insert (v := v) (args := a) (Nat.lt_of_not_le h1) h2
    split at h; · cases h
    next fl hf =>
    have hn := flow_next hf
    dsimp only at h
    split at h
    · next hc =>
      cases h
      have := @hl (d, fn) t.args
      simp [hc] at hn ⊢; omega
    · next f k hc =>
      split at h
      · split at h <;> cases h
        have := @hl (d, fn) t.args
        simp [hc] at hn ⊢; omega
      · cases h
        have := @hl (d, fn) (t.args.insert f k)
        simp [hc] at hn ⊢; omega

/-- Visits everything there is to visit. -/
def follow (code : Array Int) (starts : HashMap Nat Unit) (t : Table) : Work → Except (Nat × String) Table
  | [] => .ok t
  | (pc, d, fn) :: work => match _h : visit code starts t pc d fn work with
    | .error why => .error (pc, why)
    | .ok (t', work') => follow code starts t' work'
termination_by work => work.length + 2 * t.left code
decreasing_by exact visit_less _h

/-- Either why the program is refused, and where, or what is known about it. -/
def verify (code : Array Int) : Except (Nat × String) Table :=
  follow code (begins code) { args := HashMap.emptyWithCapacity.insert 0 0 } [(0, 0, 0)]

/-! ## What the verifier has found out -/

/-- Everything that can follow a visited address is visited too, or is waiting to be. -/
structure Table.Closed (code : Array Int) (t : Table) (work : Work) :
    Prop where
  next : t.seen[pc]? = some (d, fn) →
    ∃ fl, flow code pc d fn = .ok fl ∧
    (∀ p d', (p, d') ∈ fl.next →
      t.seen[p]? = some (d', fn) ∨ (p, d', fn) ∈ work) ∧
    ∀ f k, fl.call = some (f, k) → t.args[f]? = some k
  args : t.args[f]? = some k →
    t.seen[f]? = some (k, f) ∨ (f, k, f) ∈ work
  start : t.args[0]? = some 0

theorem visit_closed {code : Array Int} {t : Table} (c : t.Closed code ((pc, d, fn) :: work))
    (h : visit code starts t pc d fn work = .ok (t', work')) : t'.Closed code work' := by
  unfold visit at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · next d' fn' h2 =>
    split at h; · cases h
    split at h <;> cases h
    obtain rfl : d' = d := by simp_all
    obtain rfl : fn' = fn := by simp_all
    refine ⟨fun h => ?_, fun h => ?_, c.start⟩
    · obtain ⟨fl, h3, h4, h5⟩ := c.next h
      refine ⟨fl, h3, fun p d' hp => ?_, h5⟩
      rcases h4 p d' hp with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl h2
        · exact .inr h
    · rcases c.args h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl h2
        · exact .inr h
  · next h2 =>
    split at h; · cases h
    next fl hf =>
    dsimp only at h
    /- What was visited or waiting before still is. -/
    have old {p e g} (h : t.seen[p]? = some (e, g) ∨ (p, e, g) ∈ (pc, d, fn) :: work) :
        (t.seen.insert pc (d, fn))[p]? = some (e, g) ∨ (p, e, g) ∈ work := by
      by_cases hp : pc = p
      · subst hp
        rcases h with h | h
        · simp_all
        · rcases List.mem_cons.mp h with h | h
          · cases h; simp
          · exact .inr h
      · rcases h with h | h
        · left; simpa [HashMap.getElem?_insert, hp] using h
        · rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd rfl hp
          · exact .inr h
    have step {args' : HashMap Nat Nat} {work'' : Work} (hw : ∀ x ∈ work, x ∈ work'')
        (ha : ∀ f k : Nat, t.args[f]? = some k → args'[f]? = some k)
        (hn : ∀ p d', (p, d') ∈ fl.next → (p, d', fn) ∈ work'')
        (hc : ∀ f k : Nat, fl.call = some (f, k) → args'[f]? = some k)
        (hb : ∀ f k : Nat, args'[f]? = some k → t.args[f]? = some k ∨ (f, k, f) ∈ work'') :
        Table.Closed code { seen := t.seen.insert pc (d, fn), args := args' } work'' := by
      refine ⟨fun {p e g} h => ?_, fun {f k} h => ?_, ha _ _ c.start⟩
      · by_cases hp : pc = p
        · subst hp
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fl, hf, fun p d' hp => .inr (hn p d' hp), hc⟩
        · simp only [HashMap.getElem?_insert, beq_iff_eq, hp, ite_false] at h
          obtain ⟨fl', h3, h4, h5⟩ := c.next h
          exact ⟨fl', h3, fun p d' hp => (old (h4 p d' hp)).imp id (hw _), fun f k h => ha _ _ (h5 f k h)⟩
      · rcases hb f k h with h | h
        · exact (old (c.args h)).imp id (hw _)
        · exact .inr h
    have mem {p d'} (h : (p, d') ∈ fl.next) :
        (p, d', fn) ∈ fl.next.map fun (p, d') => (p, d', fn) := List.mem_map.mpr ⟨_, h, rfl⟩
    split at h
    · next hc =>
      cases h
      exact step (fun _ => List.mem_append_right _) (fun _ _ => id)
        (fun _ _ h => List.mem_append_left _ (mem h)) (by simp [hc]) (fun _ _ => .inl)
    · next f k hc =>
      split at h
      · next k' hk =>
        split at h <;> cases h
        obtain rfl : k' = k := by simp_all
        exact step (fun _ => List.mem_append_right _) (fun _ _ => id)
          (fun _ _ h => List.mem_append_left _ (mem h)) (by simp_all) (fun _ _ => .inl)
      · next hk =>
        cases h
        refine step (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) ?_
          (fun _ _ h => List.mem_append_left _ (mem h)) ?_ ?_
        · intro g j h
          have : f ≠ g := by rintro rfl; simp_all
          simpa [HashMap.getElem?_insert, this] using h
        · intro g j h
          simp_all
        · intro g j h
          by_cases hg : f = g
          · subst hg; simp at h; subst h; simp
          · left; simpa [HashMap.getElem?_insert, hg] using h

theorem follow_closed {code : Array Int} {t : Table} (c : t.Closed code work)
    (h : follow code starts t work = .ok t') : t'.Closed code [] := by
  fun_induction follow code starts t work with
  | case1 => cases h; exact c
  | case2 => cases h
  | case3 t pc d fn work t1 work1 hv ih => exact ih (visit_closed c hv) h

theorem verify_closed {code : Array Int} (h : verify code = .ok t) : t.Closed code [] := by
  refine follow_closed ⟨?_, ?_, ?_⟩ h
  · simp
  · intro f k h
    simp only [HashMap.getElem?_insert] at h
    split at h <;> simp_all
  · simp

/-! ## An accepted program is safe -/

/-- What `flow` has made sure of. -/
theorem flow_ok {code : Array Int} (h : flow code pc d fn = .ok fl) :
    ∃ op, Op.ofCode (code.getD pc (-1)) = some op ∧ pc + 1 + op.operands ≤ code.size ∧ op ≠ .calli ∧
      ((op = .jmp ∨ op = .jz ∨ op = .call) →
        0 ≤ code.getD (pc + 1) 0 ∧ (code.getD (pc + 1) 0).toNat < code.size) ∧
      (op = .call → 0 ≤ code.getD (pc + 2) 0 ∧ code.getD (pc + 2) 0 ≤ d ∧
        fl = ⟨[(pc + 3, d - (code.getD (pc + 2) 0).toNat + 1)],
          some ((code.getD (pc + 1) 0).toNat, (code.getD (pc + 2) 0).toNat)⟩) ∧
      (op ≠ .call → op.takes ≤ d ∧ (op = .ret → fn ≠ 0) ∧
        (op = .load → 0 ≤ code.getD (pc + 1) 0 ∧ code.getD (pc + 1) 0 < d) ∧
        (op = .store → 0 ≤ code.getD (pc + 1) 0 ∧ code.getD (pc + 1) 0 + 1 < d) ∧
        ((op = .jmp ∨ op = .jz) → ((code.getD (pc + 1) 0).toNat, d - op.takes + op.leaves) ∈ fl.next) ∧
        (op ≠ .jmp → op ≠ .halt → op ≠ .ret →
          (pc + 1 + op.operands, d - op.takes + op.leaves) ∈ fl.next)) := by
  unfold flow at h
  dsimp only at h
  split at h
  · cases h
  · next op ho =>
    refine ⟨op, ho, ?_⟩
    repeat' split at h
    all_goals cases h
    all_goals simp_all [Op.operands]
    all_goals omega

/-- The calls that are being made: every return address has been visited, with room for the values
that the caller had left and for the one that is returned. -/
inductive Frames (t : Table) : Nat → Nat → List (Nat × Nat) → Prop
  | nil : Frames t 0 0 []
  | cons : t.seen[r]? = some (d, fn) → f + d = fp + 1 →
      Frames t fn f fs → Frames t g fp ((r, f) :: fs)

/-- The machine is where the verifier has been, with as many values as it counted. -/
def Sound (t : Table) (m : Mem) : Prop :=
  ∃ d fn, t.seen[m.pc]? = some (d, fn) ∧
    m.stack.length = m.fp + d ∧ Frames t fn m.fp m.frames

/-- The traps that the verifier rules out. -/
def Why.early : Why → Bool
  | runOff | unknown | operand | jump | underflow | noLocal | args
  | noCall => true
  | overflow | frames | zero | notNumber | notReference | noAddress
  | notCharacter | badSize | noRoom | bounds | notCoroutine | notReady
  | nested | noCoroutine | badSlice => false

/-- How an accepted program may stop, as far as the verifier knows. That it is never `undefined`
follows from `cycle_fits`. -/
def Allowed : Stop → Prop
  | .trap w => w.early = false
  | _ => True

theorem cycle_sound {code : Array Int} {t : Table} (c : t.Closed code []) (h : Sound t m) :
    Ends Allowed (cycle code room true) m fun _ m' => Sound t m' := by
  obtain ⟨d, fn, hs, hl, hfr⟩ := h
  obtain ⟨fl, hf, hn, hc⟩ := c.next hs
  obtain ⟨op, ho, hsize, hci, hjump, hcall, hop⟩ := flow_ok hf
  simp only [List.not_mem_nil, or_false] at hn
  have hargs {f k : Nat} (h : t.args[f]? = some k) : t.seen[f]? = some (k, f) := by simpa using c.args h
  have h0 : code[m.pc]? = some (code.getD m.pc (-1)) := by
    simp [Array.getD_eq_getD_getElem?, show m.pc < code.size by omega]
  have h1 (h : m.pc + 1 < code.size) : code[m.pc + 1]? = some (code.getD (m.pc + 1) 0) := by
    simp [Array.getD_eq_getD_getElem?, h]
  have h2 (h : m.pc + 2 < code.size) : code[m.pc + 2]? = some (code.getD (m.pc + 2) 0) := by
    simp [Array.getD_eq_getD_getElem?, h]
  generalize code.getD m.pc (-1) = z at *
  generalize code.getD (m.pc + 1) 0 = a at *
  generalize code.getD (m.pc + 2) 0 = b at *
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  dsimp only at *
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word, h0]
  refine ⟨by omega, fun _ => ⟨fun z hz => ?_, by simp⟩⟩
  cases hz
  simp only [ho]
  /- Going on in the same call. -/
  have on {p d' st' out' mem' heap' made'} (h : (p, d') ∈ fl.next) (hl' : st'.length = fp + d') :
      Sound t ⟨p, st', fp, fr, out', mem', heap', made'⟩ := ⟨d', fn, hn _ _ h, hl', hfr⟩
  cases op
  case halt => trivial
  case calli => exact absurd rfl hci
  case ret =>
    simp only [Op.takes, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hop
    cases hfr with
    | nil => exact absurd rfl hop.2.1
    | cons hr he hfr' =>
      simp only [Op.exec, ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
      refine ⟨fun v s hv hs => ⟨fun h' => absurd h' (Nat.not_lt.mpr hs), fun _ => ⟨fun _ => ?_, fun _ => rfl⟩⟩,
        fun h => by omega⟩
      subst hv
      refine ⟨_, _, hr, ?_, hfr'⟩
      dsimp only at hs ⊢
      simp only [List.length_cons, List.length_drop] at *
      omega
  case call =>
    simp only [Op.operands] at hsize
    obtain ⟨hb, hbd, rfl⟩ := hcall rfl
    have ha := hjump (.inr (.inr rfl))
    have ht := hargs (hc _ _ rfl)
    have hr := hn _ _ (List.mem_singleton.mpr rfl)
    simp only [Op.exec, operand, enter, check, ends_bind, ends_word, ends_address, ends_get, ends_ite, ends_trap,
      ends_pure, ends_set, ite_true, h1 (by omega), h2 (by omega), Option.some.injEq, forall_eq',
      reduceCtorEq, false_implies, and_true]
    refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => rfl, fun _ => ?_⟩, fun h => ?_⟩, fun h => ?_⟩,
      fun h => absurd ha h⟩
    · exact ⟨_, _, ht, by dsimp only; omega, .cons hr (by dsimp only; omega) hfr⟩
    · exact absurd ⟨hb, by omega⟩ h
    · omega
  all_goals
    simp only [Op.operands, Op.takes, Op.leaves, ne_eq, reduceCtorEq, not_false_eq_true, forall_const,
      or_true, or_false, false_implies, true_and, and_true, not_true] at hsize hjump hop
    simp only [Op.exec, binary, divide, operand, field, location, ends_bind, ends_word, ends_address,
      ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set, ends_ite, ends_trap,
      ends_pure, ends_modify]
  all_goals try simp only [h1 (by omega), Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
  all_goals repeat' first | trivial | (exact rfl) | intro _ | apply And.intro
  all_goals subst_vars
  all_goals try simp only [List.length_cons] at *
  all_goals first
    | exact on hop.2 (by first | omega | (simp only [List.length_cons]; omega))
    | exact on hop.2.1 (by omega)
    | exact on hop.2.2 (by first | omega | (simp only [List.length_cons, List.length_set]; omega))
    | (exfalso; omega)

/-! ## Without the checks -/

/-- `x` does what `y` does, or traps in a way that no accepted program does. -/
def Agree (x y : M α) : Prop := ∀ m, x m = y m ∨ ∃ w, w.early = true ∧ x m = .error (.trap w)

namespace Agree

theorem refl {x : M α} : Agree x x := fun _ => .inl rfl

theorem bind {x y : M α} {f g : α → M β} (h : Agree x y) (h' : ∀ a, Agree (f a) (g a)) :
    Agree (x >>= f) (y >>= g) := by
  intro m
  simp only [Bind.bind, StateT.bind, Except.bind]
  rcases h m with h | ⟨w, hw, h⟩
  · rw [h]
    cases y m with
    | ok r => exact h' _ _
    | error => exact .inl rfl
  · exact .inr ⟨w, hw, by rw [h]⟩

theorem trap (h : w.early = true) {y : M α} : Agree (trap w) y := fun _ => .inr ⟨w, h, rfl⟩

theorem check [Decidable p] (h : w.early = true) : Agree (check true p w) (check false p w) := by
  unfold Grow.check
  split
  · exact refl
  · exact trap h

/-- A check that only the first makes. -/
theorem more [Decidable p] (h : w.early = true) {x y : M α} (h' : Agree x y) :
    Agree (Grow.check true p w >>= fun _ => x) y := by
  intro m
  by_cases hp : p
  · simpa [Grow.check, hp] using h' m
  · exact .inr ⟨w, h, by simp only [Grow.check, hp]; rfl⟩

theorem word (h : w.early = true) : Agree (word code true w) (word code false w) := by
  refine bind refl fun m => ?_
  cases code[m.pc]? with
  | some => exact refl
  | none => exact trap h

theorem operand : Agree (operand code true) (operand code false) := word rfl

theorem address : Agree (address code true) (address code false) :=
  bind operand fun _ => bind (check rfl) fun _ => refl

theorem pop : Agree (pop true) (pop false) := bind refl fun _ => more rfl refl

theorem place : Agree (place true k) (place false k) :=
  bind refl fun _ => more rfl (bind (check rfl) fun _ => refl)

theorem binary : Agree (binary true f) (binary false f) := bind pop fun _ => bind pop fun _ => refl

theorem divide : Agree (divide true f) (divide false f) := bind pop fun _ => bind pop fun _ => refl

theorem enter : Agree (Grow.enter true t n) (Grow.enter false t n) :=
  bind refl fun _ => more rfl (bind (check rfl) fun _ => refl)

theorem exec : ∀ op : Op, Agree (op.exec code room true) (op.exec code room false)
  | .halt  => refl
  | .push  => bind operand fun _ => refl
  | .add | .sub | .mul | .lt | .and | .or | .xor => binary
  | .div | .mod => divide
  | .print | .dup | .drop | .loadm | .emit | .new | .len => bind pop fun _ => refl
  | .jmp   => bind address fun _ => refl
  | .jz    => bind address fun _ => bind pop fun _ => refl
  | .swap | .over | .eq | .storem | .getf => bind pop fun _ => bind pop fun _ => refl
  | .rot | .setf => bind pop fun _ => bind pop fun _ => bind pop fun _ => refl
  | .load  => bind operand fun _ => bind place fun _ => refl
  | .store => bind operand fun _ => bind pop fun _ => bind place fun _ => refl
  | .call  => bind address fun _ => bind operand fun _ => enter
  | .calli => bind operand fun _ => bind pop fun _ => refl
  | .ret   => bind refl fun m => by
    cases m.frames with
    | nil => exact trap rfl
    | cons => exact bind pop fun _ => refl

theorem cycle : Agree (cycle code room true) (cycle code room false) := by
  refine bind refl fun m => ?_
  by_cases h : m.pc = code.size
  · simp only [h, ite_true]
    exact fun _ => .inl rfl
  · simp only [h, ite_false]
    refine bind (word rfl) fun z => ?_
    cases Op.ofCode z with
    | none => exact refl
    | some op => exact exec op

end Agree

variable {code : Array Int} {room : Mem → Nat → Bool} {t : Table}

/-- The same state, in the machine without checks. -/
def State.unchecked (m : State code room true) :
    State code room false := ⟨m.mem, m.status⟩

/-- What holds in every state of an accepted program. -/
def Good (t : Table) (m : State code room c) : Prop :=
  Sound t m.mem ∧ Fits (fun _ => True) m.mem ∧ ∀ w, m.status = .trapped w → w.early = false

theorem good_start (h : verify code = .ok t) : Good t (start code room c) := by
  have hc := verify_closed h
  exact ⟨⟨0, 0, (hc.args hc.start).resolve_right (by simp), rfl, .nil⟩, start_fits, nofun⟩

theorem good_next {m m' : State code room true} (h : verify code = .ok t) (g : Good t m)
    (hn : next m = some m') : Good t m' := by
  have hs := cycle_sound (room := room) (verify_closed h) g.1
  have hfit := next_fits (fun _ _ => trivial) (fun _ _ => trivial) g.2.1 hn
  unfold next at hn
  split at hn
  · split at hn
    · next h => cases hn; simp only [Ends, h] at hs; exact ⟨hs, hfit, nofun⟩
    · cases hn; exact ⟨g.1, hfit, nofun⟩
    · next w h =>
      cases hn
      simp only [Ends, h] at hs
      exact ⟨g.1, hfit, fun _ h => by cases h; exact hs⟩
    · cases hn
  · cases hn

/-- A step without the checks is a step with them. -/
theorem next_unchecked {m : State code room true} (h : verify code = .ok t) (g : Good t m) :
    next m.unchecked = (next m).map State.unchecked := by
  have hs := cycle_sound (room := room) (verify_closed h) g.1
  have ha : cycle code room true m.mem = cycle code room false m.mem := by
    rcases Agree.cycle m.mem with h | ⟨w, hw, h⟩
    · exact h
    · simp only [Ends, h, Allowed, hw] at hs
      cases hs
  unfold next State.unchecked
  dsimp only
  rw [← ha]
  split
  · split <;> rfl
  · rfl

/-- An accepted program never fails a check that the verifier has made. -/
theorem verified_safe (h : verify code = .ok t)
    {m : State code room true}
    (r : Reach (start code room true) m) (hm : m.status = .trapped w) :
    w.early = false :=
  (r.keeps (I := Good t) (fun hn g => good_next h g hn) (good_start h)).2.2 w hm

/-- After any number of steps, an accepted program has come to the same state without the checks as
with them, and has printed the same. -/
theorem verified_same (h : verify code = .ok t) (k : Nat) :
    run k (start code room false) =
      (run k (start code room true)).unchecked := by
  suffices ∀ k (m : State code room true), Good t m → run k m.unchecked = (run k m).unchecked from
    this k _ (good_start h)
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro m g
    unfold run
    rw [next_unchecked h g]
    cases hn : next m with
    | none => rfl
    | some m' => exact ih m' (good_next h g hn)

/-- Without the checks, an accepted program never comes to a state where it is not known what the
machine does. -/
theorem verified_total (h : verify code = .ok t)
    {m : State code room false}
    (r : Reach (start code room false) m) (hm : m.status = .running) :
    (next m).isSome := by
  have key : ∃ m' : State code room true, m = m'.unchecked ∧ Good t m' := by
    refine r.keeps (I := fun m => ∃ m' : State code room true, m = m'.unchecked ∧ Good t m') ?_
      ⟨start code room true, rfl, good_start h⟩
    rintro _ m1 hn ⟨m', rfl, g⟩
    change next _ = some m1 at hn
    rw [next_unchecked h g] at hn
    obtain ⟨m2, h2, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨m2, rfl, good_next h g h2⟩
  obtain ⟨m', rfl, g⟩ := key
  rw [next_unchecked h g, Option.isSome_map]
  exact next_of g.2.1 hm

end Proof.Grow
