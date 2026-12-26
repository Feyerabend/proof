import Basal.Proof.Language
import Enkel.Proof.Compile

/-!
# The code of a basal program does what the program does

As for enkel, the machine follows the program step by step, and it may trap because it is full. Two things
are new. A jump may go anywhere, so the proof finds what is left to do from a label at the place where the
label is in the code. And `PRINT e;` is one step of the program, but the machine writes one digit at a
time. So the machine may have written a part of the number when it is stopped, or full.

* `compile_forward`: whatever the program does, the machine does too, or it is full before that.
* `compile_backward`: whatever the machine does, the program does too, unless the machine is full. What
  the machine has printed is between what the program has printed before one step and after it.
* `unchecked_forward`, `unchecked_backward`: the same for the machine without checks, if the verifier
  accepts the code.
* `trap_why`: a program can only trap in two ways.
-/

namespace Proof.Basal
open Std Grow
open Enkel (Exp Rel BinOp Memory fetch store Has Does Jumps Holds Full machine_outs does_push does_emit does_storem
  does_print does_jz does_jmp does_call does_ret does_drop)

/-! ## Values have 32 bits -/

theorem plain_ok {e : Exp} (h : plain e) : e.ok 0 := by
  induction e <;> simp_all [plain, Exp.ok]

/-- Every number in memory has 32 bits. -/
def Low (μ : Memory) : Prop := ∀ a, Small (μ.getD a 0)

theorem fetch_small (hm : Low μ) (h : fetch μ a = .ok v) : Small v := by
  unfold fetch at h
  split at h <;> cases h
  exact hm _

theorem eval_small (hm : Low μ) {e : Exp} (h : plain e) (hv : e.eval [] μ = .ok v) : Small v := by
  cases e with
  | num n => cases hv; simpa [plain, Small] using h
  | loc => cases h
  | elt => cases h
  | mem a => exact fetch_small hm hv
  | neg e =>
    obtain ⟨x, -, hv⟩ := Enkel.bind_ok hv
    cases hv
    exact small_wrap
  | bin o a b =>
    obtain ⟨x, -, hv⟩ := Enkel.bind_ok hv
    obtain ⟨y, -, hv⟩ := Enkel.bind_ok hv
    cases o <;> simp only [BinOp.eval] at hv
    case div | mod => split at hv <;> cases hv; exact small_wrap
    all_goals cases hv
    all_goals first | exact small_wrap | exact small_bits
  | rel o a b =>
    obtain ⟨x, -, hv⟩ := Enkel.bind_ok hv
    obtain ⟨y, -, hv⟩ := Enkel.bind_ok hv
    cases hv
    exact small_bit

theorem Low.insert (hm : Low μ) (h : Small v) : Low (μ.insert a v) := by
  intro b
  simp only [TreeMap.getD_insert]
  split
  · exact h
  · exact hm b

/-! ## The code that writes a number -/

section
variable {code : Array Int} {room : Mem → Nat → Bool}

variable (code room) in
/-- From `m`, the machine comes to `x`, or is full on the way. Then it has printed a part of what it has
printed at `x`. -/
def Comes (m x : Mem) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out <:+ x.out ∧ w.full) ∨
  Far (⟨m, .running⟩ : Grow.State code room true) ⟨x, .running⟩

theorem Comes.out {m x : Mem} (h : Comes code room m x) : m.out <:+ x.out := by
  rcases h with ⟨m', w, h, h', _⟩ | h
  · exact (machine_outs h.reach).trans h'
  · exact machine_outs h.reach

theorem Comes.trans {a b c : Mem} (h : Comes code room a b) (h' : Comes code room b c) : Comes code room a c := by
  rcases h with ⟨m', w, h1, h2, h3⟩ | h
  · exact .inl ⟨m', w, h1, h2.trans h'.out, h3⟩
  rcases h' with ⟨m', w, h1, h2, h3⟩ | h'
  · exact .inl ⟨m', w, h.trans h1.reach, h2, h3⟩
  · exact .inr (h.trans h'.reach)

theorem _root_.Proof.Enkel.Does.comes {m x : Mem} (h : Does code room m (.ok x)) (e : m.out <:+ x.out) :
    Comes code room m x := by
  rcases h with ⟨m', w, h1, h2, h3⟩ | h
  · exact .inl ⟨m', w, h1, h2 ▸ e, h3⟩
  · exact .inr h

variable {pc fp made : Nat} {st : List Value} {fr : List (Nat × Nat)} {out : List Out}
  {mem : TreeMap Nat Value} {heap : TreeMap Nat (Array Value)}

/-- `LOAD 0`, which takes a copy of the argument. -/
theorem does_arg {ts : List Value} (h : Has code.toList pc (Op.load.code :: 0 :: l)) :
    Does code room ⟨pc, ts ++ .num v :: st, st.length, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 2, .num v :: (ts ++ .num v :: st), st.length, fr, out, mem, heap, made⟩) :=
  Enkel.does_load (k := 0) (ls := [v]) (below := st) h.at h.at' (by simp)

theorem small_div {n : Nat} (hn : n ≤ 2 ^ 31) :
    BinOp.div.eval (-(n : Int)) 10 = .ok (-((n / 10 : Nat) : Int)) := by
  simp only [BinOp.eval]
  rw [ite_eq_right (by omega), Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega), wrap_id (by omega)]
  simp

theorem small_mod {n : Nat} (hn : n ≤ 2 ^ 31) :
    BinOp.mod.eval (-(n : Int)) 10 = .ok (-((n % 10 : Nat) : Int)) := by
  simp only [BinOp.eval]
  rw [ite_eq_right (by omega), Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega), wrap_id (by omega)]
  congr 1
  omega

/-- The last digit. -/
theorem last_does {n i : Nat} (hn : n ≤ 2 ^ 31) (h : Has code.toList i (digitsCode i)) :
    Comes code room ⟨i + 16, .num (-(n : Int)) :: st, st.length, (r, f) :: fr, out, mem, heap, made⟩
      ⟨r, .num 0 :: st, f, fr, .byte (.ofNat (48 + n % 10)) :: out, mem, heap, made⟩ := by
  have h := h.right (is := (digitsCode i).take 16) (js := (digitsCode i).drop 16) (n := 16) rfl
  simp only [digitsCode, List.drop_succ_cons, List.drop_zero] at h
  have hm : n % 10 < 10 := Nat.mod_lt _ (by omega)
  have h4 := h.tail.tail.tail.tail
  have h8 := h4.tail.tail.tail.tail
  have h12 := h8.tail.tail.tail.tail
  have d1 := (((Enkel.does_push (room := room) (st := .num (-(n : Int)) :: st) (fp := st.length) (fr := (r, f) :: fr) (out := out)
    (mem := mem) (heap := heap) (made := made) h.at h.at').trans rfl
    (Enkel.does_push h.tail.tail.at h.tail.tail.at')).trans rfl
    (does_arg (ts := [.num 0, .num 48]) h4)).trans rfl
    (Enkel.does_push h4.tail.tail.at h4.tail.tail.at')
  have d2 := Enkel.does_bin (room := room) (o := .mod) (st := [.num 0, .num 48] ++ .num (-(n : Int)) :: st)
    (fp := st.length) (fr := (r, f) :: fr) (out := out) (mem := mem) (heap := heap) (made := made)
    (a := -(n : Int)) (b := 10) h8.at (by simp; omega)
  rw [small_mod hn] at d2
  have d3 := Enkel.does_bin (room := room) (o := .sub) (st := [.num 48] ++ .num (-(n : Int)) :: st)
    (fp := st.length) (fr := (r, f) :: fr) (out := out) (mem := mem) (heap := heap) (made := made)
    (a := 0) (b := -((n % 10 : Nat) : Int)) h8.tail.at (by simp; omega)
  have d4 := Enkel.does_bin (room := room) (o := .add) (st := .num (-(n : Int)) :: st)
    (fp := st.length) (fr := (r, f) :: fr) (out := out) (mem := mem) (heap := heap) (made := made)
    (a := 48) (b := wrap (0 - -((n % 10 : Nat) : Int))) h8.tail.tail.at (by simp)
  have e : wrap (48 + wrap (0 - -((n % 10 : Nat) : Int))) = ((48 + n % 10 : Nat) : Int) := by
    rw [wrap_id (n := 0 - _) (by omega), wrap_id (by omega)]; omega
  simp only [BinOp.eval, e, Except.map] at d2 d3 d4
  have d5 := Enkel.does_emit (room := room) (st := .num (-(n : Int)) :: st)
    (fp := st.length) (fr := (r, f) :: fr) (out := out) (mem := mem) (heap := heap) (made := made)
    (a := ((48 + n % 10 : Nat) : Int)) h8.tail.tail.tail.at (by simp)
  rw [ite_eq_left (by omega), Int.toNat_natCast] at d5
  have d6 := (Enkel.does_push (room := room) (st := .num (-(n : Int)) :: st)
    (fp := st.length) (fr := (r, f) :: fr) (out := .byte (.ofNat (48 + n % 10)) :: out) (mem := mem) (heap := heap) (made := made)
    h12.at h12.at').trans rfl (Enkel.does_ret h12.tail.tail.at (by simp))
  refine ((((d1.trans rfl d2).trans rfl d3).trans rfl d4).comes (List.suffix_refl _)).trans
    ((d5.comes (List.suffix_cons ..)).trans (Does.comes ?_ (List.suffix_refl _)))
  simpa using d6

theorem digits_comes {i : Nat} (h : Has code.toList i (digitsCode i)) (n : Nat) (hn : n ≤ 2 ^ 31) :
    ∀ {st fr out r f}, Comes code room ⟨i, .num (-(n : Int)) :: st, st.length, (r, f) :: fr, out, mem, heap, made⟩
      ⟨r, .num 0 :: st, f, fr, (digits n).map .byte ++ out, mem, heap, made⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st fr out r f
  have hl {out} := last_does (room := room) (out := out) (st := st) (r := r) (f := f) (fr := fr) (mem := mem) (heap := heap) (made := made) hn h
  have h' := h
  simp only [digitsCode] at h
  have hs {k x l} (h : Has code.toList k (x :: l)) : k < code.size := (Array.getElem?_eq_some_iff.mp h.at).1
  have h4 := h.tail.tail.tail.tail
  have h7 := h4.tail.tail.tail
  have h11 := h7.tail.tail.tail.tail
  have h16 := h11.tail.tail.tail.tail.tail
  have d := ((((does_arg (room := room) (ts := []) (v := -(n : Int)) (st := st) (fr := (r, f) :: fr) (out := out)
    (mem := mem) (heap := heap) (made := made) h).trans rfl
    (Enkel.does_push h.tail.tail.at h.tail.tail.at')).trans rfl
    (Enkel.does_lt h4.at (by simp)))).trans rfl
    (Enkel.does_jz h4.tail.at h4.tail.at' (hs h16) (by simp))
  unfold digits
  split
  · next hn' =>
    have : bit (decide (-(n : Int) < -9)) = 0 := by simp [bit]; omega
    simp only [this, ite_true] at d
    refine (d.comes (List.suffix_refl _)).trans ?_
    simpa [Nat.mod_eq_of_lt hn'] using hl (out := out)
  · next hn' =>
    have : bit (decide (-(n : Int) < -9)) = 1 := by simp [bit]; omega
    simp only [this, Int.one_ne_zero, ite_false] at d
    have d2 := (does_arg (room := room) (ts := []) (v := -(n : Int)) (st := st) (fr := (r, f) :: fr) (out := out)
      (mem := mem) (heap := heap) (made := made) h7).trans rfl
      (Enkel.does_push h7.tail.tail.at h7.tail.tail.at')
    have d3 := Enkel.does_bin (room := room) (o := .div) (st := .num (-(n : Int)) :: st)
      (fp := st.length) (fr := (r, f) :: fr) (out := out) (mem := mem) (heap := heap) (made := made)
      (a := -(n : Int)) (b := 10) h11.at (by simp)
    rw [small_div hn] at d3
    have d4 := (d2.trans rfl d3).trans rfl
      (Enkel.does_call (n := 1) h11.tail.at h11.tail.at' h11.tail.tail.tail.at (hs h) (by simp))
    have d5 := ih (n / 10) (by omega) (by omega) (st := .num (-(n : Int)) :: st) (fr := (r, f) :: fr) (out := out)
      (r := i + 15) (f := st.length)
    have d6 := Enkel.does_drop (room := room) (v := .num 0) (st := .num (-(n : Int)) :: st)
      (fp := st.length) (fr := (r, f) :: fr) (out := (digits (n / 10)).map .byte ++ out) (mem := mem) (heap := heap) (made := made)
      (h11.tail.tail.tail.tail.at) (by simp)
    exact (d.comes (List.suffix_refl _)).trans ((d4.comes (List.suffix_refl _)).trans
      (d5.trans ((d6.comes (List.suffix_refl _)).trans (hl (out := _)))))

/-- The whole number. -/
theorem put_comes {i : Nat} (h : Has code.toList i (putCode i ++ digitsCode (i + 23))) (hv : Small v) :
    Comes code room ⟨i, .num v :: st, st.length, (r, f) :: fr, out, mem, heap, made⟩
      ⟨r, .num 0 :: st, f, fr, (decimal v).map .byte ++ out, mem, heap, made⟩ := by
  have hd := h.right (n := 23) rfl
  have h := h.left
  simp only [putCode] at h
  have hs {k x l} (h : Has code.toList k (x :: l)) : k < code.size := (Array.getElem?_eq_some_iff.mp h.at).1
  have h4 := h.tail.tail.tail.tail
  have h7 := h4.tail.tail.tail
  have h12 := h7.tail.tail.tail.tail.tail
  have h14 := h12.tail.tail
  have h19 := h14.tail.tail.tail.tail.tail
  have d := ((((does_arg (room := room) (ts := []) (v := v) (st := st) (fr := (r, f) :: fr) (out := out)
    (mem := mem) (heap := heap) (made := made) h).trans rfl
    (Enkel.does_push h.tail.tail.at h.tail.tail.at')).trans rfl
    (Enkel.does_lt h4.at (by simp)))).trans rfl
    (Enkel.does_jz h4.tail.at h4.tail.at' (hs h14) (by simp))
  have last {out} (n : Nat) (hn : n ≤ 2 ^ 31) :
      Comes code room ⟨i + 19, .num (-(n : Int)) :: .num v :: st, st.length, (r, f) :: fr, out, mem, heap, made⟩
        ⟨r, .num 0 :: st, f, fr, (digits n).map .byte ++ out, mem, heap, made⟩ := by
    have d1 := Enkel.does_call (room := room) (st := .num (-(n : Int)) :: .num v :: st) (fp := st.length) (fr := (r, f) :: fr)
      (out := out) (mem := mem) (heap := heap) (made := made) (n := 1) h19.at h19.at' h19.tail.tail.at (hs hd) (by simp)
    have d2 := digits_comes (room := room) (mem := mem) (heap := heap) (made := made) hd n hn (st := .num v :: st) (fr := (r, f) :: fr) (out := out)
      (r := i + 22) (f := st.length)
    have d3 := Enkel.does_ret (room := room) (v := .num 0) (st := .num v :: st) (fp := st.length) (i := r) (f := f) (fr := fr)
      (out := (digits n).map .byte ++ out) (mem := mem) (heap := heap) (made := made) h19.tail.tail.tail.at (by simp)
    refine (d1.comes (List.suffix_refl _)).trans (d2.trans (Does.comes ?_ (List.suffix_refl _)))
    simpa using d3
  unfold decimal
  by_cases hn : v < 0
  · have : bit (decide (v < 0)) = 1 := by simp [bit, hn]
    simp only [this, Int.one_ne_zero, ite_false] at d
    have d2 := Enkel.does_push (room := room) (st := .num v :: st) (fp := st.length) (fr := (r, f) :: fr)
      (out := out) (mem := mem) (heap := heap) (made := made) h7.at h7.at'
    have d3 := Enkel.does_emit (room := room) (st := .num v :: st) (fp := st.length) (fr := (r, f) :: fr)
      (out := out) (mem := mem) (heap := heap) (made := made) (a := 45) h7.tail.tail.at (by simp)
    have d4 := (does_arg (room := room) (ts := []) (v := v) (st := st) (fr := (r, f) :: fr) (out := .byte 45 :: out)
      (mem := mem) (heap := heap) (made := made) h7.tail.tail.tail).trans rfl
      (Enkel.does_jmp h12.at h12.at' (hs h19))
    have d5 := last (out := .byte 45 :: out) v.natAbs (by unfold Small at hv; omega)
    rw [show -(v.natAbs : Int) = v by omega] at d5
    rw [ite_eq_left hn]
    simp only [List.map_append, List.append_assoc]
    exact ((d.trans rfl d2).comes (List.suffix_refl _)).trans ((d3.comes (List.suffix_cons ..)).trans
      ((d4.comes (List.suffix_refl _)).trans d5))
  · have : bit (decide (v < 0)) = 0 := by simp [bit, hn]
    simp only [this, ite_true] at d
    have d2 := ((Enkel.does_push (room := room) (st := .num v :: st) (fp := st.length) (fr := (r, f) :: fr)
      (out := out) (mem := mem) (heap := heap) (made := made) h14.at h14.at').trans rfl
      (does_arg (ts := [.num 0]) h14.tail.tail)).trans rfl
      (Enkel.does_bin (o := .sub) (a := 0) (b := v) h14.tail.tail.tail.tail.at (by simp))
    have d5 := last (out := out) v.natAbs (by unfold Small at hv; omega)
    rw [show -(v.natAbs : Int) = wrap (0 - v) by unfold Small at hv; rw [wrap_id (by omega)]; omega] at d5
    rw [ite_eq_right hn, List.append_nil]
    exact ((d.trans rfl d2).comes (List.suffix_refl _)).trans d5

/-- `RETURN` without a `GOSUB`. -/
theorem does_lost {v : Value} (h : code[pc]? = some Op.ret.code) :
    Does code room ⟨pc, v :: st, fp, [], out, mem, heap, made⟩ (.error .noCall) := by
  refine Enkel.does_op h ?_
  simp [Op.exec, ends_bind, ends_get, Why.full]

end

/-! ## Where the machine is in the program -/

section
variable {code : Array Int} {room : Mem → Nat → Bool} {p : Program}

/-- `s` makes sense, and if it needs the code that writes a number, that code is there. -/
def _root_.Proof.Basal.Stmt.fine (p : Program) (s : Stmt) : Bool := s.ok p && (!s.puts || p.body.puts)

theorem fine_seq : (Stmt.seq s t).fine p = (s.fine p && t.fine p) := by
  simp only [Stmt.fine, Stmt.ok, Stmt.puts]; grind

theorem fine_when : (Stmt.when c s).fine p = (plain c && s.fine p) := by
  simp only [Stmt.fine, Stmt.ok, Stmt.puts]; grind

theorem fine_loop : (Stmt.loop c s).fine p = (plain c && s.fine p) := by
  simp only [Stmt.fine, Stmt.ok, Stmt.puts]; grind

theorem fine_ite : (Stmt.ite c s t).fine p = (plain c && s.fine p && t.fine p) := by
  simp only [Stmt.fine, Stmt.ok, Stmt.puts]; grind

theorem fine_body (ok : p.Ok) : p.body.fine p := by
  simp only [Stmt.fine, Program.Ok.eq_1 p ▸ ok]; grind

theorem fine_ok {s : Stmt} (h : s.fine p) : s.ok p := by
  simp only [Stmt.fine, Bool.and_eq_true] at h; exact h.1

/-- The code at `i` does what is left to do. -/
inductive Cont (p : Program) (l : List Int) : Nat → List Stmt → Prop
  | done : Jumps l j i → Has l j [Op.halt.code] → Cont p l i []
  | run : Jumps l j i → Has l j (s.code p.pos p.lib j) → s.fine p →
      Cont p l (j + s.size) k → Cont p l i (s :: k)

theorem Cont.lt (h : Cont p code.toList i k) : i < code.size := by
  induction h with
  | done h h' => exact h.lt (Array.getElem?_eq_some_iff.mp h'.at).1
  | run h _ _ _ ih => exact h.lt (by omega)

theorem Cont.jump {l : List Int} {t : Nat} (h : Has l i [Op.jmp.code, ↑t]) (c : Cont p l t k) : Cont p l i k := by
  cases c with
  | done h1 h2 => exact .done (.jump h h1) h2
  | run h1 h2 h3 h4 => exact .run (.jump h h1) h2 h3 h4

theorem Cont.to {l : List Int} (h : Cont p l i k) (e : i = j) : Cont p l j k := e ▸ h

/-- A label that is not in the statement is not in its code. -/
theorem find_none {s : Stmt} (h : s.find x k = none) : s.pos x i = none := by
  induction s generalizing i k with
  | label l => simp only [Stmt.find] at h; simp only [Stmt.pos]; split <;> simp_all
  | seq s t ihs iht | ite _ s t ihs iht =>
    simp only [Stmt.find] at h
    split at h
    · cases h
    · next h' => simp only [Stmt.pos, ihs h']; exact iht h
  | when _ s ih | loop _ s ih => exact ih h
  | _ => rfl

/-- What is left to do from a label begins at the position of the label. -/
theorem find_cont {l : List Int} {s : Stmt} (h : Has l i (s.code p.pos p.lib i)) (ok : s.fine p)
    (c : Cont p l (i + s.size) k) (hf : s.find x k = some k') : ∃ j, s.pos x i = some j ∧ Cont p l j k' := by
  induction s generalizing i k with
  | label l' =>
    simp only [Stmt.find] at hf
    split at hf
    · next h' => cases hf; exact ⟨i, by simp [Stmt.pos, h'], c⟩
    · cases hf
  | seq s t ihs iht =>
    simp only [fine_seq, Bool.and_eq_true] at ok
    have ct := c.to (j := i + s.size + t.size) (by simp [Stmt.size, Nat.add_assoc])
    simp only [Stmt.find] at hf
    split at hf
    · next h' =>
      cases hf
      obtain ⟨j, h1, h2⟩ := ihs h.left ok.1 (.run .here (h.right (by simp)) ok.2 ct) h'
      exact ⟨j, by simp [Stmt.pos, h1], h2⟩
    · next h' =>
      obtain ⟨j, h1, h2⟩ := iht (h.right (by simp)) ok.2 ct hf
      exact ⟨j, by simp [Stmt.pos, find_none h', h1], h2⟩
  | when e s ih =>
    simp only [fine_when, Bool.and_eq_true] at ok
    simp only [Stmt.code, List.append_assoc] at h
    exact ih ((h.right (n := e.size) (by simp)).right (n := 2) rfl) ok.2
      (c.to (by simp [Stmt.size]; omega)) hf
  | loop e s ih =>
    have c' := Cont.run .here h ok c
    simp only [fine_loop, Bool.and_eq_true] at ok
    simp only [Stmt.code, List.append_assoc] at h
    have h2 := (h.right (n := e.size) (by simp)).right (n := 2) rfl
    exact ih h2.left ok.2 (.jump (h2.right (by simp)) c') hf
  | ite e s t ihs iht =>
    simp only [fine_ite, Bool.and_eq_true] at ok
    simp only [Stmt.code, List.append_assoc] at h
    have h2 := (h.right (n := e.size) (by simp)).right (n := 2) rfl
    have h3 := h2.right (n := s.size) (by simp)
    have ct := c.to (j := i + e.size + 2 + s.size + 2 + t.size) (by simp [Stmt.size]; omega)
    simp only [Stmt.find] at hf
    split at hf
    · next h' =>
      cases hf
      obtain ⟨j, h1, h2⟩ := ihs h2.left ok.1.2 (.jump h3.left ct) h'
      exact ⟨j, by simp [Stmt.pos, h1], h2⟩
    · next h' =>
      obtain ⟨j, h1, h2⟩ := iht (h3.right (n := 2) rfl) ok.2 ct hf
      exact ⟨j, by simp [Stmt.pos, find_none h', h1], h2⟩
  | _ => cases hf

theorem start_cont (ok : p.Ok) : Cont p p.compile.toList 0 [p.body] :=
  .run .here p.has_body.left (fine_body ok) (.done .here (p.has_body.right (by simp)))

theorem at_cont (ok : p.Ok) (h : p.has l) :
    Cont p p.compile.toList (p.pos l) (p.at l) := by
  unfold Program.has at h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨j, h1, h2⟩ := find_cont p.has_body.left (fine_body ok)
    (.done .here (p.has_body.right (by simp))) hk
  simpa [Program.pos, Program.at, h1, hk] using h2

/-- What is left to do after each call, and the frames. -/
inductive Callers (p : Program) (l : List Int) : List (List Stmt) → List (Nat × Nat) → Prop
  | none : Callers p l [] []
  | call : Has l r [Op.drop.code] → Cont p l (r + 1) k → Callers p l cs fr → Callers p l (k :: cs) ((r, 0) :: fr)

variable (code) in
/-- The machine is where the program is. Between two statements the stack is empty. -/
def Same (p : Program) (s : Conf) (m : Mem) : Prop :=
  Cont p code.toList m.pc s.todo ∧
    Callers p code.toList s.calls m.frames ∧
    m.stack = [] ∧ m.fp = 0 ∧
    Holds m.memory s.memory ∧ Low s.memory ∧ m.out = s.out

theorem Same.out {s : Conf} {m : Mem} (h : Same code p s m) : m.out = s.out := h.2.2.2.2.2.2

/-- This gets smaller when the program takes a step that has no code. -/
def _root_.Proof.Basal.Stmt.weight : Stmt → Nat
  | .seq s t => s.weight + t.weight + 1
  | _ => 1

def _root_.Proof.Basal.Conf.weight (s : Conf) : Nat := (s.todo.map Stmt.weight).sum

variable (code room) in
/-- What the machine does when the program goes from `s` to `r`. -/
def Goes (p : Program) (s : Conf) (m : Mem) (r : Except Why Conf) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧
    (m'.out <:+ match r with | .ok s' => s'.out | .error _ => s.out) ∧ w.full) ∨
  match r with
  | .ok s' => (∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .running⟩ ∧ Same code p s' m') ∨
      Same code p s' m ∧ s'.weight < s.weight
  | .error w => ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out

variable (code) in
/-- The results `x` of the machine and `y` of the program belong together. -/
def Agree (p : Program) (x : Except Why Mem) (y : Except Why Conf) : Prop :=
  match x, y with
  | .ok m', .ok s' => Same code p s' m'
  | .error w, .error w' => w = w'
  | _, _ => False

theorem Agree.ok {m : Mem} (h : Same code p s m) : Agree code p (.ok m) (.ok s) := h

theorem Goes.does {m : Mem} {x : Except Why Mem} {y : Except Why Conf} (h : Does code room m x)
    (ho : m.out = s.out) (hy : ∀ s', y = .ok s' → s.out <:+ s'.out) (e : Agree code p x y) :
    Goes code room p s m y := by
  rcases h with ⟨m', w, h1, h2, h3⟩ | h
  · refine .inl ⟨m', w, h1, ?_, h3⟩
    rw [h2, ho]
    cases y with
    | ok => exact hy _ rfl
    | error => exact List.suffix_refl _
  · right
    cases x <;> cases y <;> simp only [Agree] at e
    · exact e ▸ h
    · exact .inl ⟨_, h, e⟩

theorem Goes.comes {m x : Mem} (h : Comes code room m x) (e : Same code p s' x) : Goes code room p s m (.ok s') := by
  rcases h with ⟨m', w, h1, h2, h3⟩ | h
  · exact .inl ⟨m', w, h1, h2.trans (e.out ▸ List.suffix_refl _), h3⟩
  · exact .inr (.inl ⟨_, h, e⟩)

theorem Goes.after {m : Mem} (h : Jumps code.toList j m.pc) (hj : j < code.size)
    (g : Goes code room p s { m with pc := j } r) : Goes code room p s m r := by
  have hr := h.reach (room := room) (st := m.stack) (fp := m.fp) (fr := m.frames) (out := m.out)
    (mem := m.memory) (heap := m.heap) (made := m.made) hj
  rcases g with ⟨m', w, h1, h2, h3⟩ | g
  · exact .inl ⟨m', w, h1.after hr, h2, h3⟩
  · right
    cases r with
    | error => obtain ⟨m', h1, h2⟩ := g; exact ⟨m', h1.after hr, h2⟩
    | ok s' =>
      rcases g with ⟨m', h1, h2⟩ | ⟨g, hw⟩
      · exact .inl ⟨m', h1.after hr, h2⟩
      · obtain ⟨_, hr⟩ := hr
        generalize hx : (⟨⟨j, _, _, _, _, _, _, _⟩, .running⟩ : Grow.State code room true) = x at hr
        cases hr with
        | refl => injection hx with hx; exact .inr ⟨(show _ = m from hx) ▸ g, hw⟩
        | cons a b => subst hx; exact .inl ⟨_, ⟨_, a, _, b⟩, g⟩

/-- A step takes nothing back of what has been printed. -/
theorem _root_.Proof.Basal.Stmt.next_out {i : Stmt} {c c' : Conf} (h : i.next p c k = .ok c') : c.out <:+ c'.out := by
  cases i
  case set a e =>
    obtain ⟨v, -, h⟩ := Enkel.bind_ok h
    obtain ⟨μ, -, h⟩ := Enkel.bind_ok h
    cases h
    exact List.suffix_refl _
  case text bs => cases bs <;> cases h <;> first | exact List.suffix_refl _ | exact List.suffix_cons ..
  all_goals
    simp only [Stmt.next, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
  all_goals cases h
  all_goals first | exact List.suffix_refl _ | exact List.suffix_cons .. | exact List.suffix_append ..

theorem next_out {s s' : State p} (hs : Basal.next s = some s') : s.conf.out <:+ s'.conf.out := by
  unfold Basal.next at hs
  split at hs
  · split at hs
    · cases hs; exact List.suffix_refl _
    · split at hs
      · next i _ _ _ _ h => cases hs; exact Stmt.next_out h
      · cases hs; exact List.suffix_refl _
  · cases hs

theorem Steps.out {s s' : State p} (r : Reach s s') : s.conf.out <:+ s'.conf.out :=
  r.keeps (I := fun x => s.conf.out <:+ x.conf.out) (fun h i => i.trans (next_out h)) (List.suffix_refl _)

theorem next_set {s : Conf} : (Stmt.set a e).next p s k =
    (e.eval [] s.memory).bind fun v => (store s.memory a v).bind fun μ => .ok { s with todo := k, memory := μ } := rfl

theorem _root_.Proof.Enkel.Does.to {m : Mem} (h : Does code room m x) (e : x = y) : Does code room m y := e ▸ h

/-- The machine follows a step that does the first thing there is to do. -/
theorem stmt_goes (ok : p.Ok) {s : Conf} {m : Mem} (h : Same p.compile p s m) (hs : s.todo = i :: k) :
    Goes p.compile room p s m (i.next p s k) := by
  obtain ⟨todo, calls, μ, os⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨hc, hu, h1, h2, hm, hw, h3⟩ := h
  simp only at hs hc hu h1 h2 hm hw h3
  subst hs h1 h2 h3
  have value (e : Exp) (hk : plain e) {pc : Nat} (ts : List Value) (h : Has p.compile.toList pc e.code) :
      Does p.compile room ⟨pc, ts, 0, fr, out, mem, heap, made⟩
        ((e.eval [] μ).map fun v => ⟨pc + e.size, .num v :: ts, 0, fr, out, mem, heap, made⟩) := by
    simpa [Enkel.frame] using Exp.does (room := room) (fr := fr) (out := out) (heap := heap) (made := made)
      (below := []) (ls := []) (ts := ts) hm e (plain_ok hk) h
  have ho := fun s' => @Stmt.next_out p k i ⟨i :: k, calls, μ, out⟩ s'
  cases hc with
  | run hj hh hk c =>
    rename_i j
    refine Goes.after hj (Cont.run .here hh hk c).lt ?_
    clear hj
    cases i with
    | skip | label l =>
      exact .inr (.inr ⟨⟨c, hu, rfl, rfl, hm, hw, rfl⟩, by simp [Conf.weight, Stmt.weight]⟩)
    | text bs =>
      cases bs with
      | nil => exact .inr (.inr ⟨⟨c, hu, rfl, rfl, hm, hw, rfl⟩, by simp [Conf.weight, Stmt.weight]⟩)
      | cons b bs =>
        have hh : Has p.compile.toList j ([Op.push.code, (b.toNat : Int), Op.emit.code] ++
          (Stmt.text bs).code p.pos p.lib (j + 3)) := hh
        have hb := b.toNat_lt
        have d := does_emit (room := room) (a := (b.toNat : Int)) (st := []) (fp := 0) (fr := fr) (out := out) (mem := mem)
          (heap := heap) (made := made) hh.tail.tail.at (by simp)
        rw [ite_eq_left (by omega), Int.toNat_natCast, UInt8.ofNat_toNat] at d
        refine Goes.does ((does_push hh.at hh.at').trans rfl d) rfl ho ?_
        exact .ok ⟨.run .here (hh.right (n := 3) rfl) rfl (c.to (by simp [Stmt.size]; omega)), hu, rfl, rfl, hm, hw, rfl⟩
    | seq s t =>
      simp only [fine_seq, Bool.and_eq_true] at hk
      refine .inr (.inr ⟨⟨?_, hu, rfl, rfl, hm, hw, rfl⟩, by simp [Conf.weight, Stmt.weight]; omega⟩)
      exact .run .here hh.left hk.1 (.run .here (hh.right (by simp)) hk.2
        (c.to (by simp [Stmt.size, Nat.add_assoc])))
    | stop =>
      exact .inr (.inr ⟨⟨.done .here hh, hu, rfl, rfl, hm, hw, rfl⟩, by simp [Conf.weight, Stmt.weight]; omega⟩)
    | set a e =>
      have hk := fine_ok hk
      simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h1 := hh.right (n := 2) rfl
      have h2 := h1.right (n := e.size) (by simp)
      have c' := c.to (j := j + 2 + e.size + 1) (by simp [Stmt.size]; omega)
      have ha : 0 ≤ (a : Int) ∧ (a : Int) < memorySize := ⟨by omega, by omega⟩
      refine Goes.does ((does_push hh.left.at hh.left.at').trans rfl
        (Does.bind (value e hk.2 [.num a] h1.left) (fun _ => rfl)
          (g := fun x => .ok ⟨j + 2 + e.size + 1, [], 0, fr, out, mem.insert a (.num x), heap, made⟩)
          fun x => (does_storem h2.at (by simp)).to (ite_eq_left ha))) rfl ho ?_
      cases hv : e.eval [] μ with
      | error w => rw [next_set, hv]; rfl
      | ok x =>
        rw [next_set, hv, Except.bind, store, ite_eq_left ha]
        exact .ok ⟨c', hu, rfl, rfl, hm.insert, hw.insert (eval_small hw hk.2 hv), rfl⟩
    | print e =>
      have h2 := hh.right (n := e.size) (by simp)
      refine Goes.does (Does.bind (value e (fine_ok hk) [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_print h2.at (by simp)) rfl ho ?_
      simp only [Stmt.next]
      cases e.eval [] μ with
      | error => rfl
      | ok x => exact .ok ⟨c, hu, rfl, rfl, hm, hw, rfl⟩
    | put e =>
      have h2 := hh.right (n := e.size) (by simp)
      simp only [Stmt.fine, Stmt.ok, Stmt.puts, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
      have hl := p.has_lib hk.2
      have d := value e hk.1 [] hh.left
      simp only [Stmt.next] at ho ⊢
      cases hv : e.eval [] μ with
      | error w => rw [hv] at d ho; exact Goes.does d rfl ho rfl
      | ok x =>
        rw [hv] at d
        have d1 := does_call (room := room) (n := 1) (st := [.num x]) (fp := 0) (fr := fr) (out := out) (mem := mem)
          (heap := heap) (made := made) h2.at h2.at' h2.tail.tail.at (Array.getElem?_eq_some_iff.mp hl.left.at).1 (by simp)
        have d2 := put_comes (room := room) (st := []) (r := j + e.size + 3) (f := 0) (fr := fr) (out := out)
          (mem := mem) (heap := heap) (made := made) hl (eval_small hw hk.1 hv)
        have d3 := does_drop (room := room) (v := .num 0) (st := []) (fp := 0) (fr := fr)
          (out := (decimal x).map .byte ++ out) (mem := mem) (heap := heap) (made := made) h2.tail.tail.tail.at (by simp)
        exact Goes.comes ((Does.comes d (List.suffix_refl _)).trans ((d1.comes (List.suffix_refl _)).trans
          (d2.trans (d3.comes (List.suffix_refl _))))) ⟨c, hu, rfl, rfl, hm, hw, rfl⟩
    | when e s =>
      simp only [fine_when, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have c' := c.to (j := j + e.size + 2 + s.size) (by simp [Stmt.size]; omega)
      refine Goes.does (Does.bind (value e hk.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' c'.lt (by simp)) rfl ho ?_
      simp only [Stmt.next]
      cases e.eval [] μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨?_, hu, rfl, rfl, hm, hw, rfl⟩
        simp only
        split
        · exact c'
        · exact .run .here (h2.right (n := 2) rfl) hk.2 c'
    | ite e s t =>
      simp only [fine_ite, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have h3 := h2.right (n := 2) rfl
      have h4 := h3.right (n := s.size) (by simp)
      have c' := c.to (j := j + e.size + 2 + s.size + 2 + t.size) (by simp [Stmt.size]; omega)
      have ct := Cont.run .here (h4.right (n := 2) rfl) hk.2 c'
      refine Goes.does (Does.bind (value e hk.1.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' ct.lt (by simp)) rfl ho ?_
      simp only [Stmt.next]
      cases e.eval [] μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨?_, hu, rfl, rfl, hm, hw, rfl⟩
        simp only
        split
        · exact ct
        · exact .run .here h3.left hk.1.2 (.jump h4.left c')
    | loop e s =>
      have again := Cont.run .here hh hk c
      simp only [fine_loop, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have h3 := h2.right (n := 2) rfl
      have c' := c.to (j := j + e.size + 2 + s.size + 2) (by simp [Stmt.size]; omega)
      refine Goes.does (Does.bind (value e hk.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' c'.lt (by simp)) rfl ho ?_
      simp only [Stmt.next]
      cases e.eval [] μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨?_, hu, rfl, rfl, hm, hw, rfl⟩
        simp only
        split
        · exact c'
        · exact .run .here h3.left hk.2 (.jump (h3.right (by simp)) again)
    | goto l =>
      have c' := at_cont ok (fine_ok hk)
      exact Goes.does (does_jmp hh.at hh.at' c'.lt) rfl ho (.ok ⟨c', hu, rfl, rfl, hm, hw, rfl⟩)
    | gosub l =>
      have c' := at_cont ok (fine_ok hk)
      refine Goes.does (does_call (n := 0) hh.at hh.at' hh.tail.tail.at c'.lt (by simp)) rfl ho
        (.ok ⟨c', .call hh.tail.tail.tail c hu, rfl, rfl, hm, hw, rfl⟩)
    | ret =>
      have d := does_push (room := room) (st := []) (fp := 0) (fr := fr) (out := out) (mem := mem)
          (heap := heap) (made := made) hh.at hh.at'
      cases hu with
      | none => exact Goes.does (d.trans rfl (does_lost hh.tail.tail.at)) rfl ho rfl
      | call hd c' hu =>
        refine Goes.does ((d.trans rfl (does_ret hh.tail.tail.at (by simp))).trans rfl
          (does_drop hd.at (by simp))) rfl ho ?_
        exact .ok ⟨c', hu, rfl, rfl, hm, hw, rfl⟩

/-- The machine stops when the program stops. -/
theorem halt_goes {s : Conf} {m : Mem} (h : Same code p s m) (hs : s.todo = []) :
    ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .halted⟩ ∧ m'.out = m.out := by
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨c, -⟩ := h
  rw [hs] at c
  cases c with
  | done hj hh =>
    rename_i j
    have hl := (Cont.done (p := p) .here hh).lt
    refine ⟨⟨j, st, fp, fr, out, mem, heap, made⟩, Far.after (hj.reach hl) ⟨_, ?_, .refl⟩, rfl⟩
    show Grow.next _ = _
    simp [Grow.next, cycle, word, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, set, StateT.set, Op.exec, Nat.ne_of_lt hl, hh.at, throw, throwThe,
      MonadExceptOf.throw, StateT.lift]

/-! ## From the program to the machine -/

/-- The machine has printed the same as the program, and is running, or has stopped for the same reason. -/
def Alike (s : State p) (m : Grow.State code room c) : Prop :=
  m.status = s.status ∧ m.mem.out = s.conf.out

variable (room) in
/-- What the machine does when the program goes from `s` to `s'`. -/
def Follows (s s' : State p) (m : Mem) : Prop :=
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ m'.mem.out <:+ s'.conf.out ∧ Full m') ∨
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ Alike s' m' ∧
      (s'.status = .running → Same p.compile p s'.conf m'.mem)) ∨
    s'.status = .running ∧ Same p.compile p s'.conf m ∧ s'.conf.weight < s.conf.weight

theorem step_goes (ok : p.Ok) {s s' : State p} {m : Mem} (h : Same p.compile p s.conf m)
    (hs : Basal.next s = some s') : Follows room s s' m := by
  have ho := h.out
  obtain ⟨s, status⟩ := s
  unfold Basal.next at hs
  split at hs
  · split at hs
    · next h1 =>
      cases hs
      obtain ⟨m', h3, h4⟩ := halt_goes (room := room) h h1
      exact .inr (.inl ⟨_, h3, ⟨rfl, h4.trans ho⟩, nofun⟩)
    · next i k h1 =>
      have g := stmt_goes (room := room) ok h h1
      split at hs
      · next h2 =>
        rw [h2] at g
        cases hs
        rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
        · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.out⟩, fun _ => h2⟩)
        · exact .inr (.inr ⟨rfl, h1, h2⟩)
      · next w h2 =>
        rw [h2] at g
        cases hs
        rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩
        · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
        · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.trans ho⟩, nofun⟩)
  · cases hs

theorem same_start (p : Program) (ok : p.Ok) : Same p.compile p (start p).conf {} := by
  refine ⟨start_cont ok, .none, rfl, rfl, fun _ => ?_, fun _ => ?_, rfl⟩
  · simp [start]
  · simp [start, Small]

/-- What the program does, the machine does too, unless it is full first. Then it has printed the
beginning of what the program prints. -/
theorem compile_forward (ok : p.Ok) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room true) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) := by
  have key := r.keeps (I := fun s => ∃ m, Reach (Grow.start p.compile room true) m ∧
      (Alike s m ∧ (s.status = .running → Same p.compile p s.conf m.mem) ∨ Full m ∧ m.mem.out <:+ s.conf.out)) ?_
    ⟨_, .refl, .inl ⟨⟨rfl, rfl⟩, fun _ => same_start p ok⟩⟩
  · obtain ⟨m, h, h'⟩ := key
    exact ⟨m, h, h'.imp And.left id⟩
  · rintro s s' hs ⟨⟨m, st⟩, hr, h⟩
    rcases h with ⟨⟨h1, h2⟩, h⟩ | ⟨h1, h2⟩
    · have hrun : s.status = .running := Classical.byContradiction fun h => Language.final_stops h hs
      simp only [hrun] at h1
      subst h1
      rcases step_goes (room := room) ok (h hrun) hs with ⟨m', g1, g2, g3⟩ | ⟨m', g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · exact ⟨m', hr.trans g1.reach, .inr ⟨g3, g2⟩⟩
      · exact ⟨m', hr.trans g1.reach, .inl ⟨g2, g3⟩⟩
      · exact ⟨_, hr, .inl ⟨⟨g1.symm, g2.out⟩, fun _ => g2⟩⟩
    · exact ⟨_, hr, .inr ⟨h1, h2.trans (next_out hs)⟩⟩

/-! ## From the machine to the program -/

/-- What the machine does, the program does too. When the program has come to `s`, and `s'` is that state
or the next one, the machine has printed what the program had printed at `s`, and nothing that the program
has not printed at `s'`. If the machine has stopped, the program has stopped at `s` for the same reason, and
they have printed the same, unless the machine is full. -/
theorem compile_backward (ok : p.Ok) {m : Grow.State p.compile room true}
    (r : Reach (Grow.start p.compile room true) m) :
    ∃ s s', Reach (start p) s ∧ (s' = s ∨ Language.Step s s') ∧
      s.conf.out <:+ m.mem.out ∧ m.mem.out <:+ s'.conf.out ∧
      (m.status = .running ∨ Alike s m ∨ Full m) := by
  obtain ⟨n, r⟩ := r
  suffices ∀ n w (s : State p) m₀, Steps n (⟨m₀, .running⟩ : Grow.State p.compile room true) m → s.status = .running →
      Same p.compile p s.conf m₀ → s.conf.weight = w →
      ∃ s₁ s', Reach s s₁ ∧ (s' = s₁ ∨ Language.Step s₁ s') ∧
        s₁.conf.out <:+ m.mem.out ∧ m.mem.out <:+ s'.conf.out ∧
        (m.status = .running ∨ Alike s₁ m ∨ Full m) from
    this n _ _ _ r rfl (same_start p ok) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro s m₀ r hs h hw
  obtain ⟨s', hn⟩ : ∃ s', Basal.next s = some s' := by
    unfold Basal.next
    rw [hs]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  have running {a b : Grow.State p.compile room true} (h : Language.Step a b) : a.status = .running :=
    Classical.byContradiction fun h' => Language.final_stops h' h
  have before : s.conf.out <:+ m.mem.out := h.out ▸ machine_outs ⟨_, r⟩
  rcases step_goes (room := room) ok h hn with ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨g1, g2, g3⟩
  · rcases r.split (.cons g1 g2) with ⟨_, r'⟩ | ⟨_, d, h1, h2⟩
    · cases hk : n - (k + 1) with
      | zero => rw [hk] at r'; cases r'; exact ⟨s, s', .refl, .inr hn, before, g3, .inr (.inr g4)⟩
      | succ =>
        rw [hk] at r'
        cases r' with
        | cons h _ => obtain ⟨w, hw, _⟩ := g4; cases hw.symm.trans (running h)
    · exact ⟨s, s', .refl, .inr hn, before, (machine_outs (.step h1 h2)).trans g3, .inl (running h1)⟩
  · rcases r.split (.cons g1 g2) with ⟨hk, r'⟩ | ⟨_, d, h1, h2⟩
    · by_cases hs' : s'.status = .running
      · obtain ⟨m', st⟩ := m'
        have := g3.1
        simp only [hs'] at this
        subst this
        obtain ⟨s₁, s₂, h1, h2⟩ := ihn _ (by omega) _ s' m' r' hs' (g4 hs') rfl
        exact ⟨s₁, s₂, .step hn h1, h2⟩
      · cases hk : n - (k + 1) with
        | zero =>
          rw [hk] at r'
          cases r'
          exact ⟨s', s', .step hn .refl, .inl rfl, g3.2 ▸ List.suffix_refl _, g3.2 ▸ List.suffix_refl _, .inr (.inl g3)⟩
        | succ =>
          rw [hk] at r'
          cases r' with
          | cons h _ => exact absurd (g3.1.symm.trans (running h)) hs'
    · exact ⟨s, s', .refl, .inr hn, before, g3.2 ▸ machine_outs (.step h1 h2), .inl (running h1)⟩
  · obtain ⟨s₁, s₂, h1, h2⟩ := ihw _ (hw ▸ g3) s' m₀ r g1 g2 rfl
    exact ⟨s₁, s₂, .step hn h1, h2⟩

/-! ## Without the checks -/

theorem unchecked_forward (ok : p.Ok) (hv : verify p.compile = .ok t) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room false) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) := by
  obtain ⟨m, h1, h2⟩ := compile_forward (room := room) ok r
  exact ⟨_, Enkel.reach_unchecked hv h1, h2⟩

theorem unchecked_backward (ok : p.Ok) (hv : verify p.compile = .ok t) {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ s s', Reach (start p) s ∧ (s' = s ∨ Language.Step s s') ∧
      s.conf.out <:+ m.mem.out ∧ m.mem.out <:+ s'.conf.out ∧
      (m.status = .running ∨ Alike s m ∨ Full m) := by
  obtain ⟨m, h, rfl⟩ := Enkel.reach_checked hv r
  exact compile_backward ok h

end

/-! ## Why a program can trap -/

theorem fetch_ok {a : Nat} (h : a < memorySize) : fetch μ a = .ok (μ.getD a 0) :=
  ite_eq_left ⟨by omega, by omega⟩

/-- An expression can only fail by dividing by zero. -/
theorem eval_why {e : Exp} (h : plain e) (hv : e.eval [] μ = .error w) : w = .zero := by
  induction e with
  | num => cases hv
  | loc | elt => cases h
  | mem a =>
    simp only [plain, decide_eq_true_eq] at h
    cases (fetch_ok h).symm.trans hv
  | neg e ih =>
    simp only [Exp.eval, bind, Except.bind] at hv
    split at hv
    · next h1 => cases hv; exact ih h h1
    · cases hv
  | bin o a b iha ihb | rel o a b iha ihb =>
    simp only [plain, Bool.and_eq_true] at h
    simp only [Exp.eval, bind, Except.bind] at hv
    split at hv
    · next h1 => cases hv; exact iha h.1 h1
    · split at hv
      · next h1 => cases hv; exact ihb h.2 h1
      · first
        | cases hv
        | cases o <;> simp only [BinOp.eval] at hv <;> repeat' split at hv
          all_goals cases hv <;> rfl

/-- What is left to do makes sense. -/
def Conf.Ok (p : Program) (s : Conf) : Prop := (∀ i ∈ s.todo, i.ok p) ∧ ∀ k ∈ s.calls, ∀ i ∈ k, i.ok p

theorem find_ok {s : Stmt} (h : s.ok p) (hk : ∀ i ∈ k, i.ok p) (hf : s.find l k = some k') : ∀ i ∈ k', i.ok p := by
  induction s generalizing k with
  | label =>
    simp only [Stmt.find] at hf
    split at hf <;> cases hf
    exact hk
  | seq s t ihs iht =>
    simp only [Stmt.ok, Bool.and_eq_true] at h
    simp only [Stmt.find] at hf
    split at hf
    · next h1 => cases hf; exact ihs h.1 (by simpa using ⟨h.2, hk⟩) h1
    · exact iht h.2 hk hf
  | ite c s t ihs iht =>
    simp only [Stmt.ok, Bool.and_eq_true] at h
    simp only [Stmt.find] at hf
    split at hf
    · next h1 => cases hf; exact ihs h.1.2 hk h1
    · exact iht h.2 hk hf
  | when c s ih => simp only [Stmt.ok, Bool.and_eq_true] at h; exact ih h.2 hk hf
  | loop c s ih =>
    have h' := h
    simp only [Stmt.ok, Bool.and_eq_true] at h
    exact ih h.2 (by simpa using ⟨h', hk⟩) hf
  | _ => cases hf

theorem at_ok {p : Program} {l : Nat} (ok : p.Ok) : ∀ i ∈ p.at l, i.ok p := by
  unfold Program.at
  cases h : p.body.find l [] with
  | none => simp
  | some k => exact find_ok ok (by simp) h

theorem Stmt.next_ok {i : Stmt} (ok : p.Ok) {c c' : Conf} (hi : i.ok p) (hk : ∀ i ∈ k, i.ok p)
    (hc : ∀ k ∈ c.calls, ∀ i ∈ k, i.ok p) (h : i.next p c k = .ok c') : c'.Ok p := by
  have hl := @at_ok p
  cases i
  case text bs => cases bs <;> cases h <;> refine ⟨?_, hc⟩ <;> simp_all [Stmt.ok]
  case set a e =>
    obtain ⟨v, -, h⟩ := Enkel.bind_ok h
    obtain ⟨μ, -, h⟩ := Enkel.bind_ok h
    cases h
    exact ⟨hk, hc⟩
  all_goals
    simp only [Stmt.next, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
  all_goals cases h
  all_goals constructor <;> dsimp only <;> (repeat' split) <;> (first | assumption | exact @hl _ | (simp_all [Stmt.ok]; done) |
    (simp_all [Stmt.ok]; first | exact hc | exact hc.2 | exact @hl _))

theorem Stmt.next_why {i : Stmt} {c : Conf} (hi : i.ok p) (h : i.next p c k = .error w) : w = .zero ∨ w = .noCall := by
  cases i
  case text bs => cases bs <;> cases h
  case set a e =>
    simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    have ha : (0 : Int) ≤ a ∧ (a : Int) < memorySize := ⟨by omega, by omega⟩
    rw [next_set] at h
    cases hv : e.eval [] c.memory with
    | error => rw [hv] at h; cases h; exact .inl (eval_why hi.2 hv)
    | ok v =>
      obtain ⟨μ, hs⟩ : ∃ μ, store c.memory a v = .ok μ := by rw [store, ite_eq_left ha]; exact ⟨_, rfl⟩
      rw [hv, Except.bind, hs, Except.bind] at h
      nomatch h
  all_goals
    simp only [Stmt.next, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
  all_goals cases h
  all_goals first
    | exact .inr rfl
    | (simp only [Stmt.ok, Bool.and_eq_true] at hi; exact .inl (eval_why (by first | exact hi | exact hi.1 | exact hi.1.1) ‹_›))

/-- A program that makes sense can only trap by dividing by zero, or by a `RETURN` without a `GOSUB`. -/
theorem trap_why (ok : p.Ok) {s : State p} (r : Reach (start p) s)
    (h : s.status = .trapped w) : w = .zero ∨ w = .noCall := by
  have key := r.keeps (I := fun s => s.conf.Ok p ∧ ∀ w, s.status = .trapped w → w = .zero ∨ w = .noCall) ?_
    ⟨⟨by intro i hi; cases List.mem_singleton.1 hi; exact ok, nofun⟩, nofun⟩
  · exact key.2 w h
  · intro s s' hs ⟨⟨h1, h2⟩, h3⟩
    replace hs : Basal.next s = some s' := hs
    unfold Basal.next at hs
    split at hs
    · split at hs
      · cases hs; exact ⟨⟨h1, h2⟩, nofun⟩
      · next i k ht =>
        rw [ht] at h1
        simp only [List.mem_cons, forall_eq_or_imp] at h1
        split at hs
        · next hn => cases hs; exact ⟨Stmt.next_ok ok h1.1 h1.2 h2 hn, nofun⟩
        · next hn =>
          cases hs
          refine ⟨⟨by simpa [ht] using h1, h2⟩, fun w e => ?_⟩
          cases e
          exact Stmt.next_why h1.1 hn
    · cases hs

end Proof.Basal
