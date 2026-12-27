/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF

/-!
# A linear width-three encoding of a Boolean budget

The carry-save counter folds the comparison into counting. At each bit,
add one when the budget is even, then discard the low bit of the sum and
of the budget. Full adders leave just one low bit and one carry per pair
of inputs. Thus the next column has at most half as many inputs, rounded up.

## Main results

* `Cslib.Complexity.OCT.Counter.sat_formula` characterizes exactly which assignments extend
  to the auxiliary variables. Repeated occurrences count separately.
* `Cslib.Complexity.OCT.Counter.width_formula` and
  `Cslib.Complexity.OCT.Counter.length_formula` bound clause width and formula length.

## References

Adapted from SiliconRaven's [OCT/Counter.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Counter.lean
-/

public section

namespace Cslib.Complexity.OCT.Counter

open Cslib.Logic.PL

universe u

variable {α : Type*} {β : Type*}

/-- Every clause has at most three literals. Unit and empty clauses are allowed. -/
@[expose] def Width3 (F : CNF α) : Prop := ∀ c ∈ F, c.length ≤ 3

/-- Relabeling preserves clause lengths, even for noninjective maps. -/
@[simp] theorem width_rename (f : α → β) (F : CNF α) :
    Width3 (CNF.relabel f F) ↔ Width3 F := by
  simp only [Width3, CNF.relabel, List.forall_mem_map, Clause.length_relabel]

/-- Input names and a disjoint interval of fresh wire names. -/
abbrev Wire (α : Type u) (n : Nat) := α ⊕ Fin n

/-- The counter starts a comparison or processes one binary column with a pending low bit. -/
inductive Task (α : Type u) where
  /-- Compare the number of true inputs against the budget. -/
  | start (xs : List α) (k : Nat)
  /-- Process the remaining inputs with accumulated carries and a low bit. -/
  | column (xs ys : List α) (r : α) (k : Nat)

/-- The residual budget invariant for an initial input or a partially processed column. -/
@[expose] def Task.holds (t : Task α) (a : α → Bool) : Prop :=
  match t with
  | .start xs k => xs.countP a ≤ k
  | .column xs ys r k => xs.countP a + (a r).toNat + 2 * ys.countP a ≤ 2 * k + 1

/-- Each pair releases 28 slots, of which 20 cover the carry and five
cover its gates. The column overhead handles an unmatched last input. -/
@[expose] def Task.reserve : Task α → Nat
  | .start xs _ => 20 * xs.length
  | .column xs ys _ _ => 14 * xs.length + 20 * ys.length + 8

/-- A bounded-width encoding with a certificate for each assignment of the input wires. -/
structure Encoding (t : Task α) (n : Nat) where
  /-- Clauses over the old and fresh wires. -/
  clauses : CNF (Wire α n)
  /-- At most three literals per clause. -/
  width : Width3 clauses
  /-- A linear bound in the size of the fresh pool. -/
  size : clauses.length ≤ 5 * n
  /-- Extending the input assignment is possible precisely when the task holds. -/
  spec : ∀ a, (∃ b, CNF.eval (Sum.elim a b) clauses = true) ↔ t.holds a

/-- Splice a local gadget in front of a counter. Its outputs and the
counter's fresh variables occupy disjoint intervals. -/
@[expose] def splice {d n : Nat} {t : Task α} {q : Task (Wire α d)}
    (F : CNF (Wire α d)) (hw : Width3 F) (hs : F.length ≤ 5 * d)
    (tail : Encoding q n)
    (hq : ∀ a, (∃ b, CNF.eval (Sum.elim a b) F = true ∧ q.holds (Sum.elim a b)) ↔ t.holds a) :
    Encoding t (d + n) := by
  let f : Wire α d → Wire α (d + n) := Sum.elim Sum.inl (Sum.inr ∘ Fin.castAdd n)
  let g : Wire (Wire α d) n → Wire α (d + n) := Sum.elim f (Sum.inr ∘ Fin.natAdd d)
  refine ⟨CNF.relabel f F ++ CNF.relabel g tail.clauses, ?_, ?_, ?_⟩
  · exact List.forall_mem_append.mpr
      ⟨(width_rename _ _).mpr hw, (width_rename _ _).mpr tail.width⟩
  · simp only [List.length_append, CNF.relabel, List.length_map]
    have := tail.size
    omega
  · intro a
    have hf (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ f = Sum.elim a (b ∘ Fin.castAdd n) := by
      funext i
      cases i <;> rfl
    have hg (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ g = Sum.elim (Sum.elim a (b ∘ Fin.castAdd n)) (b ∘ Fin.natAdd d) := by
      funext i
      cases i with
      | inl x => exact congrFun (hf b) x
      | inr x => rfl
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, hf, hg]
    rw [← hq]
    constructor
    · rintro ⟨b, h₁, h₂⟩
      exact ⟨_, h₁, (tail.spec _).1 ⟨_, h₂⟩⟩
    · rintro ⟨b, h₁, h₂⟩
      obtain ⟨c, hc⟩ := (tail.spec _).2 h₂
      let t : Fin (d + n) → Bool := Fin.addCases b c
      have hb : t ∘ Fin.castAdd n = b := by funext i; simp [t]
      have ht : t ∘ Fin.natAdd d = c := by funext i; simp [t]
      exact ⟨t, by rw [hb, ht]; exact ⟨h₁, hc⟩⟩

/-- Four clauses, one for each pair of input values, enforce the output of a binary gate. -/
@[expose] def gate (x y z : α) (op : Bool → Bool → Bool) : CNF α :=
  [[(x, true), (y, true), (z, op false false)],
   [(x, true), (y, false), (z, op false true)],
   [(x, false), (y, true), (z, op true false)],
   [(x, false), (y, false), (z, op true true)]]

/-- The gate imposes precisely its truth table, even when input names coincide. -/
theorem sat_gate (x y z : α) (op : Bool → Bool → Bool) (a : α → Bool) :
    CNF.eval a (gate x y z op) = true ↔ a z = op (a x) (a y) := by
  simp only [CNF.eval_eq_true_iff, Clause.eval_eq_true_iff, gate, List.forall_mem_cons]
  cases hx : a x <;> cases hy : a y <;> simp [hx, hy]

/-- Sum three bits with fresh wires 3 and 4 as the low bit and carry. -/
@[expose] def fullAdder (x y r : α) : CNF (Wire α 5) :=
  gate (.inl x) (.inl y) (.inr 0) Bool.xor ++
  gate (.inl x) (.inl y) (.inr 1) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 2) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 3) Bool.xor ++
  gate (.inr 1) (.inr 2) (.inr 4) Bool.or

/-- The low bit and twice the carry represent the sum of the three input bits. -/
theorem fullAdder_spec (x y r : α) (a : α → Bool) (p : Nat → Prop) :
    (∃ b, CNF.eval (Sum.elim a b) (fullAdder x y r) = true ∧ p ((b 3).toNat + 2 * (b 4).toNat)) ↔
    p ((a x).toNat + (a y).toNat + (a r).toNat) := by
  let t := a x ^^ a y
  let s := t ^^ a r
  let c := (a x && a y) || (t && a r)
  have he : s.toNat + 2 * c.toNat = (a x).toNat + (a y).toNat + (a r).toNat := by
    unfold s c t
    cases a x <;> cases a y <;> cases a r <;> rfl
  simp only [fullAdder, CNF.eval_append, Bool.and_eq_true, sat_gate, Sum.elim_inl, Sum.elim_inr]
  rw [← he]
  constructor
  · rintro ⟨b, ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, hp⟩
    rw [h₃, h₄, h₂, h₁, h₀] at hp
    exact hp
  · intro hp
    let b : Fin 5 → Bool := fun i =>
      match i.val with
      | 0 => t
      | 1 => a x && a y
      | 2 => t && a r
      | 3 => s
      | _ => c
    exact ⟨b, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hp⟩

/-- Compile by decreasing the wire reserve, splitting off fresh intervals at gates. -/
@[expose] def compile {α : Type*} (t : Task α) (n : Nat) (hn : t.reserve ≤ n) :
    Encoding t n :=
  match t with
  | .start [] k => ⟨[], by simp [Width3], by simp, by simp [Task.holds]⟩
  | .start [x] 0 => by
    refine ⟨[[(.inl x, false)]], by simp [Width3], ?_, ?_⟩
    · change 20 ≤ n at hn
      simp
      omega
    · intro a
      cases h : a x <;> simp [Task.holds, h]
  | .start [x] (_ + 1) => by
    refine ⟨[], by simp [Width3], by simp, ?_⟩
    intro a
    cases h : a x <;> simp [Task.holds, h]
  | .start (x :: y :: xs) k => by
    let inputs := x :: y :: xs
    let next : Task (Wire α 1) := .column (inputs.map .inl) [] (.inr 0) (k / 2)
    have hr : next.reserve + 1 ≤ n := by
      simp [next, inputs, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 1) (by omega)
    let v := decide (k % 2 = 0)
    rw [show n = 1 + (n - 1) by omega]
    refine splice [[(.inr 0, v)]] (by simp [Width3]) (by simp) tail ?_
    intro a
    simp only [next, Task.holds, List.countP_map, Function.comp_def]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hv : inputs.countP a + v.toNat ≤ 2 * (k / 2) + 1 ↔ inputs.countP a ≤ k := by
      by_cases h : k % 2 = 0 <;> simp [v, h] <;> omega
    rw [← hv]
    simp only [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, Clause.eval_nil,
      Bool.or_false, CNF.eval_nil, Bool.and_true, Bool.beq_to_eq, Sum.elim_inr, List.countP_nil,
      Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro ⟨b, hb, h⟩
      rwa [hb] at h
    · exact fun h => ⟨fun _ => v, rfl, h⟩
  | .column [] ys r k => by
    let tail := compile (.start ys k) n (by simp [Task.reserve] at hn ⊢; omega)
    refine ⟨tail.clauses, tail.width, tail.size, ?_⟩
    intro a
    rw [tail.spec]
    simp only [Task.holds]
    cases a r <;> simp <;> omega
  | .column [x] ys r k => by
    let next : Task (Wire α 1) := .start (.inr 0 :: ys.map .inl) k
    have hr : next.reserve + 1 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 1) (by omega)
    rw [show n = 1 + (n - 1) by omega]
    refine splice (gate (.inl x) (.inl r) (.inr 0) Bool.and)
      (by simp [Width3, gate]) (by simp [gate]) tail ?_
    intro a
    simp only [next, Task.holds, sat_gate, List.countP_cons, ← cond_eq_ite,
      List.countP_map, Function.comp_def]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have ha : ys.countP a + (a x && a r).toNat ≤ k ↔
        [].countP a + (a x).toNat + (a r).toNat + 2 * ys.countP a ≤ 2 * k + 1 := by
      cases a x <;> cases a r <;> simp <;> omega
    unfold Bool.toNat at ha ⊢
    rw [← ha]
    constructor
    · rintro ⟨b, hb, h⟩
      rwa [hb] at h
    · exact fun h => ⟨fun _ => a x && a r, rfl, h⟩
  | .column (x :: y :: xs) ys r k => by
    let next : Task (Wire α 5) := .column (xs.map .inl) (.inr 4 :: ys.map .inl) (.inr 3) k
    have hr : next.reserve + 5 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 5) (by omega)
    rw [show n = 5 + (n - 5) by omega]
    refine splice (fullAdder x y r) (by simp [fullAdder, Width3, gate])
      (by simp [fullAdder, gate]) tail ?_
    intro a
    let p := fun z : Nat => xs.countP a + 2 * ys.countP a + z ≤ 2 * k + 1
    have hu (b : Fin 5 → Bool) : next.holds (Sum.elim a b) ↔
        p ((b 3).toNat + 2 * (b 4).toNat) := by
      simp only [p, next, Task.holds, Bool.toNat, List.countP_cons, ← cond_eq_ite,
        List.countP_map, show Sum.elim a b ∘ Sum.inl = a from rfl]
      simp only [Sum.elim_inr]
      omega
    simp only [hu, fullAdder_spec]
    simp only [p, Task.holds, List.countP_cons, ← cond_eq_ite, Bool.toNat]
    omega
termination_by t.reserve
decreasing_by
  all_goals simp [Task.reserve]
  all_goals omega

/-- Compile a Boolean budget. The extra variables form a disjoint pool,
independent of the number of names available to the surrounding formula. -/
@[expose] def formula (xs : List α) (k : Nat) : CNF (α ⊕ Fin (20 * xs.length)) :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).clauses

/-- Every budget clause has at most three literals. -/
theorem width_formula (xs : List α) (k : Nat) : Width3 (formula xs k) :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).width

/-- The counter uses at most one hundred clauses per input occurrence. -/
theorem length_formula (xs : List α) (k : Nat) : (formula xs k).length ≤ 100 * xs.length := by
  unfold formula
  exact Nat.le_trans (Encoding.size _) (by omega)

/-- Existentially quantifying just the extra variables enforces the
budget pointwise in the assignment of the original variables. -/
theorem sat_formula (xs : List α) (k : Nat) (a : α → Bool) :
    (∃ b, CNF.eval (Sum.elim a b) (formula xs k) = true) ↔ xs.countP a ≤ k :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).spec a

-- At budget one, a repeated input cannot be set to true.
private example : ¬ ∃ b, CNF.eval (Sum.elim id b) (formula [true, true] 1) = true := by
  rw [sat_formula]
  decide

end Cslib.Complexity.OCT.Counter
