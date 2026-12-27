/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeLoop

/-!
# Stack operations on words and unary integers

A three-way head test can select a word and clear the other. Addition and subtraction use
concatenation and prefix removal on unary words. Multiplication iterates addition, with a
quadratic bound on the intermediate word lengths.

## Main results

* `Cslib.Complexity.OCT.Stack.Poly.chooseWord` chooses between two words using a head test.
* `Cslib.Complexity.OCT.Stack.Poly.mul` computes unary multiplication in polynomially many steps.

## References

Adapted from SiliconRaven's [OCT/TapeWords.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeWords.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

open Turing.MultiTapeTM (encUnary encUnary_apply)

private abbrev Reg := Fin 3
private def regs (a b : Bits) : Store Reg := update (solo 0 a) 1 b

@[local simp] private theorem regs_zero (a b) : regs a b 0 = a := by
  simp [regs, solo]
@[local simp] private theorem regs_one (a b) : regs a b 1 = b := by
  simp [regs, solo]
@[local simp] private theorem regs_two (a b) : regs a b 2 = [] := by
  simp [regs, solo]
@[local simp] private theorem update_zero (a b c) : update (regs a b) 0 c = regs c b := by
  simp only [regs, solo, Function.update_comm (by decide : (1 : Reg) ≠ 0),
    Function.update_idem]
@[local simp] private theorem update_one (a b c) : update (regs a b) 1 c = regs a c := by
  simp [regs, Function.update_idem]
private theorem regs_solo (a) : regs a [] = solo 0 a := by
  simp [regs, solo, Function.update_comm (by decide : (0 : Reg) ≠ 1)]

private def dropCmd : Cmd Reg := .loop 1 (.seq (.pop 1) (.pop 0))

private theorem drop_exec (a b : Bits) :
    Exec dropCmd (regs a b) (regs (a.drop b.length) []) (3 * b.length + 1) := by
  induction b generalizing a with
  | nil => simpa [dropCmd] using Exec.done (i := 1) (body := .seq (.pop 1) (.pop 0))
              (s := regs a []) (by simp)
  | cons bit b ih =>
    have h : Exec (.pop 1) (regs a (bit :: b)) (regs a b) 1 := by
      simpa using Exec.pop (regs a (bit :: b)) 1
    have g : Exec (.pop 0) (regs a b) (regs a.tail b) 1 := by
      simpa using Exec.pop (regs a b) 0
    have step := Exec.more (i := 1) (by simp) (h.seq g) (ih a.tail)
    have hd : a.tail.drop b.length = a.drop (b.length + 1) := by
      cases a <;> simp
    simpa [dropCmd, hd, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step

variable {X : Type*} {src a b dst : X → Bits} {i j : X → ℕ} {p q : X → Bool}

/-- Split the inputs of a linear - time binary operation into registers 0 and 1. -/
private theorem binary (ha : Poly src a) (hb : Poly src b) (op : Cmd Reg)
    (run : ∀ x, Within op (regs (a x) (b x)) (regs (dst x) [])
      (10 * ((a x).length + (b x).length + 1))) : Poly src dst := by
  apply (ha.pair hb).trans
  have h : Computes (fun x => pack (a x) (b x)) dst
      (fun x => 50 * ((a x).length + (b x).length + 1)) := by
    refine ⟨Reg, inferInstance, inferInstance, 0, .seq (split 0 1 2) op, fun x => ?_⟩
    have unpacked := split_run (regs (pack (a x) (b x)) []) (i := 0) (j := 1) (h := 2)
      (by decide) (by simp) (by simp) (regs_zero _ _)
    simp only [update_zero, update_one] at unpacked
    rw [← regs_solo, ← regs_solo]
    exact (unpacked.seq (run x)).mono (by dsimp; omega)
  exact h.poly (c := 50) (d := 1) (by intro x; simp; omega)

/-- Prepend one computed word to another. -/
theorem Poly.append (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => a x ++ b x) := by
  apply binary hb ha (move 1 0 2)
  intro x
  have moved := move_run (regs (b x) (a x)) (i := 1) (j := 0) (h := 2)
    (by decide) (by decide) (by simp)
  simp only [regs_one, regs_zero, update_zero, update_one] at moved
  exact moved.mono (by omega)

/-- Drop a unary number of bits, returning the empty word past the end. -/
theorem Poly.drop (ha : Poly src a) (hi : Poly src (fun x => encUnary (i x))) :
    Poly src (fun x => (a x).drop (i x)) := by
  apply binary ha hi dropCmd
  intro x
  have h := drop_exec (a x) (encUnary (i x))
  simp only [encUnary_apply, List.length_replicate] at h ⊢
  exact ⟨_, by omega, h⟩

/-- Add two unary numbers by concatenation. -/
theorem Poly.add (hi : Poly src (fun x => encUnary (i x)))
    (hj : Poly src (fun x => encUnary (j x))) :
    Poly src (fun x => encUnary (i x + j x)) := by
  simpa only [encUnary_apply, List.replicate_add] using hi.append hj

/-- Subtract two unary numbers, truncating at zero. -/
theorem Poly.sub (hi : Poly src (fun x => encUnary (i x)))
    (hj : Poly src (fun x => encUnary (j x))) :
    Poly src (fun x => encUnary (i x - j x)) := by
  simpa only [encUnary_apply, List.drop_replicate] using hi.drop hj

/-- Increase a unary number by one. -/
theorem Poly.succ (hi : Poly src (fun x => encUnary (i x))) :
    Poly src (fun x => encUnary (i x + 1)) :=
  hi.add (Poly.constant src (encUnary 1))

/-- Decrease a unary number by one, truncating at zero. -/
theorem Poly.pred (hi : Poly src (fun x => encUnary (i x))) :
    Poly src (fun x => encUnary (i x - 1)) :=
  hi.sub (Poly.constant src (encUnary 1))

/-- A test of the top cell compiles to three statically chosen branches. -/
private def keepCmd (test : Option Bool → Bool) : Cmd Reg :=
  let act := fun v => if test v then Cmd.skip else clear 0
  .seq (.branch 1 (act none) (act (some false)) (act (some true))) (clear 1)

private theorem keep (test : Option Bool → Bool) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if test (b x).head? then a x else []) := by
  apply binary ha hb (keepCmd test)
  intro x
  let s := regs (a x) (b x)
  let v := (b x).head?
  let out := if test v then a x else []
  let act : Option Bool → Cmd Reg := fun w => if test w then .skip else clear 0
  have h : Within (act v) s (regs out (b x)) (2 * (a x).length + 1) := by
    by_cases e : test v = true
    · simp only [act, out, ite_eq_left e]
      exact ⟨0, Nat.zero_le _, .skip s⟩
    · simpa [act, out, s, e] using clear_run s 0
  have choose : pick (s 1).head? (act none) (act (some false)) (act (some true)) = act v := by
    simp only [s, regs_one, v]
    cases (b x).head? with
    | none => rfl
    | some bit => cases bit <;> rfl
  obtain ⟨n, hn, run⟩ := h
  rw [← choose] at run
  have g := clear_run (regs out (b x)) 1
  simp only [regs_one, update_one] at g
  obtain ⟨m, hm, finish⟩ := g
  exact ⟨1 + n + m, by omega, (Exec.branch run).seq finish⟩

/-- Choose between two computed words using the head of a third. -/
theorem Poly.chooseWord (test : Option Bool → Bool) {w : X → Bits}
    (hw : Poly src w) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if test (w x).head? then a x else b x) := by
  have h := (keep test ha hw).append (keep (fun v => !test v) hb hw)
  convert h using 1
  funext x
  cases test (w x).head? <;> simp

/-- Choose between two computed words using a single-bit output. -/
theorem Poly.ite (hp : Poly src (fun x => [p x])) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if p x then a x else b x) :=
  Poly.chooseWord (fun v => v.getD false) hp ha hb

/-- Return one bit determined by the head of a possibly empty word. -/
theorem Poly.classify (test : Option Bool → Bool) (ha : Poly src a) :
    Poly src (fun x => [test (a x).head?]) := by
  have h := Poly.chooseWord test ha (Poly.constant src [true]) (Poly.constant src [false])
  convert h using 1
  funext x
  cases test (a x).head? <;> rfl

/-- Negate a computed bit. -/
theorem Poly.not (hp : Poly src (fun x => [p x])) : Poly src (fun x => [!p x]) :=
  Poly.classify (fun v => !(v.getD false)) hp

/-- Compute the conjunction of two bits. -/
theorem Poly.and (hp : Poly src (fun x => [p x])) (hq : Poly src (fun x => [q x])) :
    Poly src (fun x => [p x && q x]) := by
  convert hp.ite hq (Poly.constant src [false]) using 1
  funext x
  cases p x <;> rfl

/-- Compare two unary numbers by testing the truncated difference for zero. -/
theorem Poly.le (hi : Poly src (fun x => encUnary (i x)))
    (hj : Poly src (fun x => encUnary (j x))) :
    Poly src (fun x => [decide (i x ≤ j x)]) := by
  convert Poly.classify Option.isNone (hi.sub hj) using 1
  funext x
  apply congrArg (fun bit => [bit])
  apply Bool.eq_iff_iff.mpr
  simp [Nat.sub_eq_zero_iff_le]

/-- Count the first factor down, retaining the second and the running sum. -/
theorem Poly.mul (hi : Poly src (fun x => encUnary (i x)))
    (hj : Poly src (fun x => encUnary (j x))) :
    Poly src (fun x => encUnary (i x * j x)) := by
  apply (hi.pair hj).trans
  let input := fun x => pack (encUnary (i x)) (encUnary (j x))
  let acc := fun x k => pack (encUnary (j x)) (encUnary (k * j x))
  have init : Poly input (fun x => pack (encUnary (i x)) (acc x 0)) := by
    have h := Poly.refl input
    simpa [acc] using h.left.pair (h.right.pair (Poly.constant input (encUnary 0)))
  let current := fun z : LoopIndex i => acc z.val.1 z.val.2
  have step : Poly current (fun z => acc z.val.1 (z.val.2 + 1)) := by
    have h := Poly.refl current
    simpa [acc, Nat.add_mul] using h.left.pair (h.right.add h.left)
  have size (x) (k) (hk : k < i x) : (acc x k).length ≤ ((input x).length + 2) ^ 2 := by
    simp only [acc, input, pack, Encoding.length_encProd, Encoding.encBits_apply, id_eq,
      encUnary_apply, List.length_replicate, Nat.pow_two]
    calc
      _ ≤ (k + 2) * (j x + 1) := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  exact (Poly.iterate (F := acc) init step size).right

end Cslib.Complexity.OCT.Stack
