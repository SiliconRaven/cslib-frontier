/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeWords
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.EncLen

/-!
# Bounded arithmetic for unary stack programs

To compute a quotient, count the indices strictly below it. To compare against very large
powers and binomial coefficients, cap the accumulator at each step. The diagonal binomial
recurrence preserves the cap even across its division step.

## Main results

* `Cslib.Complexity.OCT.Stack.Poly.powCap2` computes a capped power of two.
* `Cslib.Complexity.OCT.Stack.Poly.chooseCap` computes a capped diagonal binomial coefficient.

## References

Adapted from SiliconRaven's [OCT/TapeNat.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeNat.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

open Turing.MultiTapeTM (encUnary encUnary_apply)

universe u

variable {X : Type u} {src : X → Bits} {a b c : X → ℕ}

private theorem Poly.umin (ha : Poly src (fun x => encUnary (a x)))
    (hb : Poly src (fun x => encUnary (b x))) :
    Poly src (fun x => encUnary (min (a x) (b x))) := by
  apply (ha.sub (ha.sub hb)).congr (fun _ => rfl)
  intro x
  congr 1
  omega

/-- A computable unary upper bound on the accumulator supplies the size
bound for a counted loop. The step gets the original input and the index. -/
theorem Poly.ascend_unary {F : X → ℕ → ℕ}
    (hn : Poly src (fun x => encUnary (a x)))
    (init : Poly src (fun x => encUnary (F x 0)))
    (step : ∀ {Y : Type u} {u : Y → Bits} (f : Y → X) (j : Y → ℕ),
      Poly u (fun y => src (f y)) → Poly u (fun y => encUnary (j y)) →
      Poly u (fun y => encUnary (F (f y) (j y))) → Poly u (fun y => encUnary (F (f y) (j y + 1))))
    (cap : Poly src (fun x => encUnary (c x))) (size : ∀ x j, j < a x → F x j ≤ c x) :
    Poly src (fun x => encUnary (F x (a x))) := by
  obtain ⟨d, hd⟩ := cap.size
  refine Poly.ascend (F := fun x j => encUnary (F x j)) hn init ?_ (d := d) ?_
  · let f := fun z : LoopIndex a => z.val.1
    let j := fun z : LoopIndex a => z.val.2
    have h :=
      Poly.refl (fun z => pack (pack (src (f z)) (encUnary (j z))) (encUnary (F (f z) (j z))))
    exact step f j h.left.left h.left.right h.right
  · intro x j hj
    have h := hd x
    have := size x j hj
    enc_len at h ⊢

/-- Count the indices strictly below a bounded value using its comparison test. -/
theorem Poly.of_lt_test (cap : Poly src (fun x => encUnary (c x))) (hcap : ∀ x, a x ≤ c x)
    (test : ∀ {Y : Type u} {u : Y → Bits} (f : Y → X) (j : Y → ℕ),
      Poly u (fun y => src (f y)) → Poly u (fun y => encUnary (j y)) →
      Poly u (fun y => [decide (j y < a (f y))])) :
    Poly src (fun x => encUnary (a x)) := by
  have run : Poly src (fun x => encUnary (min (c x) (a x))) := by
    refine cap.ascend_unary (F := fun x j => min j (a x)) ?_ ?_ cap
      (fun _ _ hj => (min_le_left _ _).trans hj.le)
    · simpa using Poly.constant src (encUnary 0)
    · intro Y u f j hx hj hv
      apply ((test f j hx hj).ite hj.succ hv).congr (fun _ => rfl)
      intro y
      by_cases h : j y < a (f y)
      · simp [h]
      · simp [h, min_eq_right (by omega : a (f y) ≤ j y),
          min_eq_right (by omega : a (f y) ≤ j y + 1)]
  exact run.congr (fun _ => rfl) (fun x => congrArg encUnary (min_eq_right (hcap x)))

private theorem div_test (a b j : ℕ) :
    (decide (1 ≤ b) && decide ((j + 1) * b ≤ a)) = decide (j < a / b) := by
  by_cases h : b = 0
  · simp [h]
  · have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr h
    simp only [hb, decide_true, Bool.true_and, ← Nat.le_div_iff_mul_le hb, Nat.succ_le_iff]

/-- Compute the natural quotient, returning zero for a zero divisor. -/
theorem Poly.div (ha : Poly src (fun x => encUnary (a x)))
    (hb : Poly src (fun x => encUnary (b x))) :
    Poly src (fun x => encUnary (a x / b x)) := by
  refine ha.of_lt_test (fun _ => Nat.div_le_self _ _) ?_
  intro Y u f j hx hj
  have hA := hx.trans (ha.reindex f)
  have hB := hx.trans (hb.reindex f)
  have test := ((Poly.constant u (encUnary 1)).le hB).and ((hj.succ.mul hB).le hA)
  simpa only [div_test] using test

private theorem pow_step (c j : ℕ) :
    min c (min c (2 ^ j) + min c (2 ^ j)) = min c (2 ^ (j + 1)) := by
  rw [pow_succ]
  omega

/-- Double a capped accumulator to compute a truncated power of two. -/
theorem Poly.powCap2 (cap : Poly src (fun x => encUnary (c x)))
    (exp : Poly src (fun x => encUnary (a x))) :
    Poly src (fun x => encUnary (min (c x) (2 ^ (a x)))) := by
  refine exp.ascend_unary (F := fun x j => min (c x) (2 ^ j)) ?_ ?_ cap
    (fun _ _ _ => min_le_left _ _)
  · exact cap.umin (Poly.constant src (encUnary 1))
  · intro Y u f j hx _ hv
    simpa only [pow_step] using (hx.trans (cap.reindex f)).umin (hv.add hv)

/-- Compute the base-two ceiling logarithm by comparing against capped powers. -/
theorem Poly.clog2 (ha : Poly src (fun x => encUnary (a x))) :
    Poly src (fun x => encUnary (Nat.clog 2 (a x))) := by
  refine ha.of_lt_test (fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) ?_
  intro Y u f j hx hj
  have hA := hx.trans (ha.reindex f)
  apply (hA.le (hA.powCap2 hj)).not.congr (fun _ => rfl)
  intro y
  simp [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2), ← decide_not]

private theorem choose_step (c d j : ℕ) :
    min c ((d + j + 1) * min c ((d + j).choose j) / (j + 1)) =
      min c ((d + (j + 1)).choose (j + 1)) := by
  rw [← Nat.add_assoc]
  by_cases h : (d + j).choose j ≤ c
  · rw [min_eq_right h, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]
  · rw [min_eq_left (by omega : c ≤ (d + j).choose j)]
    have h₁ : c ≤ (d + j + 1) * c / (j + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm c]
      exact Nat.mul_le_mul_right c (by omega)
    have h₂ : c ≤ (d + j + 1).choose (j + 1) := by
      rw [Nat.choose_succ_succ']
      omega
    rw [min_eq_left h₁, min_eq_left h₂]

/-- Along the diagonal (d + j, j) the binomial coefficient never decreases.
Even if the previous value reached the cap, the next multiply / divide
update stays at or above the cap. -/
theorem Poly.chooseCap (cap : Poly src (fun x => encUnary (c x)))
    (offset : Poly src (fun x => encUnary (a x)))
    (count : Poly src (fun x => encUnary (b x))) :
    Poly src (fun x => encUnary (min (c x) ((a x + b x).choose (b x)))) := by
  refine count.ascend_unary (F := fun x j => min (c x) ((a x + j).choose j))
    ?_ ?_ cap
    (fun _ _ _ => min_le_left _ _)
  · simpa using cap.umin (Poly.constant src (encUnary 1))
  · intro Y u f j hx hj hv
    have hA := hx.trans (offset.reindex f)
    have hC := hx.trans (cap.reindex f)
    simpa only [choose_step] using hC.umin (((hA.add hj).succ.mul hv).div hj.succ)

end Cslib.Complexity.OCT.Stack
