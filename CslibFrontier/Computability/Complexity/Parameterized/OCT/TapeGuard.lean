/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeNat
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RestartBudget
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Isolation

/-!
# A stack program for the OCT restart comparison

The restart test compares a potentially very large threshold with the available fuel.
The program uses unary operands, including the fuel. Capping the powers and binomial
coefficient at one above the fuel preserves the answer, so the comparison takes polynomially
many stack steps even when the full threshold would require a much longer word.

## Main results

* `Cslib.Complexity.OCT.Isolation.grid_le_budget` relates the cubic grid to the isolation budget.
* `Cslib.Complexity.OCT.Stack.Poly.base_le` computes the comparison with the uncapped threshold.

## References

Adapted from SiliconRaven's [OCT/TapeGuard.lean][original] and [OCT/Envelope.lean][envelope].

[envelope]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Envelope.lean

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeGuard.lean
-/

public section

namespace Cslib.Complexity.OCT

/-- A common budget for a cubic grid and the associated family of isolating weights. -/
@[expose] def Isolation.budget (c k : ℕ) :=
  2 + c * (k + 1) ^ 3 + 2 ^ (13 * Isolation.width c k * (Isolation.width c k + 1))

/-- A single budget covers both the grid length and the isolation bound. -/
theorem Isolation.grid_le_budget {c k L : ℕ} (h : L ≤ c * (k + 1) ^ 3) :
    L ≤ Isolation.budget c k ∧ Isolation.bound L ≤ Isolation.budget c k := by
  have hb := Isolation.bound_le (Isolation.width_spec h)
  unfold Isolation.budget
  omega

namespace Stack

open Turing.MultiTapeTM (encUnary)

variable {X : Type*} {src : X → Bits} {k I c i t : X → ℕ}

private theorem block_eq (m i : ℕ) (hm : 0 < m) :
    (m + min m (2 ^ i) - 1) / min m (2 ^ i) = Rates.block m i := by
  by_cases h : 2 ^ i ≤ m
  · rw [min_eq_right h, Rates.block, Nat.ceilDiv_eq_add_pred_div]
  · rw [min_eq_left (by omega : m ≤ 2 ^ i)]
    have h₁ : Rates.block m i ≤ 1 :=
      (ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide : 0 < 2))).2 (by omega)
    have h₂ := (Rates.block_bounds (i := i) hm).1
    rw [show Rates.block m i = 1 by omega]
    apply Nat.div_eq_of_lt_le <;> omega

/-- Use a capped denominator to compute the block size without constructing a large power. -/
theorem Poly.block (hk : Poly src (fun x => encUnary (k x)))
    (hi : Poly src (fun x => encUnary (i x))) :
    Poly src (fun x => encUnary (Rates.block (k x + 1) (i x))) := by
  have hm := hk.succ
  have hd := hm.powCap2 hi
  exact ((hm.add hd).pred.div hd).congr (fun _ => rfl)
    (fun x => congrArg encUnary (block_eq _ _ (Nat.succ_pos _)))

private theorem cap_test (I k B D L P t : ℕ) :
    decide (I + k + min (t + 1) B + (min (t + 1) D) ^ 2 + (L + min (t + 1) P) + 2 ≤ t) =
      decide (I + k + B + D ^ 2 + (L + P) + 2 ≤ t) := by
  by_cases h : D ≤ t + 1
  · rw [min_eq_right h]
    congr 1
    apply propext
    omega
  · rw [min_eq_left (by omega : t + 1 ≤ D)]
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) (t + 1)
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) D
    congr 1
    apply propext
    omega

/-- This program can be used as a subroutine even when the five operands
are extracted from a larger encoded state. -/
theorem Poly.base_le
    (hk : Poly src (fun x => encUnary (k x)))
    (hI : Poly src (fun x => encUnary (I x)))
    (hc : Poly src (fun x => encUnary (c x)))
    (hi : Poly src (fun x => encUnary (i x)))
    (ht : Poly src (fun x => encUnary (t x))) :
    Poly src (fun x => [decide
      (Resources.base (k x) (I x) (Isolation.budget (c x) (k x)) (i x) ≤ t x)]) := by
  have hm := hk.succ
  have hb := hk.block hi
  have hu : Poly src (fun x => encUnary (Isolation.width (c x) (k x))) :=
    hc.succ.succ.clog2.add ((Poly.constant src (encUnary 3)).mul hk.succ.succ.clog2)
  have two := Poly.constant src (encUnary 2)
  have cap := ht.succ
  have hp := ((Poly.constant src (encUnary 13)).mul hu).mul hu.succ
  have hL := two.add (hc.mul ((hm.mul hm).mul hm))
  have hD := cap.chooseCap (two.mul hm).pred hb
  have v := (((hI.add hk).add (cap.powCap2 hb)).add (hD.mul hD)).add (hL.add (cap.powCap2 hp))
  apply ((v.add two).le ht).congr (fun _ => rfl)
  intro x
  have eq : 2 * (k x + 1) - 1 + Rates.block (k x + 1) (i x) =
      2 * (k x + 1) + Rates.block (k x + 1) (i x) - 1 := by omega
  simp only [Resources.base, Isolation.budget, Dimension.d, eq,
    ← pow_two, ← pow_succ, cap_test]
  rfl

-- The command receives one packed word. It has to recover all five operands itself.
private example (k I c i t : X → ℕ) :
    Poly (fun x => pack (encUnary (k x)) (pack (encUnary (I x))
      (pack (encUnary (c x)) (pack (encUnary (i x)) (encUnary (t x))))))
      (fun x => [decide
        (Resources.base (k x) (I x) (Isolation.budget (c x) (k x)) (i x) ≤ t x)]) := by
  have s := Poly.refl (fun x => pack (encUnary (k x)) (pack (encUnary (I x))
    (pack (encUnary (c x)) (pack (encUnary (i x)) (encUnary (t x))))))
  exact s.left.base_le s.right.left s.right.right.left s.right.right.right.left
    s.right.right.right.right

end Stack

end Cslib.Complexity.OCT
