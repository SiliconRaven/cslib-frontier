/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Degree and coefficient bounds for polynomial minors

A bound of `b` on the exponent permits coefficients of absolute value at most `2 ^ b`,
including both endpoints. Therefore a signed representation can use one sign bit and
`b + 1` magnitude bits. The estimates apply even when the determinant vanishes.

## Main results

* `Cslib.Complexity.OCT.Minors.Small.mul` accounts for the terms in a convolution.
* `Cslib.Complexity.OCT.Minors.Small.det` bounds the determinant on an arbitrary finite index type.

## References

Adapted from SiliconRaven's [OCT/Minors.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Minors.lean
-/

public section

namespace Cslib.Complexity.OCT.Minors

/-- Simultaneous degree and absolute coefficient bounds for an integer polynomial. -/
@[expose] def Small (p : Polynomial ℤ) (d b : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k, |p.coeff k| ≤ (2 : ℤ) ^ b

namespace Small
variable {p q : Polynomial ℤ} {d e b a : ℕ}

/-- Both bounds may be enlarged independently. -/
theorem mono (h : Small p d b) (hd : d ≤ e) (hb : b ≤ a) : Small p e a :=
  ⟨h.1.trans hd, fun k => (h.2 k).trans (pow_le_pow_right₀ (by decide) hb)⟩

/-- Subtraction requires at most one extra bit. -/
theorem sub (hp : Small p d b) (hq : Small q d b) : Small (p - q) d (b + 1) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun k => ?_⟩
  rw [Polynomial.coeff_sub, pow_succ, mul_two]
  exact (abs_sub _ _).trans (add_le_add (hp.2 k) (hq.2 k))

/-- A sum of at most `2 ^ m` bounded integers needs at most `m` extra bits. -/
theorem sum_abs {α : Type*} (s : Finset α) (f : α → ℤ) {m : ℕ}
    (hc : s.card ≤ 2 ^ m) (hf : ∀ i ∈ s, |f i| ≤ 2 ^ b) :
    |∑ i ∈ s, f i| ≤ 2 ^ (b + m) := by
  have hc' : (s.card : ℤ) ≤ 2 ^ m := by exact_mod_cast hc
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ (s.card : ℤ) * 2 ^ b := by simpa using Finset.sum_le_sum hf
    _ ≤ 2 ^ m * 2 ^ b := mul_le_mul_of_nonneg_right hc' (pow_nonneg (by decide) _)
    _ = _ := by rw [mul_comm, pow_add]

/-- Summing polynomials preserves the common degree bound. -/
theorem sum {α : Type*} (s : Finset α) (f : α → Polynomial ℤ) {m : ℕ}
    (hc : s.card ≤ 2 ^ m) (hf : ∀ i ∈ s, Small (f i) d b) :
    Small (∑ i ∈ s, f i) d (b + m) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => (hf i hi).1), fun k => ?_⟩
  rw [Polynomial.finsetSum_coeff]
  exact sum_abs s _ hc fun i hi => (hf i hi).2 k

/-- Each coefficient of the product uses at most `d + e + 1` nonzero terms. -/
theorem mul (hp : Small p d b) (hq : Small q e a) :
    Small (p * q) (d + e) (b + a + (d + e)) := by
  have hdeg := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1)
  refine ⟨hdeg, fun k => ?_⟩
  by_cases hk : k ≤ d + e
  · rw [Polynomial.coeff_mul]
    apply sum_abs
    · rw [Finset.Nat.card_antidiagonal]
      exact (Nat.succ_le_succ hk).trans (Nat.lt_two_pow_self (n := d + e))
    intro i hi
    rw [abs_mul, pow_add]
    exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) (pow_nonneg (by decide) _)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_not_ge hk)), abs_zero]
  exact pow_nonneg (by decide) _

private theorem det_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (h : ∀ i j, Small (A i j) d b) :
    Small A.det (n * d) (n * (b + n * d + n)) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    refine ⟨by simp, fun k => ?_⟩
    rw [Polynomial.coeff_one]
    split <;> simp
  | succ n ih =>
    rw [Matrix.det_succ_column_zero]
    let B := b + (n + 1) * d + (n + 1)
    have hi (i : Fin (n + 1)) :
        Small ((-1) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det)
          ((n + 1) * d) (b + n * B + (n + 1) * d) := by
      have he : Small ((-1) ^ (i : ℕ) * A i 0) d b := by
        rcases neg_one_pow_eq_or (Polynomial ℤ) (i : ℕ) with hs | hs
        · simpa [hs] using h i 0
        · simpa [hs, Small] using h i 0
      have hs := ih (A.submatrix i.succAbove Fin.succ) (fun j k => h _ _)
      have hB : b + n * d + n ≤ B := by unfold B; rw [Nat.succ_mul]; omega
      have ha := he.mul (hs.mono le_rfl (Nat.mul_le_mul_left n hB))
      simpa [Nat.succ_mul, Nat.add_comm] using ha
    have hcard : (Finset.univ : Finset (Fin (n + 1))).card ≤ 2 ^ (n + 1) := by
      simpa using (Nat.lt_two_pow_self (n := n + 1)).le
    have hh := sum Finset.univ _ hcard (fun i _ => hi i)
    have hbits : b + n * B + (n + 1) * d + (n + 1) = (n + 1) * B := by unfold B; ring
    rw [hbits] at hh
    exact hh

/-- The determinant has degree at most the dimension times the degree of each entry.
The coefficient estimate includes the growth from products and signed sums. -/
theorem det {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (Polynomial ℤ)) (h : ∀ i j, Small (A i j) d b) :
    let n := Fintype.card α
    Small A.det (n * d) (n * (b + n * d + n)) := by
  let e := (Fintype.equivFin α).symm
  simpa only [Matrix.det_submatrix_equiv_self] using
    det_fin (A.submatrix e e) (fun i j => h (e i) (e j))

end Small

end Cslib.Complexity.OCT.Minors
