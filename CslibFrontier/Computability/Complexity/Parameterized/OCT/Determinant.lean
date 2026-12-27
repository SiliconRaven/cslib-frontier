/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Dense
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyBounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import CslibFrontier.Computability.Circuit.Bird
import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Bird's determinant recurrence on coefficient lists

The input consists of polynomials of degree at most `d`, with coefficients in
ascending order. Starting with the input at stage zero, stage `t` stores the
coefficients through degree `(t + 1) * d`. Each step multiplies the previous
entries by original entries, so the truncations preserve the full polynomials.

## Main definitions

* `Cslib.Complexity.OCT.Determinant.det` uses a supplied enumeration for both
  rows and columns and returns the padded coefficient list.

## Main results

* `Cslib.Complexity.OCT.Determinant.rep_det` proves correctness over a commutative ring.
* `Cslib.Complexity.OCT.Determinant.length_det` gives the exact output length.
* `Cslib.Complexity.OCT.Determinant.iterate_small` bounds the degree and
  coefficient magnitudes of all intermediate entries over the integers.

## References

Adapted from SiliconRaven's [OCT/Determinant.lean][original]. The recurrence uses
[R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Determinant.lean
-/

public section

namespace Cslib.Complexity.OCT.Determinant

open Minors
variable {n : ℕ}

/-- Bird's update written as one sum of differences, with the diagonal correction
distributed over the strict upper interval. -/
theorem stepEntry_eq_sum {R : Type*} [CommRing R] (M N : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    BirdDet.Spec.stepEntry M N i j = ∑ k ∈ Finset.Ioi i, (N i k * M k j - N k k * M i j) := by
  simp only [BirdDet.Spec.stepEntry_eq, Matrix.of_apply, neg_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, add_comm]

/-- Every intermediate entry of Bird's recurrence has bounded degree and coefficients.
Each product uses one original entry, so only one factor grows with the iteration. -/
theorem iterate_small {d b : ℕ} {M : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
    (hM : ∀ i j, Small (M i j) d b) (t : ℕ) (i j : Fin n) :
    Small ((BirdDet.Spec.stepEntry M)^[t] M i j) ((t + 1) * d)
      (b + t * (b + (t + 1) * d + 1 + n)) := by
  induction t generalizing i j with
  | zero => simpa using hM i j
  | succ t ih =>
    have card : (Finset.Ioi i).card ≤ 2 ^ n :=
      (by simpa using Finset.card_le_univ (Finset.Ioi i) : _ ≤ n).trans Nat.lt_two_pow_self.le
    have hterm (k : Fin n) :=
      ((ih i k).mul (hM k j)).sub ((ih k k).mul (hM i j))
    rw [Function.iterate_succ_apply', stepEntry_eq_sum, Nat.succ_mul (t + 1) d]
    refine (Small.sum _ _ card (fun k _ => hterm k)).mono le_rfl ?_
    have := Nat.mul_le_mul_left t (show b + (t + 1) * d + 1 + n ≤
      b + ((t + 1) * d + d) + 1 + n by omega)
    rw [Nat.succ_mul t (b + ((t + 1) * d + d) + 1 + n)]
    omega

variable {R U : Type*}

private abbrev Table (n : ℕ) (R : Type*) := Vector (Vector (List R) n) n

private def initial [Zero R] (d : ℕ) (A : Matrix (Fin n) (Fin n) (List R)) : Table n R :=
  Vector.ofFn fun i => Vector.ofFn fun j => Dense.store d fun k => (A i j).getD k 0

-- Materialize the previous table and the terms of each sum before reading them.
private def stage [Ring R] (d : ℕ) (A : Table n R) : ℕ → Table n R
  | 0 => A
  | t + 1 =>
    let F := stage d A t
    let D := (t + 2) * d
    Vector.ofFn fun i => Vector.ofFn fun j =>
      let terms := Vector.ofFn fun k =>
        Dense.sub D (Dense.mul D ((F.get i).get k) ((A.get k).get j))
          (Dense.mul D ((F.get k).get k) ((A.get i).get j))
      Dense.sum D (Finset.Ioi i) terms.get

private theorem stage_correct [CommRing R] {d : ℕ} {A : Table n R}
    {M : Matrix (Fin n) (Fin n) (Polynomial R)}
    (hA : ∀ i j, Dense.Rep ((A.get i).get j) (M i j))
    (hM : ∀ i j, (M i j).natDegree ≤ d) (t : ℕ) (i j : Fin n) :
    let N := (BirdDet.Spec.stepEntry M)^[t] M
    Dense.Rep (((stage d A t).get i).get j) (N i j) ∧ (N i j).natDegree ≤ (t + 1) * d := by
  induction t generalizing i j with
  | zero => exact ⟨hA i j, by simpa using hM i j⟩
  | succ t ih =>
    let N := (BirdDet.Spec.stepEntry M)^[t] M
    have mul (u v x y) : (N u v * M x y).natDegree ≤ (t + 2) * d := by
      rw [Nat.succ_mul (t + 1)]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ih u v).2 (hM x y))
    have sub (k) : (N i k * M k j - N k k * M i j).natDegree ≤ (t + 2) * d :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (mul ..) (mul ..))
    have hd := Polynomial.natDegree_sum_le_of_forall_le (Finset.Ioi i) _ (fun k _ => sub k)
    simp only [stage, Vector.get_ofFn, Function.iterate_succ_apply', stepEntry_eq_sum]
    refine ⟨Dense.Rep.sum ?_ hd, hd⟩
    intro k _
    rw [Vector.get_ofFn]
    exact ((ih i k).1.mul (hA k j) (mul ..)).sub ((ih k k).1.mul (hA i j) (mul ..)) (sub k)

/-- Evaluate the signed top-left entry of the last Bird table using input degree
bound `d`. The empty determinant is one. The same enumeration indexes both axes. -/
def det [Ring R] (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List R)) : List R :=
  match n, ρ with
  | 0, _ => [1]
  | k + 1, ρ =>
    let F := stage d (initial d (A.submatrix ρ ρ)) k
    let x := (F.get 0).get 0
    if k % 2 = 0 then x else x.map Neg.neg

/-- Keep all positions up to the degree bound, including any trailing zeros. -/
theorem length_det [Ring R] (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List R)) :
    (det ρ d A).length = n * d + 1 := by
  cases n with
  | zero => simp [det]
  | succ k =>
    have len (t : ℕ) :
        (((stage d (initial d (A.submatrix ρ ρ)) t).get 0).get 0).length = (t + 1) * d + 1 := by
      cases t <;> simp [stage, initial, Dense.sum]
    by_cases h : k % 2 = 0 <;> simp [det, h, len]

/-- Given the entrywise degree bound, the output represents the determinant
regardless of the chosen enumeration or the lengths of the input lists. -/
theorem rep_det [CommRing R] [Fintype U] [DecidableEq U] (ρ : Fin n ≃ U) {d : ℕ}
    {A : Matrix U U (List R)} {M : Matrix U U (Polynomial R)}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, (M i j).natDegree ≤ d) :
    Dense.Rep (det ρ d A) M.det := by
  rw [← Matrix.det_submatrix_equiv_self ρ M, ← Circuits.Bird.spec_eq_det]
  cases n with
  | zero => simp [det, Dense.Rep, Polynomial.ofCoeffList_cons]
  | succ k =>
    have hi (i j : Fin (k + 1)) :
        Dense.Rep (((initial d (A.submatrix ρ ρ)).get i).get j) (M (ρ i) (ρ j)) := by
      simp only [initial, Vector.get_ofFn, Matrix.submatrix_apply]
      exact Dense.Rep.store (fun m _ => (hA _ _).coeff m) (hM _ _)
    have h := (stage_correct (M := M.submatrix ρ ρ) hi (fun i j => hM (ρ i) (ρ j)) k 0 0).1
    rw [BirdDet.Spec.birdDetSpec_succ, neg_one_pow_eq_pow_mod_two]
    by_cases he : k % 2 = 0
    · simpa [det, he] using h
    · have ho : k % 2 = 1 := by omega
      simp only [Dense.Rep] at h
      simp [det, ho, Dense.Rep, Polynomial.ofCoeffList_map_neg, h]

-- A degree bound of zero loses the only nonzero coefficient of the one-entry matrix [X].
private example : Dense.Rep [0, 1] (Polynomial.X : Polynomial ℤ) ∧
    ¬ Dense.Rep (det (Equiv.refl (Fin 1)) 0 (fun _ _ => [0, 1]))
      (Polynomial.X : Polynomial ℤ) := by
  refine ⟨by simp [Dense.Rep, Polynomial.ofCoeffList_cons], fun h => ?_⟩
  have he := h.coeff 1
  simp [det, stage, initial, Dense.store] at he

end Cslib.Complexity.OCT.Determinant
