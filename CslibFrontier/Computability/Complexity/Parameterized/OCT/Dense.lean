/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.CoeffList
import CslibFrontier.Foundations.Algebra.Polynomial.MonomialSums
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Fixed-length coefficient lists for polynomial determinants

Each arithmetic operation writes the coefficients through degree `d`, keeping
all `d + 1` positions even for a zero result. Input lists may have different
lengths. Positions beyond the end of a list read as zero.

## Main definitions

* `Cslib.Complexity.OCT.Dense.Rep` relates a coefficient list to its polynomial.
* `Cslib.Complexity.OCT.Dense.mul` computes the low coefficients by convolution.

## Main results

* `Cslib.Complexity.OCT.Dense.Rep.mul` proves exact multiplication when the product fits.
* `Cslib.Complexity.OCT.Dense.Rep.sum` requires a degree bound only on the final sum.

## References

Adapted from SiliconRaven's [OCT/Dense.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Dense.lean
-/

public section

namespace Cslib.Complexity.OCT.Dense

variable {R : Type*}

/-- A low-degree-first list represents a polynomial, allowing trailing zeros. -/
@[expose] def Rep [Semiring R] (A : List R) (p : Polynomial R) : Prop :=
  Polynomial.ofCoeffList A = p

/-- Store all coefficients from the constant term through degree `d`. -/
@[expose] def store (d : ℕ) (f : ℕ → R) : List R := (List.range (d + 1)).map f

/-- Even an all-zero output occupies every slot. -/
@[simp] theorem length_store (d : ℕ) (f : ℕ → R) : (store d f).length = d + 1 := by
  simp [store]

/-- Subtract the zero-extended lists through degree `d`. -/
@[expose] def sub [Zero R] [Sub R] (d : ℕ) (A B : List R) : List R :=
  store d fun k => A.getD k 0 - B.getD k 0

/-- Sum the zero-extended lists coefficient by coefficient through degree `d`. -/
@[expose] def sum [AddCommMonoid R] {α : Type*} (d : ℕ) (s : Finset α)
    (f : α → List R) : List R :=
  store d fun k => ∑ i ∈ s, (f i).getD k 0

/-- Convolve two coefficient lists through degree `d`. -/
@[expose] def mul [AddCommMonoid R] [Mul R] (d : ℕ) (A B : List R) : List R :=
  store d fun k => ∑ i ∈ Finset.range (k + 1), A.getD i 0 * B.getD (k - i) 0

namespace Rep

variable [Semiring R] {A B : List R} {p q : Polynomial R} {d : ℕ}

/-- Reading the represented polynomial at any index uses zero as the default. -/
theorem coeff (h : Rep A p) (k : ℕ) : A.getD k 0 = p.coeff k := by
  rw [← Polynomial.coeff_ofCoeffList, show Polynomial.ofCoeffList A = p from h]

/-- Storing a prefix suffices if it covers every possibly nonzero coefficient. -/
theorem store {f : ℕ → R} (hf : ∀ k ≤ d, f k = p.coeff k) (hd : p.natDegree ≤ d) :
    Rep (Dense.store d f) p := by
  have he : Dense.store d f = p.coeffsBelow (d + 1) :=
    List.map_congr_left fun k hk => hf k (Nat.le_of_lt_succ (List.mem_range.mp hk))
  rw [he]
  exact Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le hd)

/-- Bounded subtraction is exact whenever its result fits, even after cancellation. -/
theorem sub {S : Type*} [Ring S] {A B : List S} {p q : Polynomial S}
    (hA : Rep A p) (hB : Rep B q) (hd : (p - q).natDegree ≤ d) :
    Rep (Dense.sub d A B) (p - q) :=
  store (fun k _ => by simp only [hA.coeff, hB.coeff, Polynomial.coeff_sub]) hd

/-- A sum fits if its degree is bounded, regardless of the degrees of its summands. -/
theorem sum {α : Type*} {s : Finset α} {f : α → List R} {P : α → Polynomial R}
    (hf : ∀ i ∈ s, Rep (f i) (P i)) (hd : (∑ i ∈ s, P i).natDegree ≤ d) :
    Rep (Dense.sum d s f) (∑ i ∈ s, P i) := by
  refine store (fun k _ => ?_) hd
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).coeff k

/-- Convolution recovers the whole product if its degree is at most `d`. -/
theorem mul (hA : Rep A p) (hB : Rep B q) (hd : (p * q).natDegree ≤ d) :
    Rep (Dense.mul d A B) (p * q) := by
  refine store (fun k _ => ?_) hd
  simp only [hA.coeff, hB.coeff, Cslib.ForMathlib.Polynomial.coeff_mul_eq_sum_range]

end Rep

end Cslib.Complexity.OCT.Dense
