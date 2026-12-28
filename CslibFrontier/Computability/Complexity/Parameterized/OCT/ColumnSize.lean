/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MonomialTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Bit length of an ordered shadow column

Two linear forms contribute at each level. Bound the coefficient norm of each
form by its number of variables times a bound for one input, then apply the
column norm estimate. The number of rows enters only once, when storing the
whole column alongside the unary degree.

## Main results

* `Cslib.Complexity.OCT.Coefficients.column_lookup` recovers a typed row from
  its multiplicity key, even when the stored coefficient list is empty.
* `Cslib.Complexity.OCT.Coefficients.column_size` bounds the encoded length of
  the degree and the entire column, including keys and padded coefficients.
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Polynomial Shadow Turing.MultiTapeTM

variable {U S : Type*} [DecidableEq S] {n j : ℕ}

/-- A pair of lists of signed binary coefficients, framing the first list before
appending the second. Both lists keep their original padding. -/
abbrev encFormPair : (List ℤ × List ℤ) ↪ List Bool :=
  encProd (encList encIntBin) (encList encIntBin)

/-- A pair in the Cartesian product of the two multiplicity enumerations. -/
abbrev Key := List ℕ × List ℕ

/-- Frame the left list of unary multiplicities, then append the right list. -/
abbrev encKey : Key ↪ List Bool := encProd (encList encUnary) (encList encUnary)

/-- A framed list of entries, each a framed key followed by a list of signed binary integers. -/
abbrev encColumn : List (Key × List ℤ) ↪ List Bool :=
  encList (encProd encKey (encList encIntBin))

/-- The two multiplicity vectors in the given variable order. -/
@[expose] def rowCode (e : Fin n ≃ S) (r : Row S S j) : Key :=
  (code (List.ofFn e) r.1, code (List.ofFn e) r.2)

variable [Fintype S]

/-- Store one coefficient list per monomial pair in the order of the two enumerations.
The key precedes its coefficient list, including all trailing zeros. -/
@[expose] def column (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ) (j : ℕ)
    (us : List U) : List (Key × List ℤ) :=
  let xs := List.ofFn e
  (monomials xs j ×ˢ monomials xs j).map fun r => (rowCode e r, build xs xs d a b j us r)

/-- Reading any row by its multiplicities recovers the entire list, including padding. -/
theorem column_lookup (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ) (us : List U)
    (r : Row S S j) :
    (column e d a b j us).lookup (rowCode e r) =
      some (build (List.ofFn e) (List.ofFn e) d a b j us r) := by
  let xs := List.ofFn e
  let rows := monomials xs j ×ˢ monomials xs j
  have hx (s : S) : s ∈ xs := List.mem_ofFn.mpr (e.surjective s)
  have hr : r ∈ rows := List.mem_product.mpr ⟨mem_monomials hx _, mem_monomials hx _⟩
  have hi : Function.Injective (rowCode e (j := j)) :=
    (code_injective hx).prodMap (code_injective hx)
  simpa only [List.map_map, Function.comp_def, List.lookup_graph (fun q => q) hr, Option.map_some,
    column] using List.lookup_map_of_injective hi (build xs xs d a b j us)
      (rows.map fun q => (q, q)) r

/-- The encoded length is at most the number of stored positions times a bound
linear in the degree of the monomial and in the input bit budget per variable. -/
private theorem coeff_size {B : ℕ}
    {a b : U → S → List ℤ}
    (ha : ∀ u i, (encList encIntBin (a u i)).length ≤ B)
    (hb : ∀ u i, (encList encIntBin (b u i)).length ≤ B)
    (us : List U) (r : Row S S j) {z : List ℤ}
    (hz : ofCoeffList z =
      Shadow.coeff (fun u i => ofCoeffList (a u i)) (fun u i => ofCoeffList (b u i)) j us r) :
    (encList encIntBin z).length ≤
      z.length * (2 * (2 * (Fintype.card S + 2 * B) * j + 2) + 1) := by
  have factor (v : U → S → List ℤ) (hv : ∀ u i, (encList encIntBin (v u i)).length ≤ B)
      (u : U) : ∑ i, (ofCoeffList (v u i)).coeffNorm1 ≤ 2 ^ (Fintype.card S + 2 * B) := by
    calc
      _ ≤ ∑ _i : S, 2 ^ (2 * B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeffNorm1_ofCoeffList]
        exact (polyNorm1_le_two_pow_encList _).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (hv u i)))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_add]
        exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply length_encList_encIntBin_le_of_polyNorm1_le
  rw [polyNorm1, ← coeffNorm1_ofCoeffList, hz]
  have h := coeff_norm (a := fun u i => ofCoeffList (a u i)) (b := fun u i => ofCoeffList (b u i))
    (factor a ha) (factor b hb) j us
  rw [← pow_add, ← two_mul, ← pow_mul] at h
  refine le_trans ?_ h
  apply Finset.single_le_sum _ (Finset.mem_univ r)
  exact fun _ _ => Nat.zero_le _

/-- Encoded state size allowance for `n` variables, input degree `d`, and level `j`.
Here `B` bounds both the individual input lengths and the number of monomials. -/
abbrev columnSizeBound (n d j B : ℕ) : ℕ :=
  let L := n * (2 * j + 1)
  let V := (j * (d + d) + 1) * (2 * (2 * (n + 2 * B) * j + 2) + 1)
  2 * j + 1 + B * B * (2 * (2 * (2 * L + 1 + L) + 1 + V) + 1)

/-- A common bound for each input word and the number of monomials controls the
size of the state at degree `j`. Both input families have degree at most `d`, so
the stored coefficient lists represent the corresponding polynomial entries. -/
theorem column_size {d B : ℕ} (e : Fin n ≃ S) {a b : U → S → List ℤ}
    (ha : ∀ u i, (encList encIntBin (a u i)).length ≤ B)
    (hb : ∀ u i, (encList encIntBin (b u i)).length ≤ B)
    (hda : ∀ u i, (ofCoeffList (a u i)).natDegree ≤ d)
    (hdb : ∀ u i, (ofCoeffList (b u i)).natDegree ≤ d)
    (hB : (n + j - 1).choose j ≤ B) (us : List U) :
    (encProd encUnary encColumn (j, column e d a b j us)).length ≤ columnSizeBound n d j B := by
  unfold columnSizeBound
  let L := n * (2 * j + 1)
  let xs := List.ofFn e
  have hx (x : S) : x ∈ xs := List.mem_ofFn.mpr (e.surjective x)
  have hm : (monomials xs j).length ≤ B := by
    rw [← length_codes, codes_eq e, List.length_map] at hB
    exact hB
  have hcode (r : Sym S j) : (encList encUnary (code xs r)).length ≤ L := by
    simpa only [xs, L, List.length_ofFn] using length_encList_code_le xs r
  simp only [Encoding.length_encProd, encUnary_apply, List.length_replicate]
  apply Nat.add_le_add_left
  apply length_encList_le_mul
  · rw [column, List.length_map, List.length_product]
    exact Nat.mul_le_mul hm hm
  intro entry hentry
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hentry
  simp only [Encoding.length_encProd, encKey, rowCode]
  apply Nat.add_le_add
  · gcongr
    all_goals exact hcode _
  have hz := coeff_size ha hb us r (build_spec xs xs hx hx hda hdb j us r)
  rw [← Fintype.card_congr e, Fintype.card_fin] at hz
  exact hz.trans (Nat.mul_le_mul_right _ (length_build_le xs xs d a b j us r))

end Cslib.Complexity.OCT.Coefficients
