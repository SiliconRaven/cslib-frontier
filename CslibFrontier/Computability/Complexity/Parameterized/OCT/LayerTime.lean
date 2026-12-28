/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Layers
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnSize
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.Product
import CslibFrontier.Tactic.PolyTime

/-!
# Computing one layer of the OCT shadow selector

The caller supplies tagged lists of input forms in candidate order. Compute the
coefficient tables and read the row of one candidate in the column of another.
Run the integer pivot scan in the prescribed order, retaining one copy of each
selected tag.

## Main results

* `Cslib.Complexity.OCT.Layers.exists_computableInPolyTime_succ` gives a
  duplicate-free enumeration of precisely the next layer.
-/

public section

namespace Cslib.Complexity.OCT.Layers

open Polynomial Coefficients Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Compute the next layer from the tagged input forms of its candidates.
The output list represents the selected family without repetitions. No order
on the output is required, but the order of the input fixes pivot ties. -/
theorem exists_computableInPolyTime_succ {α β : Type} {enc : α ↪ List Bool} {tagEnc : β ↪ List Bool}
    {S U : α → Type} [∀ x, DecidableEq (S x)] [∀ x, Fintype (S x)]
    [∀ x, LinearOrder (U x)] [∀ x, Fintype (U x)] {n j d B : α → ℕ}
    (e : ∀ x, Fin (n x) ≃ S x) (tag : ∀ x, Finset (U x) ↪ β)
    (a b : ∀ x, U x → S x → List ℤ)
    (hn : ComputableInPolyTime n enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hB : PolyBounded (fun x => (enc x).length) B)
    (ha : ∀ x u i, (encList encIntBin (a x u i)).length ≤ B x)
    (hb : ∀ x u i, (encList encIntBin (b x u i)).length ≤ B x)
    (hda : ∀ x u i, (ofCoeffList (a x u i)).natDegree ≤ d x)
    (hdb : ∀ x u i, (ofCoeffList (b x u i)).natDegree ≤ d x)
    (hc : ∀ x, ∀ k ≤ j x + 1, (n x + k - 1).choose k ≤ B x) :
    let xs := fun x => List.ofFn (e x)
    let layer := fun x => Layers.layer (xs x) (xs x) (d x) (a x) (b x)
    let candidates := fun x => Layers.columns (layer x (j x)).upShadow
    ComputableInPolyTime (fun x => (candidates x).map fun Y =>
      (tag x Y, (Y.sort (· ≤ ·)).map fun u => List.ofFn fun i => (a x u (e x i), b x u (e x i))))
      enc (encList (encProd tagEnc (encList (encList encFormPair)))) →
    ∃ ys : ∀ x, List (Finset (U x)),
      ComputableInPolyTime (fun x => (ys x).map (tag x)) enc (encList tagEnc) ∧
      ∀ x, (ys x).Nodup ∧ (ys x).toFinset = layer x (j x + 1) := by
  intro xs layer candidates hrows
  have sizes (x : α) (Y : Finset (U x)) (h : Y ∈ candidates x) : Y.card = j x + 1 := by
    have hx (v : S x) : v ∈ xs x := List.mem_ofFn.mpr ((e x).surjective v)
    have hs : (layer x (j x) : Set (Finset (U x))).Sized (j x) := by
      unfold layer
      rw [layer_eq _ _ hx hx (hda x) (hdb x)]
      exact fun Z hz => (Shadow.layer_spec _ _ _ _).2.1 Z hz
    exact hs.upShadow (show Y ∈ (layer x (j x)).upShadow by
      simpa only [candidates, (columns_spec _).2] using List.mem_toFinset.mpr h)
  let table (x : α) (Y : Finset (U x)) :=
    (tag x Y, column (e x) (d x) (a x) (b x) (j x + 1) (Y.sort (· ≤ ·)))
  have ht := computableInPolyTime_columns (j := fun x => j x + 1) e (fun x => tag x)
    a b candidates hn hd hB ha hb hda hdb hc sizes hrows
  let ms (x : α) := monomials (xs x) (j x + 1)
  let rs (x : α) := ms x ×ˢ ms x
  let entry := encProd (encProd tagEnc encColumn) encKey
  let key (x : α) := Prod.map (table x) (rowCode (e x) (j := j x + 1))
  let read (_ : α) (p q : (β × List (Key × List ℤ)) × Key) := (p.1.2.lookup q.2).getD []
  have hk := unary_add' hj (const 1)
  have hm := computableInPolyTime_codes hn hk hB hc
  have hr : ComputableInPolyTime (fun x => (rs x).map (rowCode (e x))) enc (encList encKey) := by
    have hp : ComputableInPolyTime (fun x => codes (n x) (j x + 1) ×ˢ codes (n x) (j x + 1))
        enc (encList encKey) := by
      simp only [SProd.sprod, List.product]
      polytime
    simp only [codes_eq (e _), ForMathlib.List.product_map_map] at hp
    exact hp
  have hsteps : ComputableInPolyTime (fun x => (rs x).toFinset.card) enc encUnary := by
    have nd (x : α) : (ms x).Nodup := nodup_monomials _ _
    have counts (x : α) : (rs x).toFinset.card = (rs x).length :=
      List.toFinset_card_of_nodup ((nd x).product (nd x))
    simpa only [List.length_map, counts] using length_list' hr
  have hkeys : ComputableInPolyTime (fun x => (candidates x ×ˢ rs x).map (key x))
      enc (encList entry) := by
    change ComputableInPolyTime (fun x => (candidates x).map (table x)) enc
      (encList (encProd tagEnc encColumn)) at ht
    simp only [key, ← ForMathlib.List.product_map_map]
    simp only [SProd.sprod, List.product]
    polytime
  have hread : ComputableInPolyTime
      (fun p => read p.1 p.2.1 p.2.2) (encProd enc (encProd entry entry)) (encList encIntBin) := by
    have h := snd enc (encProd entry entry)
    exact (listLookup_with h.fst'.fst'.snd' h.snd'.snd').optionGetDWithInput (const [])
  obtain ⟨ys, hy, he⟩ := Pivot.exists_computableInPolyTime_run
    (fun x (Y : Finset (U x)) => build (xs x) (xs x) (d x) (a x) (b x) (j x + 1) (Y.sort (· ≤ ·)))
    (fun x => candidates x ×ˢ rs x) key hsteps (unary_mul' hk (unary_add' hd hd)) hkeys
    (read := read) hread (fun _ _ _ _ _ => by
      simp only [key, Prod.map, table, read, column_lookup, Option.getD_some, xs])
  refine ⟨fun x => ((ys x).map Prod.fst).dedup, ?_, fun x => ⟨List.nodup_dedup _, ?_⟩⟩
  · classical
    simp only [← List.dedup_map_of_injective (tag _).injective]
    apply ComputableInPolyTime.dedup
    simpa only [List.map_map, Function.comp_def, key, Prod.map, table] using
      mapWithInput (f := fun _ p => p.1.1) hy (snd enc entry).fst'.fst'
  · unfold layer
    rw [List.toFinset_dedup, layer_succ]
    exact (he x).2

end Cslib.Complexity.OCT.Layers
