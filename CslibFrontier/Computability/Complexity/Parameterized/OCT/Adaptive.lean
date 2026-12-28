/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Solver
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeGuard

/-!
# A guarded compression trial for Odd Cycle Transversal

At a fixed schedule index the size test precedes preprocessing and SAT search.
An outer failure indicates that the guard failed or a required query timed out.
A completed trial returns the particular answer of the unrestricted search, including
its witness or its definite negative answer. The analysis uses a deadline that the
trial itself never reads.

## Main results

* `Cslib.Complexity.OCT.Adaptive.attempt_iff` characterizes completion by the reference trace.
* `Cslib.Complexity.OCT.Adaptive.attempt_spec` certifies completed answers and supplies a
  sufficient deadline under a bound on the SAT backend.

## References

Adapted from SiliconRaven's
[Adaptive.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Adaptive.lean).
-/

public section

namespace Cslib.Complexity.OCT.Adaptive

open SatSearch (SAT Covers)
open Counter (Width3)

/-- Sufficient fuel for one trial. The exponential allowance is used only in proofs.
The factor in the padded arity is the one in `Cslib.Complexity.OCT.Solver.search`. -/
@[expose] noncomputable def deadline (k I c e : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℕ :=
  let n := Rates.padded (23 * 102) (k + 1) i
  max 1 (max (Resources.base k I (Isolation.budget c k) i) ((n + 2) ^ (9 * e) * ⌈Real.exp (f n)⌉₊))

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] [DecidableRel G.inside]
  (hg : Network.Enumerates G) (p : Preprocess.Procedure) (lim : Fuel.Limited) (x : RestartInput)

/-- Try a single compression with a common fuel allowance for its SAT queries.
The input length can be the size of the whole graph even on a proper prefix. -/
def attempt : Option (Option (Iterative.Assignment W H)) :=
  if Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel then
    let Z := Preprocess.wrap p G hg
    let rs := Solver.regions G hg Z (x.k + 1) (Rates.block (x.k + 1) x.index)
    Fuel.run lim x.fuel G (fun u => List.mem_toFinset.mp (hg.wtotal.symm ▸ Finset.mem_univ u))
      (fun v => List.mem_toFinset.mp (hg.htotal.symm ▸ Finset.mem_univ v)) x.k
      (Rates.padded (23 * 102) (x.k + 1) x.index) rs
  else none

/-- Agreement on definite answers suffices, without any assumption on the speed of the
backend, the quality of the cut cover or the boundary size. -/
theorem attempt_iff (dec : SAT)
    (sound : ∀ n F, Width3 F → Covers F → ∀ b, lim x.fuel n F = some b → b = dec n F)
    (s : Option (Iterative.Assignment W H)) :
    let r := Solver.search G hg p dec x.k x.index
    attempt G hg p lim x = some s ↔
      Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel ∧
      s = r.answer ∧ ∀ q ∈ r.queries, (lim x.fuel q.arity q.formula).isSome = true := by
  simp only [attempt, Solver.search]
  split
  · rename_i h
    rw [and_iff_right h]
    exact Fuel.run_iff _ _ G _ _ _ _ _ dec sound s
  · rename_i h
    simp [h]

variable {p lim x}

/-- Any completed trial decides feasibility and returns a valid assignment on success.
The deadline guarantees completion if the backend answers promised queries within
its allowance, measured using their actual arities and clause counts. -/
theorem attempt_spec (hp : Preprocess.Spec p) {dec : SAT} (ok : SatSearch.Spec dec)
    (hm : Fintype.card W ≤ x.k + 1)
    (sound : ∀ n F, Width3 F → Covers F → ∀ b, lim x.fuel n F = some b → b = dec n F) :
    let a := attempt G hg p lim x
    (∀ s, a = some s → (s.isSome = true ↔ Solves G x.k) ∧
      ∀ w, s = some w → Iterative.Good G x.k w) ∧
    ∀ (e : ℕ) (f : ℕ → ℝ),
      (∀ n F, Width3 F → Covers F →
        (n + F.length + 2) ^ e * ⌈Real.exp (f n)⌉₊ ≤ x.fuel → (lim x.fuel n F).isSome = true) →
      deadline x.k x.inputLength x.c e f x.index ≤ x.fuel → a.isSome = true := by
  obtain ⟨hit, valid, _, bounds⟩ := Solver.search_spec G hg hp ok hm x.index
  have complete := attempt_iff G hg p lim x dec sound
  constructor
  · intro s hs
    rw [((complete s).mp hs).2.1]
    exact ⟨hit, valid⟩
  intro e f timely ht
  simp only [deadline, max_le_iff] at ht
  refine Option.isSome_iff_exists.mpr ⟨_, (complete _).mpr ⟨ht.2.1, rfl, ?_⟩⟩
  intro q hq
  obtain ⟨hn, hw, hc, _, hsize⟩ := bounds q hq
  apply timely q.arity q.formula hw hc
  generalize q.formula.length = len at hsize ⊢
  rw [hn]
  refine le_trans ?_ ht.2.2
  rw [pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize _)

end Cslib.Complexity.OCT.Adaptive
