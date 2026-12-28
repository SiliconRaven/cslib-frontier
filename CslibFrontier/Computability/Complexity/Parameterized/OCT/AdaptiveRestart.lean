/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Solver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# A multitape scheduler for OCT restart trials

Try each scheduled block size at fuel one, then at fuel two, and so on. Only a timeout
advances the counter. The machine returns the first completed trial's word even if that
word is empty. The bound on each SAT call and the index witnessing the best tradeoff
enter the analysis only.

## Main results

* `Cslib.Complexity.OCT.Adaptive.restart` turns a polynomial-time trial meeting the OCT
  deadline into a single deterministic machine with a pointwise time bound.

## References

Adapted from SiliconRaven's
[OCT/TapeAdaptive.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeAdaptive.lean)
and [OCT/Quasi.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Quasi.lean).
-/

public section

namespace Cslib.Complexity.OCT.Adaptive

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Real

private lemma budget_bound (c : ℕ) :
    ∃ A : ℝ, ∀ k : ℕ, (Isolation.budget c k : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2) := by
  let z := (Nat.clog 2 (c + 2) : ℝ) + 10
  refine ⟨13 * z ^ 2 + 1, fun k => ?_⟩
  let v := Isolation.width c k
  let n := 13 * v * (v + 1)
  let x := log ((k : ℝ) + 3)
  have hx : 1 ≤ x := (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_three])
  have hv : v ≤ n := by unfold n; nlinarith only [Nat.zero_le v]
  have hall : Isolation.budget c k ≤ 2 ^ (n + 1) := by
    have hw := Isolation.width_spec (c := c) (k := k) le_rfl
    rw [Nat.add_comm _ 2] at hw
    exact (Nat.add_le_add_right (hw.trans (Nat.pow_le_pow_right (by decide) hv)) (2 ^ n)).trans
      (by rw [pow_succ, Nat.mul_two])
  have hv' : (v : ℝ) + 1 ≤ z * x := by
    have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (c+2))) hx
    have hclog : (Nat.clog 2 (k+2) : ℝ) ≤ 3 * x := by
      have h := Nat.clog_le_two_mul_logb (by decide : 1 < 2) (by omega : 2 ≤ k + 2)
      rw [Real.logb] at h
      push_cast at h
      have hl : log ((k : ℝ) + 2) ≤ x := log_le_log (by positivity) (by linarith)
      rw [← mul_div_assoc, le_div_iff₀ (log_pos (by norm_num))] at h
      have h2 : 2 ≤ 3 * log 2 := by linarith only [Real.log_two_gt_d9]
      linarith only [h, hl, mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (k + 2)))]
    unfold v Isolation.width z
    cast_linarith only [hh, hclog, hx]
  have hn : (↑(n+1) : ℝ) ≤ (13 * z ^ 2 + 1) * x ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hv' 2
    unfold n
    cast_nlinarith only [hx, hsq, Nat.cast_nonneg (α := ℝ) v]
  calc
    _ ≤ (2 : ℝ) ^ (n+1) := by exact_mod_cast hall
    _ ≤ exp 1 ^ (n+1) := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = exp (↑(n+1) : ℝ) := by rw [← exp_natCast_mul, mul_one]
    _ ≤ _ := exp_le_exp.mpr hn

variable {α : Type} {enc : α ↪ List Bool}

-- The state before trial j consists of the input and a unary counter. The empty
-- state signals termination to the loop combinator, independently of the answer word.
private theorem first_word (trial : α × ℕ → Option (List Bool))
    (ht : ComputableInPolyTime trial (encProd enc encUnary) (encSilentOption encBits))
    (hit : ∀ x, ∃ j, (trial (x, j)).isSome = true) :
    ∃ (answer : α → List Bool) (time space : α → ℕ) (c d : ℕ),
      ComputableInTimeAndSpace answer enc encBits time space ∧
      ∀ x, ∃ j, trial (x, j) = some (answer x) ∧
        (∀ m, (trial (x, m)).isSome = true → j ≤ m) ∧
        time x ≤ c * (j + 1) * (3 * (enc x).length + j + 3) ^ d := by
  let E := encSilentOption (encProd enc encUnary)
  let init (x : α) := some (x, 0)
  let step (s : Option (α × ℕ)) : Option (α × ℕ) :=
    s.elim none fun p => if (trial p).isSome then none else some (p.1, p.2 + 1)
  let fin (s : Option (α × ℕ)) := s.elim [] fun p => (trial p).getD []
  have hi : ComputableInPolyTime init enc E := by unfold init E; polytime
  have hs : ComputableInPolyTime step E E := by
    unfold step E
    polytime
  have hf : ComputableInPolyTime fin E encBits := by
    unfold fin E
    polytime
  let r (x : α) := Nat.find (hit x)
  have spec (x) : (trial (x, r x)).isSome = true := Nat.find_spec (hit x)
  have iter (x : α) (j : ℕ) (hj : j ≤ r x) : step^[j] (init x) = some (x, j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hn := Nat.find_min (hit x) (show j < r x from hj)
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp [step, hn]
  have hl (x) (j : ℕ) (hj : j ≤ r x) :
      (E (step^[j] (init x))).length ≤ 2 * (enc x).length + r x + 2 := by
    rw [iter x j hj]
    simp only [E, encSilentOption_some, List.length_cons, Encoding.length_encProd,
      encUnary_apply, List.length_replicate]
    omega
  have hne (x) (j : ℕ) (hj : j < r x) : E (step^[j + 1] (init x)) ≠ [] := by
    rw [iter x (j + 1) hj]
    exact List.cons_ne_nil _ _
  have hend (x) : E (step^[r x + 1] (init x)) = [] := by
    rw [Function.iterate_succ_apply', iter x _ le_rfl]
    simp [step, spec, E]
  obtain ⟨c, d, hm⟩ := exists_computableInTimeAndSpace_iterateWhile hi hs hf hl hne hend
  refine ⟨_, _, _, c, d, hm, fun x => ⟨r x, ?_, fun _ h => Nat.find_min' (hit x) h, ?_⟩⟩
  · rw [iter x _ le_rfl]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (spec x)
    simp [fin, hw]
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

-- For a successful trial of index i and fuel T, the first completion can occur
-- no later than position (T - 1) * period + i in the flattened schedule.
private lemma schedule_bound {k I T i j b d : ℕ} (hi : i ≤ Nat.log 2 (k + 1))
    (hk : k + 1 ≤ T) (hj : j ≤ (Nat.log 2 (k + 1) + 1) * (T - 1) + i) :
    b * (j + 1) * (3 * I + j + 3) ^ d ≤ (I + T + 2) ^ (b + 2 + 3 * d) := by
  let P := Nat.log 2 (k + 1) + 1
  let Q := I + T + 2
  have hp : P ≤ Q := by unfold P Q; have := Nat.log_le_self 2 (k + 1); omega
  have hq : 3 ≤ Q := by unfold Q; omega
  have hpos : 1 ≤ T := by omega
  have hj' : j + 1 ≤ Q ^ 2 := calc
    _ ≤ P * (T - 1) + P := by unfold P; omega
    _ = P * T := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    _ ≤ Q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hp (by unfold Q; omega)
  have hlen : 3 * I + j + 3 ≤ Q ^ 3 := by
    have hI : 3 * (I + 1) ≤ Q ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hq (by unfold Q; omega)
    have h := Nat.mul_le_mul_left (Q ^ 2) hq
    rw [pow_succ]
    omega
  have hb : b ≤ Q ^ b := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hb hj') (Nat.pow_le_pow_left hlen _)

/-- Run the unary index and fuel schedule on a fixed multitape machine. The parameter
itself is read in binary. The trial must be polynomial-time on the input paired with
a framed pair of unary operands, and must finish at its deadline. Only the proof uses
the SAT exponent `f`, its polynomial degree `e` and the isolation scale `c`.

The output is the word of a completed trial. The exponent in the pointwise time bound
is sublinear for sublinear `f` by `Cslib.Complexity.OCT.Premises.joint_sublinear`. -/
theorem restart {k : α → ℕ} (hk : ComputableInPolyTime k enc encNat)
    {trial : α → ℕ → ℕ → Option (List Bool)}
    (ht : ComputableInPolyTime (fun p : α × ℕ × ℕ => trial p.1 p.2.1 p.2.2)
      (encProd enc (encProd encUnary encUnary)) (encSilentOption encBits))
    {c e : ℕ} {f : ℕ → ℝ}
    (hf : ∀ x i, i ≤ Nat.log 2 (k x + 1) → 0 ≤ f (Rates.padded Reduction.paddingFactor (k x + 1) i))
    (ready : ∀ x i, i ≤ Nat.log 2 (k x + 1) →
      (trial x i (Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
        Reduction.paddingFactor e f i)).isSome = true) :
    let D := Premises.thresholdDegree Reduction.paddingFactor e
    ∃ (answer : α → List Bool) (time space : α → ℕ) (A : ℝ) (a : ℕ),
      ComputableInTimeAndSpace answer enc encBits time space ∧
      ∀ x, (∃ i ≤ Nat.log 2 (k x + 1), ∃ t ≥ 1, trial x i t = some (answer x)) ∧
        (time x : ℝ) ≤ ((enc x).length + 2 : ℝ) ^ ((3 * D + 5) * a) *
          (2 : ℝ) ^ ((a : ℝ) * Premises.joint A D Reduction.paddingFactor f (k x)) := by
  let period (x : α) := Nat.log 2 (k x + 1) + 1
  let test (p : α × ℕ) := trial p.1 (p.2 % period p.1) (p.2 / period p.1 + 1)
  have hp : ComputableInPolyTime period enc encUnary :=
    unary_add' (binary_log_two.comp (binary_add' hk (const 1))) (const 1)
  have htest : ComputableInPolyTime test (encProd enc encUnary) (encSilentOption encBits) := by
    unfold test
    apply ht.comp' (g := fun p : α × ℕ => (p.1, p.2 % period p.1, p.2 / period p.1 + 1))
    polytime
  have hit (x : α) (i : ℕ) (hi : i ≤ Nat.log 2 (k x + 1)) :
      let T := Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
        Reduction.paddingFactor e f i
      (test (x, period x * (T - 1) + i)).isSome = true := by
    intro T
    have hp' : 0 < period x := Nat.succ_pos _
    have hi' : i < period x := Nat.lt_succ_of_le hi
    have hpos : 1 ≤ T := le_max_left ..
    simpa only [test, Nat.mul_add_mod, Nat.mod_eq_of_lt hi', Nat.mul_add_div hp',
      Nat.div_eq_of_lt hi', Nat.add_zero, Nat.sub_add_cancel hpos] using ready x i hi
  obtain ⟨ans, time, space, b, d, hm, spec⟩ :=
    first_word test htest (fun x => ⟨_, hit x 0 (Nat.zero_le _)⟩)
  obtain ⟨A, hA⟩ := budget_bound c
  refine ⟨ans, time, space, A, b + 2 + 3 * d, hm, fun x => ?_⟩
  obtain ⟨j, hj, first, htime⟩ := spec x
  refine ⟨⟨_, Nat.le_of_lt_succ (Nat.mod_lt j (Nat.succ_pos _)), _, Nat.succ_pos _, hj⟩, ?_⟩
  obtain ⟨i, hi, hb⟩ := Premises.restart_budget (I := (enc x).length) (e := e)
    (a := b + 2 + 3 * d) (hf x) (hA (k x))
  have hT : k x + 1 ≤ Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
      Reduction.paddingFactor e f i := by
    apply le_max_of_le_right
    apply le_max_of_le_left
    have hpow : 0 < 2 ^ Rates.block (k x + 1) i := Nat.pow_pos (by decide)
    dsimp [Resources.base]
    omega
  exact (Nat.cast_le.mpr (htime.trans (schedule_bound hi hT (first _ (hit x i hi))))).trans hb

end Cslib.Complexity.OCT.Adaptive
