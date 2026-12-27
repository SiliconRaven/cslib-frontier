/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapePoly

/-!
# Bounded iteration with a unary stack counter

A separate register holds the countdown. Each round executes a loop test, a pop and one
invocation of the step program. The final empty test runs even when the count is zero.
The size hypotheses cover only states on which the step program actually runs.

## Main results

* `Cslib.Complexity.OCT.Stack.Poly.iterate` composes a trajectory of polynomially bounded states.
* `Cslib.Complexity.OCT.Stack.Poly.ascend` provides the initial input and the increasing index.
* `Cslib.Complexity.OCT.Stack.Poly.descend` provides indices in the opposite order.

## References

Adapted from SiliconRaven's [OCT/TapeLoop.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeLoop.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

open Turing.MultiTapeTM (encUnary encUnary_apply PolyBounded)

/-- An input and the index of a step actually taken for that input. -/
abbrev LoopIndex {X : Type*} (n : X → ℕ) := {z : X × ℕ // z.2 < n z.1}

variable {X : Type*} {src : X → Bits} {n : X → ℕ} {F : X → ℕ → Bits}

private theorem countdown_run {B : X → ℕ}
    (step : Computes (fun z : LoopIndex n => F z.val.1 (z.val.2 + 1))
      (fun z => F z.val.1 z.val.2) (fun z => B z.val.1)) :
    Computes (fun x => pack (encUnary (n x)) (F x (n x))) (fun x => F x 0)
      (fun x => 12 * n x + 8 + ((B x + 2) * n x + 1)) := by
  obtain ⟨R, fin, dec, r, p, go⟩ := step
  let i : R ⊕ Bool := .inl r
  let j : R ⊕ Bool := .inr false
  let h : R ⊕ Bool := .inr true
  let body := Cmd.seq (.pop j) (rename p Sum.inl)
  refine ⟨R ⊕ Bool, inferInstance, inferInstance, i,
    .seq (unpack i j h) (.loop j body), fun x => ?_⟩
  let st (k : ℕ) (a : Bits) : Store (R ⊕ Bool) :=
    Sum.elim (solo r a) (solo false (encUnary k))
  have runs (k : ℕ) (hk : k ≤ n x) :
      Within (.loop j body) (st k (F x k)) (solo i (F x 0)) ((B x + 2) * k + 1) := by
    induction k with
    | zero =>
      have e : st 0 (F x 0) = solo i (F x 0) := by
        funext a
        cases a <;> simp [st, i, solo, Function.update_apply]
      rw [e]
      exact ⟨1, le_rfl, .done (by simp [solo, i, j])⟩
    | succ k ih =>
      have pop : Exec (.pop j) (st (k + 1) (F x (k + 1))) (st k (F x (k + 1))) 1 := by
        convert Exec.pop (st (k + 1) (F x (k + 1))) j using 1
        funext a
        cases a with
        | inl a => simp [st, j]
        | inr a => cases a <;> simp [st, j, solo, List.replicate_succ]
      obtain ⟨t, ht, ht'⟩ := (go ⟨(x, k), hk⟩).inl (solo false (encUnary k))
      obtain ⟨u, hu, hu'⟩ := ih (by omega)
      change t ≤ B x at ht
      refine ⟨1 + (1 + t) + u, by rw [Nat.mul_succ]; omega,
        .more (by simp [st, j, solo, List.replicate_succ]) (.seq pop ht') hu'⟩
  let s := solo i (pack (encUnary (n x)) (F x (n x)))
  have start : Within (unpack i j h) s (st (n x) (F x (n x))) (12 * n x + 8) := by
    have e : update (update s i (F x (n x))) j (encUnary (n x)) =
        st (n x) (F x (n x)) := by
      funext a
      cases a <;> simp [s, st, i, j, solo, Function.update_apply]
    rw [← e]
    simpa only [encUnary_apply, List.length_replicate] using
      unpack_run s (i := i) (j := j) (h := h)
        (by simp [j, h]) (by simp [s, solo, h, i]) (by simp [s, solo, j, i])
        (a := encUnary (n x)) (b := F x (n x)) (by simp [s, solo])
  exact start.seq (runs (n x) le_rfl)

private theorem countdown
    (init : Poly src (fun x => pack (encUnary (n x)) (F x (n x))))
    (step : Poly (fun z : LoopIndex n => F z.val.1 (z.val.2 + 1))
      (fun z => F z.val.1 z.val.2))
    {d : ℕ} (size : ∀ x i, i < n x → (F x (i + 1)).length ≤ ((src x).length + 2) ^ d) :
    Poly src (fun x => F x 0) := by
  obtain ⟨a, ha⟩ := init.size
  obtain ⟨b, hb⟩ := init
  obtain ⟨c, hc⟩ := step
  let w x := (src x).length + 1
  let B x := ((w x + 1) ^ d + 2) ^ c
  have cap (z : LoopIndex n) :
      ((F z.val.1 (z.val.2 + 1)).length + 2) ^ c ≤ B z.val.1 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (size _ _ z.property) 2) c
  have hn : ∀ x, n x ≤ (w x + 1) ^ a := by
    intro x
    have h := ha x
    change n x ≤ ((src x).length + 2) ^ a
    enc_len [pack] at h ⊢
  have run := hb.trans (countdown_run (B := B) (hc.mono cap))
  have p : PolyBounded w (fun x => (w x + 1) ^ b +
      (12 * n x + 8 + ((B x + 2) * n x + 1))) := by
    unfold B
    growth_poly [hn]
  obtain ⟨k, e, bound⟩ := p.exists_le
  exact run.poly (c := k) (d := e) bound

/-- Iterate a uniform step along a trajectory. The step only receives the
current state and is required to work only on reachable, nonfinal states. -/
theorem Poly.iterate
    (init : Poly src (fun x => pack (encUnary (n x)) (F x 0)))
    (step : Poly (fun z : LoopIndex n => F z.val.1 z.val.2)
      (fun z => F z.val.1 (z.val.2 + 1)))
    {d : ℕ} (size : ∀ x i, i < n x → (F x i).length ≤ ((src x).length + 2) ^ d) :
    Poly src (fun x => F x (n x)) := by
  let rev (z : LoopIndex n) : LoopIndex n :=
    ⟨(z.val.1, n z.val.1 - (z.val.2 + 1)), by have := z.property; dsimp; omega⟩
  apply countdown (F := fun x i => F x (n x - i)) (n := n) (d := d)
  · simpa only [Nat.sub_self] using init
  · apply (step.reindex rev).congr (fun _ => rfl)
    intro z
    dsimp [rev]
    have := z.property
    congr 1
    omega
  · intro x i hi
    exact size x _ (by omega)

private def indexed (src : X → Bits) (F : X → ℕ → Bits) (x : X) (i : ℕ) :=
  pack (pack (src x) (encUnary i)) (F x i)

private theorem indexed_size (count : Poly src (fun x => encUnary (n x)))
    (d : ℕ) : ∃ e, ∀ x i, i ≤ n x → (F x i).length ≤ ((src x).length + 2) ^ d →
      (indexed src F x i).length ≤ ((src x).length + 2) ^ e := by
  obtain ⟨a, ha⟩ := count.size
  let m := max 1 (max d a)
  refine ⟨3 + m, fun x i hi hf => ?_⟩
  let q := (src x).length + 2
  have hq : 2 ≤ q := by unfold q; omega
  have raise (c : ℕ) (hc : c ≤ m) : q ^ c ≤ q ^ m :=
    Nat.pow_le_pow_right (by omega) hc
  have hn : n x + 2 ≤ q ^ m := by
    simpa using (ha x).trans (raise a (by unfold m; omega))
  have hs : q ≤ q ^ m := by simpa using raise 1 (by unfold m; omega)
  have hv := hf.trans (raise d (by unfold m; omega))
  calc
    _ ≤ 8 * q ^ m := by
      enc_len [indexed, pack]
    _ ≤ q ^ 3 * q ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3)
    _ = q ^ (3 + m) := (pow_add ..).symm

private theorem unary_push (m : X → ℕ) :
    Poly (fun x => encUnary (m x)) (fun x => encUnary (m x + 1)) := by
  refine ⟨1, Unit, inferInstance, inferInstance, (), .push () true, fun x => ⟨2, by simp, ?_⟩⟩
  simpa [solo, List.replicate_succ] using
    Exec.push (solo () (encUnary (m x))) () true

private theorem unary_pop (m : X → ℕ) :
    Poly (fun x => encUnary (m x + 1)) (fun x => encUnary (m x)) := by
  refine ⟨0, Unit, inferInstance, inferInstance, (), .pop (), fun x => ⟨1, le_rfl, ?_⟩⟩
  simpa [solo, List.replicate_succ] using
    Exec.pop (solo () (encUnary (m x + 1))) ()

/-- Ascending indexed iteration. The step receives the original input,
a unary index i and state i, and returns state i + 1. -/
theorem Poly.ascend
    (count : Poly src (fun x => encUnary (n x)))
    (init : Poly src (fun x => F x 0))
    (step : Poly (fun z : LoopIndex n =>
      pack (pack (src z.val.1) (encUnary z.val.2)) (F z.val.1 z.val.2))
      (fun z => F z.val.1 (z.val.2 + 1)))
    {d : ℕ} (size : ∀ x i, i < n x → (F x i).length ≤ ((src x).length + 2) ^ d) :
    Poly src (fun x => F x (n x)) := by
  obtain ⟨e, he⟩ := indexed_size (F := F) count d
  have run : Poly src (fun x => indexed src F x (n x)) := by
    apply Poly.iterate (n := n) (F := indexed src F) (d := e)
    · exact count.pair (((Poly.refl src).pair (Poly.constant src [])).pair init)
    · have h := Poly.refl (fun z : LoopIndex n => indexed src F z.val.1 z.val.2)
      exact (h.left.left.pair
        (h.left.right.trans (unary_push (fun z : LoopIndex n => z.val.2)))).pair step
    · exact fun x i hi => he x i hi.le (size x i hi)
  exact run.right

/-- Descending indexed iteration. At index i the step receives the original
input, unary i and state i + 1, and returns state i. -/
theorem Poly.descend
    (count : Poly src (fun x => encUnary (n x)))
    (init : Poly src (fun x => F x (n x)))
    (step : Poly (fun z : LoopIndex n =>
      pack (pack (src z.val.1) (encUnary z.val.2)) (F z.val.1 (z.val.2 + 1)))
      (fun z => F z.val.1 z.val.2))
    {d : ℕ} (size : ∀ x i, i < n x → (F x (i + 1)).length ≤ ((src x).length + 2) ^ d) :
    Poly src (fun x => F x 0) := by
  obtain ⟨e, he⟩ := indexed_size (F := F) count d
  have run : Poly src (fun x => indexed src F x 0) := by
    apply countdown (n := n) (F := indexed src F) (d := e)
    · exact count.pair (((Poly.refl src).pair count).pair init)
    · have h := Poly.refl (fun z : LoopIndex n => indexed src F z.val.1 (z.val.2 + 1))
      have k := h.left.left.pair (h.left.right.trans (unary_pop (fun z : LoopIndex n => z.val.2)))
      exact k.pair ((k.pair h.right).trans step)
    · exact fun x i hi => he x (i + 1) hi (size x i hi)
  exact run.right

end Cslib.Complexity.OCT.Stack
