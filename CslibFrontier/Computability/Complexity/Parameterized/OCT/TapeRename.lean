/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Stack

/-!
# Injective register renaming for bit-stack programs

An embedding reserves some registers for one program. All registers outside its image
retain their contents, so programs can share a data register and use disjoint scratch space.

## Main results

* `Cslib.Complexity.OCT.Stack.Exec.rename` preserves the exact step count.
* `Cslib.Complexity.OCT.Stack.Within.embedAt` runs a program on a designated register.

## References

Adapted from SiliconRaven's [OCT/TapeRename.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeRename.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

variable {R : Type*} {S : Type*} {W : Type*}

/-- Relabel the register operands of a command. -/
def rename (p : Cmd R) (e : R → S) : Cmd S :=
  match p with
  | .skip => .skip
  | .push i b => .push (e i) b
  | .pop i => .pop (e i)
  | .seq a b => .seq (rename a e) (rename b e)
  | .branch i a b c => .branch (e i) (rename a e) (rename b e) (rename c e)
  | .loop i a => .loop (e i) (rename a e)

private theorem rename_pick (q : Option Bool) (a b c : Cmd R) (e : R → S) :
    rename (pick q a b c) e = pick q (rename a e) (rename b e) (rename c e) := by
  cases q with
  | none => rfl
  | some d => cases d <;> rfl

variable {e : R → S} {p : Cmd R}
  {s t : Store R} {s' t' : Store S} {n : ℕ}

private theorem extend_eq (he : Function.Injective e) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Function.extend e t s' = t' := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [he.extend_apply, ht]
  · rw [Function.extend_apply' _ _ j hj, frame j (fun i h => hj ⟨i, h⟩)]

variable [DecidableEq R] [DecidableEq S]

private theorem exec_extend (h : Exec p s t n) (he : Function.Injective e) (u : Store S) :
    Exec (rename p e) (Function.extend e s u) (Function.extend e t u) n := by
  induction h with
  | skip => exact .skip _
  | push s i b =>
    simpa [rename, he.extend_update, he.extend_apply] using
      Exec.push (Function.extend e s u) (e i) b
  | pop s i =>
    simpa [rename, he.extend_update, he.extend_apply] using Exec.pop (Function.extend e s u) (e i)
  | seq _ _ ih ig => exact .seq ih ig
  | branch _ ih =>
    apply Exec.branch
    simpa [he.extend_apply, rename_pick] using ih
  | done hi => exact .done (by simpa [he.extend_apply] using hi)
  | more hi _ _ ih ig => exact .more (by simpa [he.extend_apply] using hi) ih ig

/-- Transport an execution across an injection, framing the other registers. -/
theorem Exec.rename (h : Exec p s t n) (he : Function.Injective e)
    (hs : ∀ i, s' (e i) = s i) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Exec (Stack.rename p e) s' t' n := by
  have run := exec_extend h he s'
  rw [extend_eq he hs (fun _ _ => rfl), extend_eq he ht frame] at run
  exact run

/-- Transport a bounded run, preserving both its frame and its step bound. -/
theorem Within.rename (h : Within p s t n) (he : Function.Injective e)
    (hs : ∀ i, s' (e i) = s i) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Within (Stack.rename p e) s' t' n := by
  obtain ⟨k, hk, run⟩ := h
  exact ⟨k, hk, run.rename he hs ht frame⟩

/-- Run a program on the left set of registers, leaving the right set untouched. -/
theorem Within.inl [DecidableEq W] (h : Within p s t n) (u : Store W) :
    Within (Stack.rename p Sum.inl) (Sum.elim s u) (Sum.elim t u) n := by
  refine h.rename Sum.inl_injective (fun _ => rfl) (fun _ => rfl) ?_
  rintro (i | j) hj
  · exact (hj i rfl).elim
  · rfl

/-- Use a renamed program on a single data register with empty scratch registers. -/
theorem Within.rename_solo {r : R} {a b : Bits} (h : Within p (solo r a) (solo r b) n)
    (he : Function.Injective e) (ha : s' (e r) = a) (hempty : ∀ i, i ≠ r → s' (e i) = []) :
    Within (Stack.rename p e) s' (update s' (e r) b) n := by
  apply h.rename he
  · intro i
    by_cases hi : i = r <;> simp [solo, hi, ha, hempty]
  · intro i
    by_cases hi : i = r <;> simp [solo, hi, he.eq_iff, hempty]
  · intro j hj
    exact Function.update_of_ne (hj r).symm _ _

/-- Route the input/output register to an existing target and reserve the
right summand for this program's scratch registers. -/
@[expose] def embedAt (r : R) (target : W) (i : R) : W ⊕ R :=
  if i = r then .inl target else .inr i

/-- The designated register is mapped to the existing target. -/
@[simp] theorem embedAt_self (r : R) (target : W) : embedAt r target r = .inl target := by
  simp [embedAt]

/-- Routing just the designated register to the left preserves distinctness. -/
theorem embedAt_injective (r : R) (target : W) : Function.Injective (embedAt r target) := by
  intro i j
  by_cases hi : i = r <;> by_cases hj : j = r <;> simp [embedAt, hi, hj]

/-- Run on the target register, using only the other indices of the right summand as scratch. -/
theorem Within.embedAt [DecidableEq W] {r : R} {target : W} {u : Store (W ⊕ R)}
    {a b : Bits} (h : Within p (solo r a) (solo r b) n)
    (ha : u (.inl target) = a) (hempty : ∀ i, i ≠ r → u (.inr i) = []) :
    Within (Stack.rename p (Stack.embedAt r target)) u (update u (.inl target) b) n := by
  rw [← embedAt_self r target] at ha ⊢
  apply h.rename_solo (embedAt_injective r target) ha
  intro i hi
  simp [Stack.embedAt, hi, hempty]

end Cslib.Complexity.OCT.Stack
