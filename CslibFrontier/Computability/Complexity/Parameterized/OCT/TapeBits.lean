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
# Linear stack programs for the product encoding

The programs read and write the standard product code. They work in an arbitrary store,
preserve unrelated registers and return borrowed scratch registers empty.

## Main results

* `Cslib.Complexity.OCT.Stack.split_run` separates the two components.
* `Cslib.Complexity.OCT.Stack.join_run` produces the code for a pair of words.

## References

Adapted from SiliconRaven's [OCT/TapeBits.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeBits.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

variable {R : Type*} [DecidableEq R]

/-- Pop until the stack is empty. -/
def clear (i : R) : Cmd R := .loop i (.pop i)

/-- Clearing a register pays for every pop and the final test. -/
theorem clear_run (s : Store R) (i : R) :
    Within (clear i) s (update s i []) (2 * (s i).length + 1) := by
  generalize ei : s i = a
  induction a generalizing s with
  | nil =>
    rw [← ei, Function.update_eq_self]
    exact ⟨1, by omega, .done ei⟩
  | cons x xs ih =>
    obtain ⟨n, hn, run⟩ := ih (update s i (s i).tail) (by simp [ei])
    refine ⟨1 + 1 + n, by simp; omega, ?_⟩
    simpa [clear] using Exec.more (by simp [ei]) (.pop s i) run

/-- Consume a bit and execute one of two statically selected commands. -/
private def readBit (i : R) (f : Bool → Cmd R) : Cmd R :=
  .branch i .skip (.seq (.pop i) (f false)) (.seq (.pop i) (f true))

private theorem readBit_run {i : R} {f : Bool → Cmd R} {s t : Store R}
    {x xs n} (ei : s i = x :: xs) (run : Exec (f x) (update s i xs) t n) :
    Exec (readBit i f) s t (1 + (1 + n)) := by
  apply Exec.branch
  have pop : Exec (.pop i) s (update s i xs) 1 := by simpa [ei] using Exec.pop s i
  cases x <;> simpa [ei, pick] using pop.seq run

/-- Reverse the source onto the destination, preserving the existing suffix. -/
def rev (i j : R) : Cmd R := .loop i (readBit i (.push j))

/-- Reversal clears the source and preserves the original destination as a suffix. -/
theorem rev_run (s : Store R) {i j : R} (ij : i ≠ j) :
    Within (rev i j) s (update (update s i []) j ((s i).reverse ++ s j))
      (5 * (s i).length + 1) := by
  generalize ei : s i = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    rw [← ei, Function.update_eq_self, Function.update_eq_self]
    exact ⟨1, le_rfl, .done ei⟩
  | cons x xs ih =>
    let t := update (update s i xs) j (x :: s j)
    have step : Exec (readBit i (.push j)) s t 4 := by
      apply readBit_run ei (n := 2)
      simpa [t, ij.symm] using Exec.push (update s i xs) j x
    obtain ⟨n, hn, run⟩ := ih t (by simp [t, ij])
    refine ⟨1 + 4 + n, by simp; omega, ?_⟩
    have eq : update (update t i []) j (xs.reverse ++ t j) =
        update (update s i []) j ((x :: xs).reverse ++ s j) := by
      funext k
      simp [t, Function.update_apply, List.append_assoc]
      grind
    rw [← eq]
    exact .more (by simp [ei]) step run

/-- The single bit on j keeps the loop running until the separator. -/
private def decodeStep (i j h : R) : Cmd R :=
  readBit i (fun flag => if flag then readBit i (.push h) else .pop j)

private theorem decode_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (ej : s j = [true]) {a b : Bits} (ei : s i = pack a b) :
    Within (.loop j (decodeStep i j h)) s
      (update (update (update s i b) j []) h (a.reverse ++ s h)) (7 * a.length + 5) := by
  induction a generalizing s with
  | nil =>
    let t := update (update s i b) j []
    have step : Exec (decodeStep i j h) s t 3 := by
      change s i = false :: b at ei
      apply readBit_run ei (n := 1)
      simpa [t, ij.symm, ej] using Exec.pop (update s i b) j
    have e : update t h ([].reverse ++ s h) = t := by
      have : t h = s h := by simp [t, ih.symm, jh.symm]
      simp [← this]
    rw [e]
    exact ⟨5, le_rfl, .more (by simp [ej]) step (.done (by simp [t]))⟩
  | cons x xs ind =>
    let t := update (update s i (pack xs b)) h (x :: s h)
    have step : Exec (decodeStep i j h) s t 6 := by
      change s i = true :: x :: pack xs b at ei
      apply readBit_run ei (n := 4)
      apply readBit_run (x := x) (xs := pack xs b) (n := 2) (by simp)
      simpa [t, ih.symm] using Exec.push (update s i (pack xs b)) h x
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, jh, ij.symm, ej])
      (by simp [t, ih])
    have e : update (update (update t i b) j []) h (xs.reverse ++ t h) =
        update (update (update s i b) j []) h ((x :: xs).reverse ++ s h) := by
      funext k
      simp [t, Function.update_apply, List.append_assoc]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [ej]) step run⟩

/-- Read the left component into j, leaving the untouched right component on i. -/
def unpack (i j h : R) : Cmd R :=
  .seq (.push j true) (.seq (.loop j (decodeStep i j h)) (rev h j))

omit [DecidableEq R] in
private theorem ne_empty_stack {s : Store R} {i j : R} {a b : Bits}
    (ei : s i = pack a b) (ej : s j = []) : i ≠ j := by
  rintro rfl
  have h := congrArg List.length (ei.symm.trans ej)
  simp at h

/-- Extract the first component while retaining the second on the source stack. -/
theorem unpack_run (s : Store R) {i j h : R}
    (jh : j ≠ h) (eh : s h = []) (ej : s j = []) {a b : Bits} (ei : s i = pack a b) :
    Within (unpack i j h) s (update (update s i b) j a) (12 * a.length + 8) := by
  have ij := ne_empty_stack ei ej
  have ih := ne_empty_stack ei eh
  let t := update s j [true]
  let u := update (update (update t i b) j []) h a.reverse
  have init : Within (.push j true) s t 2 :=
    ⟨2, le_rfl, by simpa [t, ej] using Exec.push s j true⟩
  have read : Within (.loop j (decodeStep i j h)) t u (7 * a.length + 5) := by
    simpa [u, t, jh.symm, eh] using
      decode_run t ij ih jh (by simp [t]) (a := a) (b := b) (by simp [t, ij, ei])
  have e : update (update u h []) j ((u h).reverse ++ u j) = update (update s i b) j a := by
    funext k
    simp [u, t, jh, Function.update_apply]
    grind
  have run := init.seq (read.seq (rev_run u jh.symm))
  rw [e] at run
  exact run.mono (by simp [u]; omega)

/-- Prepend the source to the destination using a scratch stack. -/
def move (i j h : R) : Cmd R := .seq (rev i h) (rev h j)

/-- Prepend the source in order, restoring the scratch stack. -/
theorem move_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (jh : j ≠ h) (eh : s h = []) :
    Within (move i j h) s (update (update s i []) j (s i ++ s j))
      (10 * (s i).length + 2) := by
  by_cases ih : i = h
  · subst i
    rw [eh, List.nil_append, ← eh, Function.update_eq_self, Function.update_eq_self, eh]
    exact ⟨2, le_rfl, .seq (.done eh) (.done eh)⟩
  let t := update (update s i []) h ((s i).reverse ++ s h)
  have e : update (update t h []) j ((t h).reverse ++ t j) =
      update (update s i []) j (s i ++ s j) := by
    funext k
    simp [t, Function.update_apply, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (rev_run t jh.symm)
  rw [e] at run
  exact run.mono (by simp [t, eh]; omega)

/-- Move the pair before unpacking so that i receives the left component. -/
def split (i j h : R) : Cmd R := .seq (move i j h) (unpack j i h)

/-- Split a pair with its first component remaining on the original register. -/
theorem split_run (s : Store R) {i j h : R}
    (jh : j ≠ h) (eh : s h = []) (ej : s j = []) {a b : Bits} (ei : s i = pack a b) :
    Within (split i j h) s (update (update s i a) j b)
      (40 * (a.length + b.length + 1)) := by
  have ij := ne_empty_stack ei ej
  have ih := ne_empty_stack ei eh
  let t := update (update s i []) j (s i ++ s j)
  have go := unpack_run t (i := j) ih (by simp [t, jh.symm, ih.symm, eh])
    (by simp [t, ij]) (a := a) (b := b) (by simp [t, ej, ei])
  have e : update (update t j b) i a = update (update s i a) j b := by
    funext k
    simp [t, Function.update_apply]
    grind
  rw [e] at go
  exact ((move_run s ij jh eh).seq go).mono (by simp [ei]; omega)

private def dupStep (i j h : R) : Cmd R :=
  readBit h fun x => .seq (.push i x) (.push j x)

private theorem dup_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) :
    Within (.loop h (dupStep i j h)) s
      (update (update (update s h []) i ((s h).reverse ++ s i)) j ((s h).reverse ++ s j))
      (7 * (s h).length + 1) := by
  generalize eh : s h = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    simp only [← eh, Function.update_eq_self]
    exact ⟨1, le_rfl, .done eh⟩
  | cons x xs ind =>
    let u := update s h xs
    let v := update u i (x :: u i)
    let t := update v j (x :: v j)
    have step : Exec (dupStep i j h) s t 6 := by
      apply readBit_run eh (n := 4)
      exact (Exec.push u i x).seq (Exec.push v j x)
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, v, u, ih.symm, jh.symm])
    have e : update (update (update t h []) i (xs.reverse ++ t i)) j (xs.reverse ++ t j) =
        update (update (update s h []) i ((x :: xs).reverse ++ s i))
          j ((x :: xs).reverse ++ s j) := by
      funext k
      simp [t, v, u, Function.update_apply, List.append_assoc, ih, jh, ij, ij.symm]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [eh]) step run⟩

/-- Copy onto j, restoring the source and the empty scratch stack. -/
def copy (i j h : R) : Cmd R := .seq (rev i h) (.loop h (dupStep i j h))

/-- Duplicate a word into a second stack while preserving its source. -/
theorem copy_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (jh : j ≠ h) (eh : s h = []) :
    Within (copy i j h) s (update s j (s i ++ s j)) (12 * (s i).length + 2) := by
  by_cases ih : i = h
  · subst i
    rw [eh, List.nil_append, Function.update_eq_self]
    exact ⟨2, le_rfl, .seq (.done eh) (.done eh)⟩
  let t := update (update s i []) h ((s i).reverse ++ s h)
  have e : update (update (update t h []) i ((t h).reverse ++ t i)) j ((t h).reverse ++ t j) =
      update s j (s i ++ s j) := by
    funext k
    simp [t, Function.update_apply, ih, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (dup_run t ij ih jh)
  rw [e] at run
  exact run.mono (by simp [t, eh]; omega)

private def encodeStep (h j : R) : Cmd R :=
  readBit h fun x => .seq (.push j x) (.push j true)

private theorem encode_run (s : Store R) {h j : R} (hj : h ≠ j) :
    Within (.loop h (encodeStep h j)) s
      (update (update s h []) j ((s h).reverse.flatMap (fun x => [true, x]) ++ s j))
      (7 * (s h).length + 1) := by
  generalize eh : s h = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    simp only [← eh, Function.update_eq_self]
    exact ⟨1, le_rfl, .done eh⟩
  | cons x xs ind =>
    let u := update s h xs
    let v := update u j (x :: u j)
    let t := update v j (true :: v j)
    have step : Exec (encodeStep h j) s t 6 := by
      apply readBit_run eh (n := 4)
      exact (Exec.push u j x).seq (Exec.push v j true)
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, v, u, hj])
    have e : update (update t h []) j (xs.reverse.flatMap (fun x => [true, x]) ++ t j) =
        update (update s h []) j ((x :: xs).reverse.flatMap (fun x => [true, x]) ++ s j) := by
      funext k
      simp [t, v, u, Function.update_apply, List.flatMap_append, List.append_assoc, hj.symm]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [eh]) step run⟩

/-- Place the packed pair on j without traversing the right component. -/
def wrap (i j h : R) : Cmd R :=
  .seq (rev i h) (.seq (.push j false) (.loop h (encodeStep h j)))

/-- Form a pair on the second register in time linear in the first word alone. -/
theorem wrap_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (jh : j ≠ h) (eh : s h = []) :
    Within (wrap i j h) s (update (update s i []) j (pack (s i) (s j)))
      (12 * (s i).length + 4) := by
  by_cases ih : i = h
  · subst i
    rw [← eh, Function.update_eq_self, eh]
    exact ⟨4, le_rfl, .seq (.done eh) (.seq (.push s j false) (.done (by simp [jh.symm, eh])))⟩
  let t := update (update s i []) h ((s i).reverse ++ s h)
  let u := update t j (false :: t j)
  have sep : Within (.push j false) t u 2 := ⟨2, le_rfl, .push t j false⟩
  have e : update (update u h []) j ((u h).reverse.flatMap (fun x => [true, x]) ++ u j) =
      update (update s i []) j (pack (s i) (s j)) := by
    funext k
    simp [u, t, pack, Encoding.delimit, List.append_assoc, Function.update_apply,
      jh.symm, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (sep.seq (encode_run u jh.symm))
  rw [e] at run
  exact run.mono (by simp [u, t, jh.symm, eh]; omega)

/-- Combine two registers into a packed pair on i. -/
def join (i j h : R) : Cmd R := .seq (wrap i j h) (move j i h)

/-- Form a pair on the first register in time linear in the total input length. -/
theorem join_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (eh : s h = []) :
    Within (join i j h) s (update (update s i (pack (s i) (s j))) j [])
      (40 * ((s i).length + (s j).length + 1)) := by
  let t := update (update s i []) j (pack (s i) (s j))
  have go := move_run t ij.symm ih (by simp [t, jh.symm, ih.symm, eh])
  have e : update (update t j []) i (t j ++ t i) = update (update s i (pack (s i) (s j))) j [] := by
    funext k
    simp [t, Function.update_apply, ij]
    grind
  rw [e] at go
  exact ((wrap_run s ij jh eh).seq go).mono (by simp [t]; omega)

end Cslib.Complexity.OCT.Stack
