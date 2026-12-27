/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Bit-stack programs with counted tests and clean scratch registers

Each register holds one word, with its head at the top of the stack. A push costs two steps
(move left and write), a pop costs one, and every three-way branch and loop test costs one.
In particular, a loop on an empty stack takes one step. These rules specify costs in this
instruction set. A time bound on a Turing machine also needs a simulation theorem.

## Main definitions

* `Cslib.Complexity.OCT.Stack.Exec` relates a command and two stores at an exact step count.
* `Cslib.Complexity.OCT.Stack.Computes` uses one fixed finite register set for all inputs.
* `Cslib.Complexity.OCT.Stack.Poly` bounds steps by a polynomial in the input word length.

## Main results

* `Cslib.Complexity.OCT.Stack.Exec.length_le` bounds the growth of each register.

## References

Adapted from SiliconRaven's [OCT/Stack.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Stack.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

/-- A word of bits, read from the head of the list. -/
abbrev Bits := List Bool

/-- One word per register. -/
abbrev Store (R : Type*) := R → Bits

/-- A finite program of stack operations, three-way tests and loops while nonempty. -/
inductive Cmd (R : Type*)
  | skip
  | push (i : R) (b : Bool)
  | pop (i : R)
  | seq (a b : Cmd R)
  | branch (i : R) (empty zero one : Cmd R)
  | loop (i : R) (body : Cmd R)

variable {R : Type*} [DecidableEq R]

/-- Choose the branch corresponding to an empty stack, a zero or a one. -/
@[expose] def pick {α : Type*} (v : Option Bool) (empty zero one : α) : α :=
  match v with
  | none => empty
  | some false => zero
  | some true => one

/-- A terminating execution, indexed by its initial store, final store and exact step count. -/
inductive Exec : Cmd R → Store R → Store R → ℕ → Prop
  | skip (s) : Exec .skip s s 0
  | push (s) (i) (b) : Exec (.push i b) s (update s i (b :: s i)) 2
  | pop (s) (i) : Exec (.pop i) s (update s i (s i).tail) 1
  | seq {a b s t u n m} : Exec a s t n → Exec b t u m → Exec (.seq a b) s u (n + m)
  | branch {i a b c s t n} : Exec (pick (s i).head? a b c) s t n →
      Exec (.branch i a b c) s t (1 + n)
  | done {i body s} : s i = [] → Exec (.loop i body) s s 1
  | more {i body s t u n m} : s i ≠ [] → Exec body s t n →
      Exec (.loop i body) t u m → Exec (.loop i body) s u (1 + n + m)

/-- Existence of a terminating execution within the given step bound. -/
@[expose] def Within (p : Cmd R) (s t : Store R) (bound : ℕ) : Prop :=
  ∃ n ≤ bound, Exec p s t n

/-- Sequence two runs, adding their step bounds. -/
theorem Within.seq {a b : Cmd R} {s t u : Store R} {n m : ℕ}
    (h : Within a s t n) (g : Within b t u m) : Within (.seq a b) s u (n + m) := by
  obtain ⟨i, hi, run⟩ := h
  obtain ⟨j, hj, go⟩ := g
  exact ⟨i + j, Nat.add_le_add hi hj, .seq run go⟩

/-- An execution remains within any larger bound. -/
theorem Within.mono {p : Cmd R} {s t : Store R} {n m : ℕ}
    (h : Within p s t n) (hm : n ≤ m) : Within p s t m := by
  obtain ⟨i, hi, run⟩ := h
  exact ⟨i, Nat.le_trans hi hm, run⟩

/-- Only the input/output register may be nonempty. -/
@[expose] def solo (i : R) (bits : Bits) : Store R := update (fun _ => []) i bits

/-- One program and one set of registers, independent of the input. -/
@[expose] def Computes {X : Type*} (src dst : X → Bits) (bound : X → ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (r : R) (p : Cmd R),
    ∀ x, Within p (solo r (src x)) (solo r (dst x)) (bound x)

/-- One fixed program computes the output in polynomially many stack steps. -/
@[expose] def Poly {X : Type*} (src dst : X → Bits) : Prop :=
  ∃ d, Computes src dst (fun x => ((src x).length + 2) ^ d)

/-- In the standard product code each bit of the left word is prefixed by one.
A zero separates it from the unmodified right word. -/
abbrev pack (a b : Bits) : Bits := Encoding.encProd Encoding.encBits Encoding.encBits (a, b)

variable {p : Cmd R} {s t : Store R} {n : ℕ}

/-- A register gains at most one bit per step. -/
theorem Exec.length_le (h : Exec p s t n) (i : R) : (t i).length ≤ (s i).length + n := by
  induction h with
  | skip => simp
  | push s j b => by_cases hij : i = j <;> simp [hij]
  | pop s j =>
    by_cases hij : i = j <;> simp [hij, List.length_tail]
    omega
  | seq _ _ ih ig => omega
  | branch _ ih => omega
  | done => omega
  | more _ _ _ ih ig => omega

/-- A step budget bounds the increase in length of every register. -/
theorem Within.length_le (h : Within p s t n) (i : R) : (t i).length ≤ (s i).length + n := by
  obtain ⟨k, hk, run⟩ := h
  exact (run.length_le i).trans (Nat.add_le_add_left hk _)

-- Even an immediate exit must pay for the loop test.
private example : ¬ Within (.loop () .skip) (solo () []) (solo () []) 0 := by
  rintro ⟨n, hn, h⟩
  cases h <;> omega

-- The product encoding agrees with the stack compiler's original layout.
private example (a b : Bits) :
    pack a b = a.flatMap (fun x => [true, x]) ++ false :: b := by
  simp [pack, Encoding.delimit, List.append_assoc]

end Cslib.Complexity.OCT.Stack
