/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeRename
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Composition and pairing of polynomial bit-stack programs

The index type specifies a family of inputs. Each program receives just the source word.
For composition the two programs share one register. For pairing we duplicate the source,
run both programs and join their outputs, charging for the copy and the encoding.

## Main results

* `Cslib.Complexity.OCT.Stack.Computes.trans` adds the bounds of two sequential programs.
* `Cslib.Complexity.OCT.Stack.Computes.pair` accounts for the extra work to form a pair.
* `Cslib.Complexity.OCT.Stack.Poly.pair` gives polynomial closure under pairing.

## References

Adapted from SiliconRaven's [OCT/TapePoly.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapePoly.lean
-/

public section

namespace Cslib.Complexity.OCT.Stack

open Function (update)

open Turing.MultiTapeTM (PolyBounded)

variable {X : Type*} {Y : Type*} {src dst mid : X → Bits} {b d : X → ℕ}

/-- Enlarge the budget pointwise without changing the program. -/
theorem Computes.mono (h : Computes src dst b) (le : ∀ x, b x ≤ d x) :
    Computes src dst d := by
  obtain ⟨R, fin, dec, r, cmd, run⟩ := h
  exact ⟨R, fin, dec, r, cmd, fun x => (run x).mono (le x)⟩

private theorem Computes.of_bound (h : Computes src dst b)
    (p : PolyBounded (fun x => (src x).length + 2) b) : Poly src dst := by
  obtain ⟨e, he⟩ := p.exists_le_pow (fun x => by simp)
  exact ⟨e, h.mono he⟩

/-- Absorb a constant multiple into the polynomial degree. -/
theorem Computes.poly (h : Computes src dst b) {c d : ℕ}
    (lim : ∀ x, b x ≤ c * ((src x).length + 2) ^ d) : Poly src dst := by
  exact h.of_bound (by growth_poly [lim])

/-- The empty program returns its input. -/
theorem Poly.refl (src : X → Bits) : Poly src src :=
  ⟨0, Unit, inferInstance, inferInstance, (), .skip, fun _ => ⟨0, Nat.zero_le _, .skip _⟩⟩

/-- Restrict a specification to a reindexed family of inputs. -/
theorem Poly.reindex (h : Poly src dst) (r : Y → X) :
    Poly (fun y => src (r y)) (fun y => dst (r y)) := by
  obtain ⟨a, R, fin, dec, i, p, run⟩ := h
  exact ⟨a, R, fin, dec, i, p, fun y => run (r y)⟩

/-- Replace the source and destination by pointwise equal words. -/
theorem Poly.congr (h : Poly src dst) {f g : X → Bits}
    (hi : ∀ x, src x = f x) (ho : ∀ x, dst x = g x) : Poly f g := by
  rw [← funext hi, ← funext ho]
  exact h

/-- The initial length plus the budget bounds the output length. -/
theorem Computes.size (h : Computes src dst b) (x : X) :
    (dst x).length ≤ (src x).length + b x := by
  obtain ⟨R, fin, dec, r, cmd, run⟩ := h
  simpa [solo] using (run x).length_le r

/-- Polynomially many steps yield a polynomial bound on output length. -/
theorem Poly.size (h : Poly src dst) :
    ∃ e, ∀ x, (dst x).length + 2 ≤ ((src x).length + 2)^e := by
  obtain ⟨a, h⟩ := h
  let w x := (src x).length + 2
  have p : PolyBounded w (fun x => (dst x).length + 2) := by
    have hs (x) : (src x).length ≤ w x := Nat.le_add_right _ 2
    growth_poly [hs, h.size]
  exact p.exists_le_pow (fun x => by simp [w])

/-- Overwriting the designated register changes just its word. -/
@[simp] theorem update_solo {R : Type*} [DecidableEq R] (r : R) (a b : Bits) :
    update (solo r a) r b = solo r b := by simp [solo]

/-- Run two programs in sequence with disjoint sets of scratch registers. -/
theorem Computes.trans (h : Computes src mid b) (g : Computes mid dst d) :
    Computes src dst (fun x => b x + d x) := by
  obtain ⟨R, rf, rd, i, p, hp⟩ := h
  obtain ⟨S, sf, sd, j, q, hq⟩ := g
  let z : R ⊕ S := .inl i
  refine ⟨R ⊕ S, inferInstance, inferInstance, z,
    .seq (rename p Sum.inl) (rename q (embedAt j i)), fun x => ?_⟩
  have lhs := (hp x).rename_solo (s' := solo z (src x)) Sum.inl_injective
    (by simp [z, solo]) (by intro k ne; simp [z, solo, ne])
  have rhs := (hq x).embedAt (u := solo z (mid x)) (target := i)
    (by simp [z, solo]) (by intro k _; simp [z, solo])
  simp only [z, update_solo] at lhs rhs
  exact lhs.seq rhs

/-- Compose programs using the size bound for the intermediate word. -/
theorem Poly.trans (h : Poly src mid) (g : Poly mid dst) : Poly src dst := by
  obtain ⟨s, hs⟩ := h.size
  obtain ⟨a, h⟩ := h
  obtain ⟨b, g⟩ := g
  have hm (x) : (mid x).length ≤ ((src x).length + 2) ^ s :=
    (Nat.le_add_right _ 2).trans (hs x)
  exact (h.trans g).of_bound (by growth_poly [hm])

private def writeBits : Bits → Cmd Unit
  | [] => .skip
  | b :: bs => .seq (writeBits bs) (.push () b)

private theorem write_run (bs : Bits) :
    Within (writeBits bs) (solo () []) (solo () bs) (2 * bs.length) := by
  induction bs with
  | nil => exact ⟨0, le_rfl, .skip _⟩
  | cons v vs ih =>
    have push : Within (.push () v) (solo () vs) (solo () (v::vs)) 2 :=
      ⟨2, le_rfl, by simpa [solo] using Exec.push (solo () vs) () v⟩
    exact (ih.seq push).mono (by simp; omega)

/-- Clear the input register and write a fixed word. -/
theorem Poly.constant (src : X → Bits) (bs : Bits) : Poly src (fun _ => bs) := by
  have h : Computes src (fun _ => bs) (fun x => 2 * (src x).length + 1 + 2 * bs.length) := by
    refine ⟨Unit, inferInstance, inferInstance, (), .seq (clear ()) (writeBits bs), fun x => ?_⟩
    have hc := clear_run (solo () (src x)) ()
    rw [update_solo] at hc
    simpa [solo] using hc.seq (write_run bs)
  apply h.poly (c := 2 * bs.length + 2) (d := 1)
  intro x
  simp only [pow_one, add_mul, mul_add]
  omega

private theorem finish_projection {p : Cmd (Fin 3)} {w a b : Bits} {n : ℕ}
    (h : Within p (solo 0 w) (update (update (solo 0 w) 0 a) 1 b) n) :
    Within (.seq p (clear 1)) (solo 0 w) (solo 0 a) (n + (2 * b.length + 1)) := by
  rw [update_solo] at h
  have reset := clear_run (update (solo (0 : Fin 3) a) 1 b) 1
  simp only [Function.update_self, Function.update_idem] at reset
  rw [← show solo (0 : Fin 3) a 1 = [] by rfl, Function.update_eq_self] at reset
  exact h.seq reset

private theorem dropRight (a b : X → Bits) : Poly (fun x => pack (a x) (b x)) a := by
  have h : Computes (fun x => pack (a x) (b x)) a
      (fun x => 40 * ((a x).length + (b x).length + 1) + 2 * (b x).length + 1) := by
    refine ⟨Fin 3, inferInstance, inferInstance, 0, .seq (split 0 1 2) (clear 1), fun x => ?_⟩
    have g := split_run (solo (0 : Fin 3) (pack (a x) (b x)))
      (j := 1) (h := 2) (i := 0) (by decide)
      (by simp [solo]) (by simp [solo]) (a := a x) (b := b x) (by simp [solo])
    simpa only [Nat.add_assoc] using finish_projection g
  exact h.poly (c := 44) (d := 1) (by intro x; simp; omega)

private theorem dropLeft (a b : X → Bits) : Poly (fun x => pack (a x) (b x)) b := by
  have h : Computes (fun x => pack (a x) (b x)) b (fun x => 14 * (a x).length + 9) := by
    refine ⟨Fin 3, inferInstance, inferInstance, 0, .seq (unpack 0 1 2) (clear 1), fun x => ?_⟩
    have g := unpack_run (solo (0 : Fin 3) (pack (a x) (b x)))
      (j := 1) (h := 2) (i := 0) (by decide)
      (by simp [solo]) (by simp [solo]) (a := a x) (b := b x) (by simp [solo])
    exact (finish_projection g).mono (by dsimp; omega)
  exact h.poly (c := 15) (d := 1) (by intro x; simp; omega)

/-- Compute the first component of a product code. -/
theorem Poly.left (h : Poly src (fun x => pack (dst x) (mid x))) : Poly src dst :=
  h.trans (dropRight dst mid)

/-- Compute the second component of a product code. -/
theorem Poly.right (h : Poly src (fun x => pack (dst x) (mid x))) : Poly src mid :=
  h.trans (dropLeft dst mid)

/-- Copy the source, run both programs and pack their outputs in the original register. -/
theorem Computes.pair (h : Computes src dst b) (g : Computes src mid d) :
    Computes src (fun x => pack (dst x) (mid x))
      (fun x => 12 * (src x).length + 2 + b x + d x +
        40 * ((dst x).length + (mid x).length + 1)) := by
  obtain ⟨R, rf, rd, i, p, hp⟩ := h
  obtain ⟨S, sf, sd, j, q, hq⟩ := g
  let W := Fin 3 ⊕ (R ⊕ S)
  let z : W := .inl 0
  let y : W := .inl 1
  let t : W := .inl 2
  have zy : z ≠ y := by simp [z, y, W]
  have zt : z ≠ t := by simp [z, t, W]
  have yt : y ≠ t := by simp [y, t, W]
  let e : R → W := embedAt (.inl i : R ⊕ S) (0 : Fin 3) ∘ Sum.inl
  let f : S → W := embedAt (.inr j : R ⊕ S) (1 : Fin 3) ∘ Sum.inr
  have ei : e i = z := by simp [e, z]
  have fj : f j = y := by simp [f, y]
  have he : Function.Injective e := (embedAt_injective _ _).comp Sum.inl_injective
  have hf : Function.Injective f := (embedAt_injective _ _).comp Sum.inr_injective
  let both (a b : Bits) := update (solo z a) y b
  have changeL (a b c : Bits) : update (both a b) z c = both c b := by
    funext k
    simp [both, solo, Function.update_apply]; grind
  have changeR (a b c : Bits) : update (both a b) y c = both a c := by simp [both]
  have noR (a : Bits) : both a [] = solo z a := by simp [both, solo, zy.symm]
  refine ⟨W, inferInstance, inferInstance, z,
    .seq (.seq (.seq (copy z y t) (rename p e)) (rename q f)) (join z y t), fun x => ?_⟩
  have dup : Within (copy z y t) (solo z (src x)) (both (src x) (src x))
      (12 * (src x).length + 2) := by
    simpa [both, solo, zy.symm, zt.symm] using
      copy_run (solo z (src x)) zy yt (by simp [solo, zt.symm])
  have first := (hp x).rename_solo (s' := both (src x) (src x)) he
    (by simp [ei, both, solo, zy])
    (by intro k ne; simp [e, embedAt, ne, both, solo, z, y, W])
  have second := (hq x).rename_solo (s' := both (dst x) (src x)) hf
    (by simp [fj, both])
    (by intro k ne; simp [f, embedAt, ne, both, solo, z, y, W])
  rw [ei, changeL] at first
  rw [fj, changeR] at second
  have last := join_run (both (dst x) (mid x)) zy zt yt
    (by simp [both, solo, yt.symm, zt.symm])
  rw [changeL, changeR, noR] at last
  have done := ((dup.seq first).seq second).seq last
  simpa only [both, solo, Function.update_self, Function.update_of_ne zy] using done

/-- Two polynomial stack computations can produce a single product code. -/
theorem Poly.pair (h : Poly src dst) (g : Poly src mid) :
    Poly src (fun x => pack (dst x) (mid x)) := by
  obtain ⟨a, h⟩ := h
  obtain ⟨d, g⟩ := g
  have hs : ∀ x, (src x).length ≤ (src x).length + 2 := fun _ => by omega
  exact (h.pair g).of_bound (by growth_poly [hs, h.size, g.size])

end Cslib.Complexity.OCT.Stack
