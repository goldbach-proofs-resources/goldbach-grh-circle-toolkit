/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# `ZsqrtdQuadraticAlgebraKit` --- the ring bridge between the two encodings of `ℤ[√d]`

Mathlib carries two encodings of `ℤ` adjoined a square root of `d`:

* `Zsqrtd d` (written `ℤ√d`), the classical `Data/Int/Sqrt` style pair `re + im * √d`;
* `QuadraticAlgebra ℤ d 0`, the general order `ω² = a + b·ω` at `(a, b) = (d, 0)`.

They are the same ring, but Mathlib states no relation between them (searching the whole
library for `Zsqrtd` together with `QuadraticAlgebra` returns nothing), so a fact proved in
one encoding cannot be used in the other.  This kit records the bridge.

## Main results

* `zsqrtdEquivQuadraticAlgebra d : Zsqrtd d ≃+* QuadraticAlgebra ℤ d 0`, the identity on
  coordinates;
* `zsqrtdEquivQuadraticAlgebra_norm`: the two norms agree;
* `zsqrtd_prime_iff`, `zsqrtd_irreducible_iff`, `zsqrtd_isUnit_iff`: primality,
  irreducibility and unit-ness transfer across the bridge in both directions.

## Why it is useful

The norm criteria (`QuadraticNormPrimeKit`, `QuadraticInertPrimeKit`) are stated for
`QuadraticAlgebra ℤ a b`.  Via this equivalence they apply verbatim to elements of
`Zsqrtd d` --- which is the encoding used by Mathlib's Gaussian-integer development --- so
concrete prime elements of `ℤ[√d]` can be obtained by transporting a norm computation into
the `QuadraticAlgebra` world and transporting primality back.
-/

namespace GoldbachCircleToolkit

namespace ZsqrtdBridge

/-- **The ring bridge `Zsqrtd d ≃+* QuadraticAlgebra ℤ d 0`**: both structures are `ℤ` with a
square root of `d` adjoined, so the identity on coordinates is a ring isomorphism. -/
def zsqrtdEquivQuadraticAlgebra (d : ℤ) : Zsqrtd d ≃+* QuadraticAlgebra ℤ d 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv z := by ext <;> rfl
  right_inv w := by ext <;> rfl
  map_mul' x y := by
    ext
    · show (x * y).re = _
      rw [Zsqrtd.re_mul]
      simp
    · show (x * y).im = _
      rw [Zsqrtd.im_mul]
      simp
  map_add' x y := by ext <;> simp

@[simp]
theorem zsqrtdEquivQuadraticAlgebra_apply_re (d : ℤ) (z : Zsqrtd d) :
    (zsqrtdEquivQuadraticAlgebra d z).re = z.re := rfl

@[simp]
theorem zsqrtdEquivQuadraticAlgebra_apply_im (d : ℤ) (z : Zsqrtd d) :
    (zsqrtdEquivQuadraticAlgebra d z).im = z.im := rfl

@[simp]
theorem zsqrtdEquivQuadraticAlgebra_symm_apply_re (d : ℤ)
    (w : QuadraticAlgebra ℤ d 0) :
    ((zsqrtdEquivQuadraticAlgebra d).symm w).re = w.re := rfl

@[simp]
theorem zsqrtdEquivQuadraticAlgebra_symm_apply_im (d : ℤ)
    (w : QuadraticAlgebra ℤ d 0) :
    ((zsqrtdEquivQuadraticAlgebra d).symm w).im = w.im := rfl

/-- The two norms agree across the bridge. -/
theorem zsqrtdEquivQuadraticAlgebra_norm (d : ℤ) (z : Zsqrtd d) :
    (zsqrtdEquivQuadraticAlgebra d z).norm = z.norm := by
  simp only [QuadraticAlgebra.norm_def, Zsqrtd.norm_def, zsqrtdEquivQuadraticAlgebra_apply_re,
    zsqrtdEquivQuadraticAlgebra_apply_im]
  ring

/-- Primality transfers across the bridge, in both directions. -/
theorem zsqrtd_prime_iff (d : ℤ) (z : Zsqrtd d) :
    Prime (zsqrtdEquivQuadraticAlgebra d z) ↔ Prime z :=
  MulEquiv.prime_iff (e := (zsqrtdEquivQuadraticAlgebra d).toMulEquiv)

/-- Irreducibility transfers across the bridge, in both directions. -/
theorem zsqrtd_irreducible_iff (d : ℤ) (z : Zsqrtd d) :
    Irreducible (zsqrtdEquivQuadraticAlgebra d z) ↔ Irreducible z :=
  MulEquiv.irreducible_iff (f := (zsqrtdEquivQuadraticAlgebra d).toMulEquiv) (x := z)

/-- Unit-ness transfers across the bridge, in both directions. -/
theorem zsqrtd_isUnit_iff (d : ℤ) (z : Zsqrtd d) :
    IsUnit (zsqrtdEquivQuadraticAlgebra d z) ↔ IsUnit z := by
  constructor
  · intro h
    have := h.map (zsqrtdEquivQuadraticAlgebra d).symm.toMonoidHom
    simpa using this
  · intro h
    exact h.map (zsqrtdEquivQuadraticAlgebra d).toMonoidHom

end ZsqrtdBridge

end GoldbachCircleToolkit
