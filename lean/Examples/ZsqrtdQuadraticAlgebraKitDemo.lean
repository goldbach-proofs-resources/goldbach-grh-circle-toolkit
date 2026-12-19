/-
Copyright (c) 2026 TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.ZsqrtdQuadraticAlgebraKit
import GoldbachCircleToolkit.QuadraticNormPrimeKit

/-!
# Worked examples for `ZsqrtdQuadraticAlgebraKit`

`GoldbachCircleToolkit.ZsqrtdBridge.zsqrtdEquivQuadraticAlgebra d` identifies the two
encodings `Zsqrtd d` and `QuadraticAlgebra ℤ d 0` of `ℤ[√d]`.

Each theorem below is an end-to-end use of the bridge:

* the coordinate and norm computations are transported across it;
* primality is transported back with
  `GoldbachCircleToolkit.ZsqrtdBridge.zsqrtd_prime_iff`, after the merged norm criterion
  `GoldbachCircleToolkit.QuadraticNormPrime.quadraticAlgebra_prime_of_norm_prime`
  is applied in the `QuadraticAlgebra` encoding.

This is the pattern for obtaining concrete prime elements of `ℤ[√d]` without any
factorization instance.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ZsqrtdBridge
open GoldbachCircleToolkit.QuadraticNormPrime

/-- The bridge is the identity on coordinates. -/
theorem zsqrtdBridgeCoordinateDemo :
    (zsqrtdEquivQuadraticAlgebra (-2) (⟨(3 : ℤ), (5 : ℤ)⟩ : Zsqrtd (-2))).re = 3 ∧
      (zsqrtdEquivQuadraticAlgebra (-2) (⟨(3 : ℤ), (5 : ℤ)⟩ : Zsqrtd (-2))).im = 5 :=
  ⟨rfl, rfl⟩

/-- Going across and back is the identity. -/
theorem zsqrtdBridgeRoundTripDemo (d : ℤ) (z : Zsqrtd d) :
    (zsqrtdEquivQuadraticAlgebra d).symm (zsqrtdEquivQuadraticAlgebra d z) = z :=
  (zsqrtdEquivQuadraticAlgebra d).symm_apply_apply z

/-- The two norms agree: `3 + 5√-2` has norm `3² + 2·5² = 59` in either encoding. -/
theorem zsqrtdBridgeNormDemo :
    (zsqrtdEquivQuadraticAlgebra (-2) (⟨(3 : ℤ), (5 : ℤ)⟩ : Zsqrtd (-2))).norm = 59 := by
  rw [zsqrtdEquivQuadraticAlgebra_norm]
  norm_num [Zsqrtd.norm_def]

/-- **A prime element of `Z[√-2]` obtained through the bridge.**  `1 + √-2` has norm
`1 + 2 = 3`, so it is prime; the norm criterion is applied in the `QuadraticAlgebra`
encoding and primality is transported back. -/
theorem zsqrtdBridgeZneg2PrimeDemo : Prime (⟨(1 : ℤ), (1 : ℤ)⟩ : Zsqrtd (-2)) := by
  refine (zsqrtd_prime_iff (-2) ⟨1, 1⟩).mp ?_
  have h : QuadraticAlgebra.norm (⟨(1 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ (-2) 0) = ((3 : ℕ) : ℤ) := by
    norm_num [QuadraticAlgebra.norm_def]
  exact @quadraticAlgebra_prime_of_norm_prime (-2) 0 3 ⟨by norm_num⟩ _ h

/-- **The same route for the Gaussian order.**  `1 + i` is the element with norm `2`; the
inert-branch and norm criteria are stated in the `QuadraticAlgebra` encoding, and the bridge
carries the result to `Zsqrtd (-1)`. -/
theorem zsqrtdBridgeGaussianPrimeDemo : Prime (⟨(1 : ℤ), (1 : ℤ)⟩ : Zsqrtd (-1)) := by
  refine (zsqrtd_prime_iff (-1) ⟨1, 1⟩).mp ?_
  have h : QuadraticAlgebra.norm (⟨(1 : ℤ), (1 : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 0) = ((2 : ℕ) : ℤ) := by
    norm_num [QuadraticAlgebra.norm_def]
  exact @quadraticAlgebra_prime_of_norm_prime (-1) 0 2 ⟨by norm_num⟩ _ h

end GoldbachCircleToolkitExamples
