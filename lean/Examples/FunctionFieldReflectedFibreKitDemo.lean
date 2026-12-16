/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FunctionFieldReflectedFibreKit
import Mathlib.Data.ZMod.Basic

/-!
# Examples for FunctionFieldReflectedFibreKit

Concrete instantiations of reflected fibre cardinality over `ZMod 7` at `(n, d) = (6, 1)`
and fibre disjointness for monic irreducibles.
-/

open GoldbachCircleToolkit.FunctionFieldReflectedFibre

namespace GoldbachCircleToolkit.FunctionFieldReflectedFibreDemo

/-- Over `F_7[T]`, for any monic `N` of degree `6` and monic linear `S` of degree `1`,
there are exactly `7 ^ 4 = 2401` monic degree-`5` polynomials `P` with `S ∣ N - P`. -/
theorem fibreDomainCardF7Demo (N S : Polynomial (ZMod 7))
    (hNm : N.Monic) (hNd : N.natDegree = 6)
    (hSm : S.Monic) (hSd : S.natDegree = 1) :
    Nat.card { P : Polynomial (ZMod 7) // P.Monic ∧ P.natDegree = 5 ∧ S ∣ (N - P) } = 7 ^ 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := card_reflected_fibre_domain (K := ZMod 7) hNm hNd hSm hSd (by omega) (by omega)
  simpa [ZMod.card] using h

/-- Distinct monic irreducibles define disjoint reflected least-factor fibres. -/
theorem fibreDisjointDemo {K : Type*} [Field K] {N S₁ S₂ P : Polynomial K}
    (hS₁m : S₁.Monic) (hS₁i : Irreducible S₁)
    (hS₂m : S₂.Monic) (hS₂i : Irreducible S₂)
    (h₁ : IsLeastFactorFibre N S₁ P) (h₂ : IsLeastFactorFibre N S₂ P) :
    S₁ = S₂ :=
  leastFactorFibre_unique_factor hS₁m hS₁i hS₂m hS₂i h₁ h₂

end GoldbachCircleToolkit.FunctionFieldReflectedFibreDemo
