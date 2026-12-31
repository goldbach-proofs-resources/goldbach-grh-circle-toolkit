/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.RatioFibreSumKit
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.IntegralDomain

namespace GoldbachCircleToolkitExamples.RatioFibreSumKit

open GoldbachCircleToolkit.RatioFibreSum

/-- A nontrivial additive twist of the ratio character recovers its value
at any unit slope, multiplied by the field size. -/
theorem mixed_character_sumDemo {K R : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CommRing R] [IsDomain R] (b : Kˣ)
    (χ : Kˣ →* R) (ψ : AddChar K R) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    (∑ p : Kˣ × Kˣ, χ (p.1 / p.2) * ψ (p.1.val - b.val * p.2.val)) =
      (Fintype.card K : R) * χ b := by
  have hψ' : ψ.toMonoidHom ≠ 1 := by
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hψ
    exact fun h => hx (DFunLike.congr_fun h (Multiplicative.ofAdd x))
  have hsum : ∑ t, ψ t = 0 :=
    (Equiv.sum_comp Multiplicative.ofAdd ψ.toMonoidHom).trans
      (sum_hom_units_eq_zero ψ.toMonoidHom hψ')
  rw [sum_ratio_mul_of_sum_eq_zero b χ ψ hsum, sum_hom_units_eq_zero χ hχ,
    sub_zero, AddChar.map_zero_eq_one, mul_one]

end GoldbachCircleToolkitExamples.RatioFibreSumKit
