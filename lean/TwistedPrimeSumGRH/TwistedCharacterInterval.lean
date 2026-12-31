import Main
import TwistedPrimeSumGRH.TwistedCharacterIntervalOfGRH

/-
Copyright (c) 2026 ZC635. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Uniform twisted character sums on intervals under GRH

This corollary uses GRH supplied by `Main`'s `LFunction_ne_zero_of_half_lt_re`
from the development by Levent Alpöge and Claude. To provide GRH yourself,
import `TwistedPrimeSumGRH.TwistedCharacterIntervalOfGRH` and apply
`TwistedCharacterInterval.norm_sum_Ioc_le_of`.
-/

namespace TwistedCharacterInterval

/-- Under GRH, supplied by `Main`'s `LFunction_ne_zero_of_half_lt_re`, twisted
sums on (L, R] satisfy this bound for every nonprincipal Dirichlet character,
including imprimitive characters. Here X bounds the right endpoint.
The constant depends only on ε, uniformly in the twist u and modulus q. -/
theorem norm_sum_Ioc_le {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (u X : ℝ) (L R : ℕ), 1 ≤ X → (R : ℝ) ≤ X →
      ‖∑ k ∈ Finset.Ioc L R, χ (k : ZMod q) * (k : ℂ) ^ (-(u : ℂ) * Complex.I)‖ ≤
        C * Real.sqrt X * ((q : ℝ) * (1 + |u|) * X) ^ ε :=
  norm_sum_Ioc_le_of LFunction_ne_zero_of_half_lt_re he

/-- Taking the twist to be zero gives the ordinary character sum under GRH. -/
example {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (X : ℝ) (L R : ℕ), 1 ≤ X → (R : ℝ) ≤ X →
      ‖∑ k ∈ Finset.Ioc L R, χ (k : ZMod q)‖ ≤ C * Real.sqrt X * ((q : ℝ) * X) ^ ε := by
  obtain ⟨C, hC, h⟩ := norm_sum_Ioc_le he
  refine ⟨C, hC, ?_⟩
  intro q _ χ hc X L R hX hR
  simpa using h q χ hc 0 X L R hX hR

end TwistedCharacterInterval
