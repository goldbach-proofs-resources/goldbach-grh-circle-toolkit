/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ParabolicDifferenceKit

namespace GoldbachCircleToolkit.ParabolicDifference.Examples
open Finset PhaseParabola
open scoped ComplexConjugate

/-- A set of distinct, non-diagonal ordered pairs pays no multiplicity. -/
theorem off_diagonalDemo {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (h₂ : (2 : K) ≠ 0) (s : Finset (K × K)) (g : K × K → ℝ)
    (off : ∀ x ∈ s, x.1 ≠ x.2) :
    (∑ x ∈ s, |g (point 1 1 x.1 - point 1 1 x.2)|) ^ 2 ≤
       (s.card : ℝ) * ∑ y, g y ^ 2 := by
  have hload : ∀ z ∈ s.image id, (s.filter fun x => id x = z).card ≤ 1 := by
    intro z _
    exact card_le_one.mpr fun _ ha _ hb =>
      ((mem_filter.mp ha).2 : id _ = z).trans (mem_filter.mp hb).2.symm
  have ht := PhaseFiber.parabola_sq (one_ne_zero : (1 : K) ≠ 0)
    one_ne_zero h₂ s univ id g off (fun _ _ => mem_univ _) hload
    (le_refl (∑ y, g y ^ 2))
  simpa only [id_eq, Nat.cast_one, mul_one] using ht

end GoldbachCircleToolkit.ParabolicDifference.Examples
