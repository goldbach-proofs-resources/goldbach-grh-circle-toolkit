import GoldbachCircleToolkit.DIProposition3CauchySchwarzKit

/-!
# Worked example for `DIProposition3CauchySchwarzKit`

Concrete instances of the printed Cauchy--Schwarz step of DI p. 256.  The
constant cutoff `η = 1` satisfies the two hypotheses of
`proposition3B_norm_sq_le_cutoff_row_energy_Icc` — it is nonnegative and equal
to `1` on `(1,2]` — so that instance gives the unweighted bound over the whole
range `0 ≤ n ≤ ⌊3N⌋`.  That is a stronger instance than the printed one, whose
cutoff vanishes outside `(1/2,3)`.  The module does not prove estimate (1.27)
of Proposition 3, and it does not expand the inner sums through the `(α,δ)`
decomposition (2.14)--(2.16).
-/

namespace GoldbachCircleToolkitExamples

open scoped BigOperators

open GoldbachCircleToolkit.DIProposition3CauchySchwarz

/-- The unweighted Cauchy--Schwarz step, restated with the repository names
written out in full. -/
theorem proposition3B_norm_sq_le_row_energyDemo (N θ c : ℝ) (b : ℕ → ℂ)
    (S : ℕ → ℕ → ℂ) :
    ‖GoldbachCircleToolkit.DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      GoldbachCircleToolkit.DIProposition3.proposition3CoefficientEnergy N b *
        ∑ n ∈ GoldbachCircleToolkit.DIHybridLargeSieve.dyadicIndices N,
          ‖∑ m ∈ GoldbachCircleToolkit.DIHybridLargeSieve.dyadicIndices N,
            b m * S m n *
              GoldbachCircleToolkit.DIProposition3.diOscillatoryPhase θ c m n‖ ^ 2 :=
  proposition3B_norm_sq_le_row_energy N θ c b S

/-- An instance of the printed line with the constant cutoff `η = 1`, whose
weights are all `1` on the finite range `0 ≤ n ≤ ⌊3N⌋`. -/
theorem proposition3B_norm_sq_le_constant_cutoffDemo (N θ c : ℝ) (hN : 0 < N)
    (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) :
    ‖GoldbachCircleToolkit.DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      GoldbachCircleToolkit.DIProposition3.proposition3CoefficientEnergy N b *
        ∑ n ∈ Finset.Icc 0 (Nat.floor (3 * N)),
          ‖∑ m ∈ GoldbachCircleToolkit.DIHybridLargeSieve.dyadicIndices N,
            b m * S m n *
              GoldbachCircleToolkit.DIProposition3.diOscillatoryPhase θ c m n‖ ^ 2 := by
  have h := proposition3B_norm_sq_le_cutoff_row_energy_Icc N θ c hN b S
    (fun _ : ℝ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simpa only [one_mul] using h

end GoldbachCircleToolkitExamples
