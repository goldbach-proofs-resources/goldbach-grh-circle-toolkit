import Mathlib
import GoldbachCircleToolkit.Erdos1102SquarefreeTranslatesKit

open GoldbachCircleToolkit.Erdos1102SquarefreeTranslates

/-- End-to-end worked example of `Erdos1102SquarefreeTranslatesKit`: combining the exact
    `exp(Theta(sqrt j))` Property-Q threshold with the Rosser-parity upper bound Theorem A+. -/
theorem erdos1102SquarefreeTranslatesKitDemo :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ (a : ℕ → ℕ), StrictMono a → IsAdmissible (Set.range a) →
        (∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ Real.exp (c₂ * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ (a j : ℝ)) →
        HasPropertyQ (Set.range a)) ∧
      (∃ a : ℕ → ℕ, StrictMono a ∧ (∀ j, Squarefree (a j)) ∧ IsAdmissible (Set.range a) ∧
        ¬ HasPropertyQ (Set.range a) ∧
        ∀ j : ℕ, Real.exp (c₁ * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ (a j : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      (admissibleMaxCard x : ℝ) - (6 / Real.pi ^ 2) * (x : ℝ) ≤
        C * (x : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (x : ℝ)) ^ ((4 : ℝ) / 3)) :=
  ⟨erdos1102_propertyQ_threshold, erdos1102_theorem_A_plus⟩
