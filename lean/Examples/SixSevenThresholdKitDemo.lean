import GoldbachCircleToolkit.SixSevenThresholdKit

/-! A large reading forces a pattern in the labels, even without an isolation hypothesis. -/

namespace GoldbachCircleToolkitExamples.SixSevenThreshold

open GoldbachCircleToolkit.SixSevenThreshold

/-- A peak at or above 1/4 forces either a full site next to a positive
label or seven consecutive full readings at stride two. The witness need
not start at the peak. -/
theorem peakForcesPatternDemo {α : Type} [Fintype α] (s : Equiv.Perm α)
    (g : α → ℕ) (u : α → ℝ) (hg : ∀ i, g i ≤ 2) (hu : ∀ i, 0 ≤ u i)
    (hsub : ∀ i, (3 - (g i : ℝ)) * u i + u i ^ 2 ≤ u (s.symm i) + u (s i))
    (p : α) (hpeak : 1 / 4 ≤ u p) :
    (∃ i, g i = 2 ∧ (0 < g (s.symm i) ∨ 0 < g (s i))) ∨
      (∃ i, ∀ k : ℕ, k < 7 → g ((s : α → α)^[2*k] i) = 2) := by
  by_contra h
  have cold (i : α) (hi : g i = 2) : g (s.symm i) = 0 ∧ g (s i) = 0 := by
    have hzero : ¬ (0 < g (s.symm i) ∨ 0 < g (s i)) :=
      fun hn => h (Or.inl ⟨i, hi, hn⟩)
    omega
  have hbound := six_bound s g u hg hu hsub cold
    (fun i hrun => h (Or.inr ⟨i, hrun⟩)) p
  linarith only [hpeak, hbound]

end GoldbachCircleToolkitExamples.SixSevenThreshold
