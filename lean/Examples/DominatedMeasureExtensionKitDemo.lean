import GoldbachCircleToolkit.DominatedMeasureExtensionKit

/-!
Applications by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.DominatedMeasureExtensionKit

open MeasureTheory Filter

/-- On compact spaces a linear family containing the constant one suffices. -/
theorem compactFamilyDemo {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] X → ℝ) (L : V →ₗ[ℝ] ℝ)
    (hc : ∀ f, Continuous (E f))
    (hl : ∀ f, (∀ x, 0 ≤ E f x) → 0 ≤ L f)
    (u : V) (hu : E u = 1) (h1 : L u = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f, (∫ x, E f x ∂μ) = L f := by
  have hd (f : V) :
      ∃ g, (∀ x, |E f x| ≤ E g x) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cocompact X, |E f x| ≤ ε * E g x := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc f).continuousOn
    refine ⟨C • u, fun x => ?_, fun _ _ => mem_cocompact.mpr
      ⟨Set.univ, isCompact_univ, by simp⟩⟩
    simpa [hu] using hC x (Set.mem_univ _)
  obtain ⟨μ, _, h⟩ := represent E L hc hl ⟨u, by simp [hu]⟩ hd
  have hm : μ.real Set.univ = 1 := by
    simpa [hu, integral_const, h1] using (h u).2
  exact ⟨μ, ⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩, fun f => (h f).2⟩

/-- Extract a common zero from a normalized functional. The family of
equations can have arbitrary cardinality. -/
theorem commonZeroDemo {ι : Type*} [Fintype ι] {J : Type*}
    (S : Set (ι → ℝ)) (hS : IsClosed S)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hl : ∀ p, (∀ x ∈ S, 0 ≤ MvPolynomial.eval x p) → 0 ≤ L p)
    (f : J → MvPolynomial ι ℝ) (hf : ∀ j, L (f j ^ 2) = 0) :
    ∃ x ∈ S, ∀ j, MvPolynomial.eval x (f j) = 0 := by
  obtain ⟨μ, hμ, _, hs⟩ := (polynomial_probability_iff S hS L).mp ⟨h1, hl⟩
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  exact ⟨x, x.property, fun j => (hs (f j)).mp (hf j) x hx⟩

end GoldbachCircleToolkit.DominatedMeasureExtensionKit
