/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Concave utilities and entropy after pooling finite measures.
-/
import GoldbachCircleToolkit.FiniteConcavityKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.FiniteConcavity

/-- A common decision meets all utility targets if every strictly positive
pricing of the shortfalls has a feasible decision with no net shortfall. -/
theorem jointUtilityTargets {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (u : ι → E → ℝ) (b : ι → ℝ) (h : ∀ i, ConcaveOn ℝ K (u i))
    (hu : ∀ i, ContinuousOn (u i) K)
    (hp : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∃ x ∈ K, ∑ i, w i * b i ≤ ∑ i, w i * u i x) :
    ∃ x ∈ K, ∀ i, b i ≤ u i x := by
  have fe := simultaneous_nonneg hK (fun x i => u i x - b i)
    (fun i => (hu i).sub continuousOn_const) (by
      intro x hx y hy a c ha hd he
      refine ⟨_, hc hx hy ha hd he, fun i => ?_⟩
      have hi := (h i).2 hx hy ha hd he
      simp only [smul_eq_mul] at hi
      linarith [congrArg (fun z => z * b i) he]) (by
      intro w hw
      obtain ⟨x, hx, hle⟩ := hp w hw
      refine ⟨x, hx, ?_⟩
      simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg, hle])
  simpa only [sub_nonneg] using fe

/-- Forgetting a cell label cannot lower the total mass-weighted entropy. -/
theorem entropyAfterPooling {ι κ : Type*} [Fintype ι] [Fintype κ]
    (table : κ → ι → ℝ) (ht : ∀ j i, 0 ≤ table j i) :
    ∑ j, massEntropy Finset.univ (table j) ≤
      massEntropy Finset.univ (fun i => ∑ j, table j i) := by
  simpa only [one_mul] using massEntropy_mixture Finset.univ Finset.univ
    (fun _ => 1) table (fun _ _ => zero_le_one) (fun j _ i _ => ht j i)

end GoldbachCircleToolkitExamples
