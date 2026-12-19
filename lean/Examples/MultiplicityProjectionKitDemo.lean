import GoldbachCircleToolkit.MultiplicityProjectionKit

/-! Weighted and unweighted samples for a squarefree monomial. -/

namespace GoldbachCircleToolkit.MultiplicityProjectionDemo

open Finset GoldbachCircleToolkit.MultiplicityProjection

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]

/-- For the product on J, every partial of order below the number of zero
coordinates vanishes. This supplies the order certificate on the entire space. -/
theorem product_vanish (J E : Finset ι) (x : ι → K) (he : E ⊆ J)
    (hlt : E.card < (J.filter fun i => x i = 0).card) :
    mixed {J} (fun _ => 1) E x = 0 := by
  have hn : ¬ (J.filter fun i => x i = 0) ⊆ E :=
    fun h => (not_lt_of_ge (card_le_card h)) hlt
  obtain ⟨i, hi, hiE⟩ := Finset.not_subset.mp hn
  obtain ⟨hiJ, hzero⟩ := mem_filter.mp hi
  simp only [mixed, sum_singleton, ite_eq_left he, one_mul]
  exact prod_eq_zero (mem_sdiff.mpr ⟨hiJ, hiE⟩) hzero

variable [Fintype ι]

/-- Charge a point with at least r zero coordinates to its k-coordinate
erasures. Each projected sample contributes only its largest weight. -/
theorem zero_tail (J : Finset ι) (X : Finset (ι → K)) (w : (ι → K) → ℝ)
    (hw : ∀ x ∈ X, 0 ≤ w x) (k r : ℕ) (hkr : k ≤ r) :
    ∑ x ∈ X with r ≤ (J.filter fun i => x i = 0).card, w x ≤
      (∑ I ∈ J.powersetCard k, projectionMass X w I) / (r.choose k : ℝ) := by
  refine mixedTail_le {J} (fun _ => 1) J X w
    (fun x => (J.filter fun i => x i = 0).card) k r hkr hw
    (mem_singleton_self J) one_ne_zero ?_ ?_
  · intro F hF hs
    exact (hs.2 (mem_singleton.mp hF ▸ Subset.rfl)).elim
  · exact fun x _ E he hlt => product_vanish J E x he hlt

/-- The unit-weight case counts distinct projections, even for irregular X. -/
theorem zero_count (J : Finset ι) (X : Finset (ι → K)) (k r : ℕ) (hkr : k ≤ r) :
    ((X.filter fun x => r ≤ (J.filter fun i => x i = 0).card).card : ℝ) ≤
      (∑ I ∈ J.powersetCard k, ((X.image (outside I)).card : ℝ)) / (r.choose k : ℝ) := by
  simpa [projectionMass_one] using zero_tail J X (fun _ => 1) (fun _ _ => zero_le_one) k r hkr

end GoldbachCircleToolkit.MultiplicityProjectionDemo
