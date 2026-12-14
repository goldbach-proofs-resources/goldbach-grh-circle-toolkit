import GoldbachCircleToolkit.FiniteMatrixBiasKit

namespace GoldbachCircleToolkitExamples.FiniteMatrixBiasKit

open Finset Filter GoldbachCircleToolkit.FiniteMatrixBias

/-- For unit total mass and unit mixing mass, apply `small_bias` to both signs
of the matrix to obtain an absolute bound of `4 * t`. -/
theorem normalizedBiasDemo {C t : ℝ} (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι α : Type} (I : Finset ι) (X : Finset α), I.Nonempty →
      ∀ (w : α → ℝ) (a b : α → ι → ℝ) (L : ℝ), 0 ≤ L →
      (∀ x ∈ X, 0 ≤ w x) → (∑ x ∈ X, w x) = 1 → total X I w a b = 1 →
      (∀ x ∈ X, ∀ i ∈ I, 0 ≤ a x i ∧ a x i ≤ L / I.card) →
      (∀ x ∈ X, ∀ j ∈ I, 0 ≤ b x j ∧ b x j ≤ L / I.card) →
      4 * (r : ℝ) ^ 2 * 2 ^ (r * r) * L ^ 2 ≤ t ^ 2 * I.card →
      jointCost X I r w a b ≤ (C * (r : ℝ) ^ k) ^ r →
      ∀ D : ι → ι → ℝ, (∀ i ∈ I, ∀ j ∈ I, |D i j| ≤ 1) → smallCut I D δ →
        |avgEdge X I w a b D| ≤ 4 * t := by
  filter_upwards [small_bias hc ht ht' k] with r hr
  obtain ⟨δ, hδ, bound⟩ := hr
  refine ⟨δ, hδ, ?_⟩
  intro ι α I X hi w a b L hL hw hmass htotal ha hb hsize hcost D hd hs
  have h := bound I X hi w a b L hL hw ha hb hsize hcost
  rw [hmass, htotal] at h
  have hs' : smallCut I (fun i j => -D i j) δ := by
    intro f g hf hg
    simpa only [neg_mul, mul_neg] using hs (fun i => -f i) g
      (fun i hi => by simpa only [abs_neg] using hf i hi) hg
  have lower := h (fun i j => -D i j) (fun i hi j hj => by
    simpa only [abs_neg] using hd i hi j hj) hs'
  have neg : avgEdge X I w a b (fun i j => -D i j) = -avgEdge X I w a b D := by
    simp only [avgEdge, edge, mul_neg, sum_neg_distrib]
  rw [neg] at lower
  exact abs_le.mpr ⟨by linarith only [lower], by linarith only [h D hd hs]⟩

/-- Given a deviation threshold `τ` and an exceptional fraction `η`, choose the accuracy
of the first two moment estimates independently of the matrix dimensions. At most
`η * J.card ^ k` ordered column tuples, with repetitions allowed, deviate by at least `τ`. -/
theorem exceptionalTuplesDemo (k : ℕ) {C τ η : ℝ} (hc : 0 < C) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α ι : Type} (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι),
      0 < J.card → 0 ≤ w → (∀ m ∈ B, ∀ h ∈ J, 0 ≤ K m h) → w * B.card ≤ C →
      (J.card : ℝ) * (w * B.card - δ) ≤ ∑ i ∈ J, columnSum B w K i →
      (∑ i ∈ J, ∑ j ∈ J, (columnPair B w K i j) ^ 2) ≤
        ((w * B.card) ^ 2 + δ) * (J.card : ℝ) ^ 2 →
      (∑ i ∈ tuples J (2 * k), (columnMoment B w K (2 * k) i) ^ 2) ≤
        C * (J.card : ℝ) ^ (2 * k) →
      (((tuples J k).filter fun i =>
        τ ≤ |columnMoment B w K k i - w * B.card|).card : ℝ) ≤ η * (J.card : ℝ) ^ k := by
  obtain ⟨δ, hδ, lift⟩ := moment_lift k hc (show 0 < η * τ ^ 2 by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro α ι B w K J hJ hw hK hm h₁ h₂ hhigh
  let S := tuples J k
  let d (i : Fin k → ι) := columnMoment B w K k i - w * B.card
  let E := S.filter fun i => τ ≤ |d i|
  apply le_of_mul_le_mul_right _ (show 0 < τ ^ 2 by positivity)
  calc
    (E.card : ℝ) * τ ^ 2 = ∑ _i ∈ E, τ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, (d i) ^ 2 := by
      refine sum_le_sum fun i hi => sq_le_sq.mpr ?_
      rw [abs_of_pos hτ]
      exact (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ S, (d i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (d i)
    _ ≤ η * τ ^ 2 * (J.card : ℝ) ^ k := lift B w K J hJ hw hK hm h₁ h₂ hhigh
    _ = η * (J.card : ℝ) ^ k * τ ^ 2 := by ring

end GoldbachCircleToolkitExamples.FiniteMatrixBiasKit
