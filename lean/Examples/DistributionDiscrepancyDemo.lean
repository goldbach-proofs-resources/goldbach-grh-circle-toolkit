import GoldbachCircleToolkit.DistributionDiscrepancy

/-!
# Examples of integration from cumulative counts

The jump test includes the atom at the threshold. Two point masses show
that the coefficient of variation for equal masses cannot be lowered.
The last example gives a separate cost to each coordinate.
-/

namespace GoldbachCircleToolkit.DistributionDiscrepancy.Examples

open MeasureTheory Set Filter
noncomputable section

/-- A jump of size one at any threshold in the interior of the unit interval. -/
theorem threshold {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 1)
    (hd : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ) :
    |(∫ x, if a ≤ x then (1:ℝ) else 0 ∂μ) -
      (∫ x, if a ≤ x then (1:ℝ) else 0 ∂ν)| ≤ δ := by
  let f (x : ℝ) : ℝ := if a ≤ x then 1 else 0
  have hm : MonotoneOn f (Icc 0 1) := by
    intro x _ y _ hxy
    unfold f
    split_ifs <;> linarith
  have hv := hm.eVariationOn_eq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp only [inter_self,f,ite_eq_left ha',ite_eq_right ha.not_ge,sub_zero] at hv
  have hb : BoundedVariationOn f (Icc 0 1) := by
    unfold BoundedVariationOn
    rw [hv]
    exact ENNReal.ofReal_ne_top
  have he := integral_bound_of_mass_eq zero_le_one hμ hν (by simp) hd hb
  simpa only [f,hv,ENNReal.toReal_ofReal zero_le_one,one_mul] using he

/-- Both the integral discrepancy and the largest discrepancy of a lower ray
equal one for these two point masses. -/
theorem sharp :
    (∀ t : ℝ, |(Measure.dirac (0:ℝ)).real (Iic t) -
        (Measure.dirac (1:ℝ)).real (Iic t)| ≤ 1) ∧
    |(Measure.dirac (0:ℝ)).real (Iic 0) - (Measure.dirac (1:ℝ)).real (Iic 0)| = 1 ∧
    |(∫ x : ℝ, if 1/2 ≤ x then (1:ℝ) else 0 ∂Measure.dirac 0) -
      (∫ x : ℝ, if 1/2 ≤ x then (1:ℝ) else 0 ∂Measure.dirac 1)| = 1 := by
  simp only [measureReal_def,Measure.dirac_apply,Set.indicator,Pi.one_apply,mem_Iic,integral_dirac]
  refine ⟨fun t => ?_,?_,?_⟩
  · split_ifs <;> norm_num
  · norm_num
  · norm_num

/-- Nonnegative weights on a linear statistic of independent samples in [0,1]. -/
theorem coordinate_sum {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (w δ : Fin (n+1) → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Icc 0 1) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Icc 0 1)
    (hc : ∀ j v, |(μ j).real (Iic v) - (ν j).real (Iic v)| ≤ δ j) :
    |(∫ u, ∑ j, w j * u j ∂Measure.pi μ) -
     (∫ u, ∑ j, w j * u j ∂Measure.pi ν)| ≤ ∑ j, w j * δ j := by
  apply probability_bound (V:=w) zero_le_one (by fun_prop) hμ hν hc
  intro j u _
  let g := fun t : ℝ => ∑ i, w i * Function.update u j t i
  let b := ∑ i ∈ Finset.univ.erase j, w i * u i
  have hg (t) : g t = b + w j * t := by
    unfold g b
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hm : MonotoneOn g (Icc 0 1) := by
    intro x _ y _ hxy
    rw [hg,hg]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (hw j)) _
  have hv := hm.eVariationOn_eq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [inter_self,hg,hg,mul_one,mul_zero,add_zero,add_sub_cancel_left] at hv
  change BoundedVariationOn g _ ∧ (eVariationOn g _).toReal ≤ w j
  unfold BoundedVariationOn
  rw [hv,ENNReal.toReal_ofReal (hw j)]
  exact ⟨ENNReal.ofReal_ne_top,le_rfl⟩

end
end GoldbachCircleToolkit.DistributionDiscrepancy.Examples
