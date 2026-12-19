import GoldbachCircleToolkit.SparseFourierSpacingKit

/-! # Haar energy of finite Fourier sums with repeated frequencies

Group the coefficients before applying Parseval. This keeps cancellation
between indices that have the same frequency. For an upper bound it also
suffices to know the largest number of indices sharing a frequency.
-/

open Finset MeasureTheory

namespace GoldbachCircleToolkit.HaarFrequencyFiber

variable {ι : Type*}

/-- On the unit circle with probability Haar measure, the energy of a finite
Fourier sum is the sum of the squared norms of the grouped coefficients. -/
theorem energy_eq_sum_fibers (s : Finset ι) (k : ι → ℤ) (a : ι → ℂ) :
    (∫ x : UnitAddCircle, ‖∑ i ∈ s, a i * fourier (k i) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ s.image k, ‖∑ i ∈ s with k i = n, a i‖ ^ 2 := by
  let c (n : ℤ) := ∑ i ∈ s with k i = n, a i
  have regroup (x : UnitAddCircle) :
      ∑ i ∈ s, a i * fourier (k i) x = ∑ n ∈ s.image k, c n * fourier n x := by
    rw [← sum_fiberwise_of_maps_to (g := k) (t := s.image k)
      (fun _ hi => mem_image_of_mem k hi)]
    refine sum_congr rfl fun n _ => ?_
    unfold c
    rw [Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [regroup]
  exact SparseFourierSpacingKit.SparseRowParseval.haar_finset
    (s.image k) id (fun _ _ _ _ h => h) c

/-- A bound on the size of every frequency fiber controls the energy on
any subset. The right side retains the individual coefficient norms. -/
theorem set_energy_le_of_multiplicity (s : Finset ι) (k : ι → ℤ) (a : ι → ℂ)
    (S : Set UnitAddCircle) {M : ℝ}
    (hm : ∀ n ∈ s.image k, ((s.filter fun i => k i = n).card : ℝ) ≤ M) :
    (∫ x in S, ‖∑ i ∈ s, a i * fourier (k i) x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      M * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have hc : Continuous fun x : UnitAddCircle => ‖∑ i ∈ s, a i * fourier (k i) x‖ ^ 2 := by
    fun_prop
  refine (setIntegral_le_integral
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [energy_eq_sum_fibers, ← sum_fiberwise_of_maps_to (g := k) (t := s.image k)
    (fun _ hi => mem_image_of_mem k hi) (fun i => ‖a i‖ ^ 2), Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (hm n hn) (sum_nonneg fun _ _ => sq_nonneg _)))

end GoldbachCircleToolkit.HaarFrequencyFiber
