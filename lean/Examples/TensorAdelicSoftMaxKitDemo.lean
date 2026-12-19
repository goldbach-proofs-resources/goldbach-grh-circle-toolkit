import GoldbachCircleToolkit.TensorAdelicSoftMaxKit

/-!
# Examples for `GoldbachCircleToolkit.TensorAdelicSoftMax`

Concrete sanity instantiations of the soft-max combinators, dual-error noise threshold,
Euclidean CAT(0) midpoint contraction, finite-place adelic balance, and group-orbit transfer.
-/

noncomputable section

namespace GoldbachCircleToolkitExamples.TensorAdelicSoftMaxKitDemo

open GoldbachCircleToolkit.TensorAdelicSoftMax

/-- Binary soft-max of `(0, 0)` with unit temperature `w = 1` lies strictly in `(0, log 2]`. -/
theorem demo_softMax_zero_zero :
    (0 : ℝ) < softMax 1 0 0 ∧ softMax 1 0 0 ≤ Real.log 2 := by
  refine ⟨?_, ?_⟩
  · simpa using max_lt_softMax (w := 1) one_pos 0 0
  · simpa using softMax_le_max_add_log_two (w := 1) one_pos 0 0

/-- At `q = 1`, the critical dual-error noise threshold is `1 / √2`, so `ε = 1/2` stays strictly
    inside the non-trivial cut-rank regime (`1 + (1/2)/√(3/4) < 2`). -/
theorem demo_half_noise_below_threshold :
    1 + (1 / 2 : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < (2 : ℝ) ^ (1 : ℝ) := by
  rw [noise_ratio_lt_two_rpow_iff (by norm_num) (by norm_num) one_pos,
      criticalNoiseThreshold_one]
  have hlt : (1 / 2 : ℝ) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  exact (sq_lt_sq₀ (by norm_num) hpos).mp hlt

/-- Concrete Euclidean CAT(0) midpoint identity on `ℝ`: midpoint of `0` and `2` is `1`,
    giving `‖z - 1‖^2 = (1/2)‖z‖^2 + (1/2)‖z - 2‖^2 - 1`. -/
theorem demo_cat0_midpoint_real (z : ℝ) :
    ‖z - (1 : ℝ)‖ ^ 2 = (1 / 2 : ℝ) * ‖z - 0‖ ^ 2 + (1 / 2 : ℝ) * ‖z - 2‖ ^ 2 - 1 := by
  have h := euclid_cat0_midpoint_eq (E := ℝ) z 0 2
  have hmid : ((1 / 2 : ℝ) • ((0 : ℝ) + 2)) = (1 : ℝ) := by norm_num
  have hdist : ‖(0 : ℝ) - 2‖ ^ 2 = 4 := by norm_num
  rw [hmid, hdist] at h
  linarith

/-- Concrete 3-place adelic balance (`{0}` Archimedean, `{1, 2}` finite places). -/
theorem demo_adelic_balance_three_places :
    (3 : ℝ) ≤ (1 : ℝ) + 2 := by
  let φ : ℕ → ℝ := fun v => if v = 0 then 3 else if v = 1 then -1 else -2
  let d : ℕ → ℝ := fun v => if v = 1 then 1 else 2
  have hdisj : Disjoint ({0} : Finset ℕ) ({1, 2} : Finset ℕ) := by decide
  have hprod : ∑ v ∈ ({0} : Finset ℕ) ∪ ({1, 2} : Finset ℕ), φ v = 0 := by
    have hunion : ({0} : Finset ℕ) ∪ ({1, 2} : Finset ℕ) = {0, 1, 2} := by decide
    rw [hunion]
    simp [φ]
    norm_num
  have hfin : ∀ v ∈ ({1, 2} : Finset ℕ), 0 ≤ φ v + d v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [φ, d]
  have h := adelic_product_formula_arch_le hdisj hprod hfin
  simpa [φ, d] using h

end GoldbachCircleToolkitExamples.TensorAdelicSoftMaxKitDemo
