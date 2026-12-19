import Mathlib

/-!
# Small analytic estimates that analytic number theory keeps re-proving

Seven unrelated but much-repeated estimates from the upstream task repository
`CGandGameEngineLearner/goldbach-proofs`.  A per-task scan of `lean/Conjectures` there finds
`eventually_log_rpow_le_rpow` in 41 tasks and each of the other six in 31.  They are collected here
because each is a few lines and none was easy to find under a library name.

* `eventually_log_rpow_le_rpow`: every positive power beats every power of the logarithm;
* `finite_positive_lower`: a positive function on a finite set has a positive lower bound;
* `power_series_tail_bound`: the tail of a power series with geometrically bounded coefficients;
* `analyticAt_iteratedDeriv_local`, `vertical_contDiff`, `vertical_iteratedDeriv`: an analytic
  function along an affine line;
* `fourierInv_decay`: Fourier decay from an integrable derivative.

## Attribution

**Adapted.**  The statements are those of `lean/Conjectures/Goldbach/VinogradovThreePrimes.lean`
(`CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).  The proofs are upstream's, except
`finite_positive_lower`, which is proved through `Finset.exists_min_image` instead of by induction
on the set.  `docs/attribution.d/AnalyticEstimatesKit.md` has the account.
-/
namespace GoldbachCircleToolkit.AnalyticEstimates

open Finset Filter MeasureTheory

/-! ### Growth of the logarithm -/

/-- Every positive power beats every power of the logarithm, eventually. -/
theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ a ≤ x ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using h

/-! ### A positive lower bound on a finite set -/

/-- A function that is positive on a finite set has a positive lower bound there. -/
theorem finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ S, c ≤ f i := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := S.exists_min_image f h
    exact ⟨f x, hf x hx, fun i hi => hmin i hi⟩

/-! ### Tails of power series -/

/-- The tail of a power series with coefficients bounded by `M / r ^ n`, as a geometric series. -/
theorem power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M / r ^ n) (N : ℕ) :
    |∑' n : ℕ, a (n + N) * z ^ (n + N)| ≤ M * (z / r) ^ N / (1 - z / r) := by
  have hρ : 0 ≤ z / r := div_nonneg hz hr.le
  have hρ1 : z / r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M * (z / r) ^ N)
  have hbound (n : ℕ) : ‖a (n + N) * z ^ (n + N)‖ ≤ (M * (z / r) ^ N) * (z / r) ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M / r ^ (n + N)) * z ^ (n + N) :=
        mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M * (z / r) ^ (n + N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n + N) * z ^ (n + N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n + N) * z ^ (n + N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M * (z / r) ^ N) * (z / r) ^ n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hρ1]; rfl

/-! ### Derivatives along a line -/

/-- An analytic function has analytic derivatives. -/
theorem analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- An analytic function is smooth along any affine line. -/
theorem vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z + a * t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z + a * t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t : ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

/-- The `n`-th derivative along the line `t ↦ z + a * t`, in terms of the `n`-th derivative of `f`. -/
theorem vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z + a * t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z + a * t)) =
      fun t : ℝ => a ^ n * iteratedDeriv n f (z + a * t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z + a * t) a t := by
      convert (((hasDerivAt_id (t : ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t
      ha).const_mul (a ^ n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hd.deriv

/-! ### Fourier decay -/

open scoped FourierTransform in
/-- If the `n`-th derivative of `g` is integrable with `L^1`-norm at most `M`, the Fourier
transform of `g` decays like `M / |u| ^ n`. -/
theorem fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M / |u| ^ n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (hg.of_le le_top) (fun n _ => hi n)
    (n := n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he, norm_smul, norm_pow] at hn'
  have hc : ‖(2 : ℂ) * Real.pi * Complex.I * (-u)‖ = 2 * Real.pi * |u| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u| ^ n ≤ (2 * Real.pi * |u|) ^ n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

end GoldbachCircleToolkit.AnalyticEstimates
