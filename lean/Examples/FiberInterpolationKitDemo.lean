import GoldbachCircleToolkit.FiberInterpolationKit
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Coefficient bounds and logarithmic growth on a polydisc

Independent formulation of OpenAI, *Arithmetic tensor geometry*, Lemma 16.6,
p. 82. The constant precedes all quantifiers over the degree, the volume
fraction, and the sampling region.
-/

namespace GoldbachCircleToolkit.FiberInterpolation

open Finset Metric MeasureTheory

/-- A bound on sample values controls even the coefficients away from the top degree. -/
theorem polydiscCoefficientDemo {n : ℕ} (D : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ)
    {E : Set (Fin n → ℂ)} {θ M : ℝ} (hr : ∀ i, 0 < r i) (hθ : 0 < θ)
    (hE : NullMeasurableSet E volume)
    (hsub : E ⊆ Set.univ.pi (fun i => closedBall (c i) (r i)))
    (hvol : ENNReal.ofReal θ * volume (Set.univ.pi (fun i => closedBall (c i) (r i))) ≤
      volume E) (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hev : ∀ z ∈ E, ‖MvPolynomial.eval z p‖ ≤ M) (k : Fin n →₀ ℕ) :
    ‖p.coeff k‖ ≤ (D + 1 : ℝ) ^ n *
      (M * ∏ i, ((1 + (‖c i‖ + r i)) / (r i * √(θ / (n * D + 1)))) ^ D) := by
  obtain ⟨s, a, hs, hc, ha, heq⟩ := exists_coeff_recovery_polydisc D c r hr hθ hE hsub hvol
  rw [heq p hp k]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_card_nsmul s (fun z => ‖MvPolynomial.eval z p * a z k‖)
    (M * ∏ i, ((1 + (‖c i‖ + r i)) / (r i * √(θ / (n * D + 1)))) ^ D)
    (fun z hz => by
      rw [norm_mul]
      exact mul_le_mul (hev z (hs hz)) (ha z hz k) (norm_nonneg _) hM)
  simpa only [hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h

private theorem log_factor (K q : ℝ) (hq : 2 ≤ q) :
    Real.posLog (K * q) ≤ (Real.posLog K * 2 + 1) * Real.log q := by
  have h2 : 1 ≤ 2 * Real.log q := by
    have hl := (Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))).trans
      (Real.log_le_log (by norm_num) hq)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 * (1 - 2⁻¹))
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hq' : 1 ≤ |q| := (one_le_two.trans hq).trans (le_abs_self _)
  refine Real.posLog_mul.trans ?_
  rw [Real.posLog_eq_log hq', add_mul, one_mul]
  refine add_le_add ?_ le_rfl
  rw [mul_assoc]
  exact le_mul_of_one_le_right Real.posLog_nonneg h2

private theorem scale_bound (n D : ℕ) {θ A r : ℝ} (hθ : 0 < θ) (hle : θ ≤ 1)
    (hA : 0 ≤ A) (hr : 0 < r) :
    A / (r * √(θ / (n * D + 1))) ≤ (A / r * (n + 1)) * ((D + 2) / θ) := by
  let t := θ / (n * D + 1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 :=
    (div_le_one (by positivity)).mpr (hle.trans (le_add_of_nonneg_left (by positivity)))
  have hsq : t ≤ √t := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right ht.le ht')
  have hn : (n : ℝ) * D + 1 ≤ (n + 1 : ℝ) * (D + 2) := by
    rw [add_mul, one_mul, mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (one_le_two.trans (le_add_of_nonneg_left (by positivity)))
  calc
    _ = A / r / √t := (div_div _ _ _).symm
    _ ≤ A / r / t := div_le_div₀ (div_nonneg hA hr.le) le_rfl ht hsq
    _ = A / r * ((n : ℝ) * D + 1) / θ := div_div_eq_mul_div _ _ _
    _ ≤ A / r * ((n + 1 : ℝ) * (D + 2)) / θ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (div_nonneg hA hr.le)) hθ.le
    _ = _ := by rw [← mul_assoc, mul_div_assoc]

/-- The positive logarithms of all recovery multipliers have a common bound of
order `(D + 1) * log ((D + 2) / θ)`. This includes zero multipliers. -/
theorem polydiscLogDemo {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ E : Set (Fin n → ℂ), NullMeasurableSet E volume →
        E ⊆ Set.univ.pi (fun i => closedBall (c i) (r i)) →
        ENNReal.ofReal θ * volume (Set.univ.pi (fun i => closedBall (c i) (r i))) ≤ volume E →
        ∃ (s : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → (Fin n →₀ ℕ) → ℂ),
          ↑s ⊆ E ∧ #s = (D + 1) ^ n ∧
          (∀ z ∈ s, ∀ k, Real.posLog ‖a z k‖ ≤ C * (D + 1) * Real.log ((D + 2) / θ)) ∧
          ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ D → ∀ k,
            p.coeff k = ∑ z ∈ s, MvPolynomial.eval z p * a z k := by
  let K (i) := (1 + (‖c i‖ + r i)) / r i * (n + 1)
  refine ⟨∑ i, (Real.posLog (K i) * 2 + 1), ?_, ?_⟩
  · exact sum_nonneg fun _ _ => add_nonneg
      (mul_nonneg Real.posLog_nonneg (by norm_num)) zero_le_one
  intro D θ hθ hle E hE hsub hvol
  obtain ⟨s, a, hs, hc, ha, hp⟩ := exists_coeff_recovery_polydisc D c r hr hθ hE hsub hvol
  refine ⟨s, a, hs, hc, ?_, hp⟩
  intro z hz k
  have hq : 2 ≤ ((D : ℝ) + 2) / θ := by
    rw [le_div_iff₀ hθ]
    exact (mul_le_of_le_one_right (by norm_num) hle).trans (le_add_of_nonneg_left (by positivity))
  refine (Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans (norm_nonneg _))
    (ha z hz k)).trans ((Real.posLog_prod _ _).trans ?_)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi := hr i
  have hb := scale_bound n D hθ hle (A := 1 + (‖c i‖ + r i)) (by positivity) hi
  have hbase : 0 ≤ (1 + (‖c i‖ + r i)) / (r i * √(θ / (n * D + 1))) := by positivity
  have hl := (Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans hbase) hb).trans
    (log_factor (K i) _ hq)
  rw [Real.posLog_pow]
  calc
    _ ≤ (D + 1 : ℝ) * ((Real.posLog (K i) * 2 + 1) * Real.log ((D + 2) / θ)) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hl Real.posLog_nonneg (by positivity)
    _ = _ := by ring

end GoldbachCircleToolkit.FiberInterpolation
