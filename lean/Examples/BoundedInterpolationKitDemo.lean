import GoldbachCircleToolkit.BoundedInterpolationKit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sampling in a complex disk

Independent one-variable specialization of OpenAI, *Arithmetic tensor geometry*
(December 2026), Lemma 16.6, p. 82. The power estimate is explicit, including
the constant-polynomial case.
-/

namespace GoldbachCircleToolkit.BoundedInterpolation

open Finset Metric Polynomial MeasureTheory
open scoped ENNReal

variable {E : Set ℂ} {R θ : ℝ}

/-- A set containing a fraction `θ` of the disk's area supports coefficient recovery.
The sample locations and weights are independent of the input polynomial. -/
theorem diskRecoveryDemo (D : ℕ) (hR : 0 < R) (hθ : 0 < θ) (hE : E ⊆ closedBall 0 R)
    (harea : ENNReal.ofReal θ * volume (closedBall (0 : ℂ) R) ≤ volume E) :
    ∃ (s : Finset ℂ) (a : ℂ → ℕ → ℂ), ↑s ⊆ E ∧ #s = D + 1 ∧
      (∀ x ∈ s, ∀ k, ‖a x k‖ ≤ ((1 + R) / (R * √(θ / (D + 1)))) ^ D) ∧
      ∀ p : ℂ[X], p.natDegree ≤ D → ∀ k, p.coeff k = ∑ x ∈ s, p.eval x * a x k := by
  let δ := R * √(θ / (D + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsq : (D : ℝ) * δ ^ 2 < θ * R ^ 2 := by
    calc
      _ < ((D : ℝ) + 1) * δ ^ 2 :=
        mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = θ * R ^ 2 := by
        unfold δ
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_left_comm,
          mul_div_cancel₀ _ (by positivity), mul_comm]
  have area (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
      ENNReal.ofReal a * volume (closedBall (0 : ℂ) r) =
        ENNReal.ofReal (a * r ^ 2 * (NNReal.pi : ℝ)) := by
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul (mul_nonneg ha (sq_nonneg _)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_pow hr, ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hmass : (D : ℝ≥0∞) * volume (closedBall (0 : ℂ) δ) < volume E := by
    refine lt_of_lt_of_le ?_ harea
    rw [← ENNReal.ofReal_natCast, area _ _ (by positivity) hδ.le, area _ _ hθ.le hR.le]
    have hπ : 0 < (NNReal.pi : ℝ) := NNReal.pi_pos
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mul_lt_mul_of_pos_right hsq hπ)
  have hball (x : ℂ) (_ : x ∈ E) :
      volume (closedBall x δ) ≤ volume (closedBall (0 : ℂ) δ) := by
    rw [Complex.volume_closedBall, Complex.volume_closedBall]
  obtain ⟨s, a, hs, hc, _, ha, hp⟩ := exists_bounded_coeff_recovery hE hδ hball hmass
  exact ⟨s, a, hs, hc, ha, hp⟩

/-- Uniform error in the samples gives an explicit error bound on every coefficient. -/
theorem sampleErrorDemo (D : ℕ) (hR : 0 < R) (hθ : 0 < θ) (hE : E ⊆ closedBall 0 R)
    (harea : ENNReal.ofReal θ * volume (closedBall (0 : ℂ) R) ≤ volume E) :
    ∃ (s : Finset ℂ) (a : ℂ → ℕ → ℂ), ↑s ⊆ E ∧ #s = D + 1 ∧
      ∀ (p : ℂ[X]) (_ : p.natDegree ≤ D) (g : ℂ → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ s, ‖p.eval x - g x‖ ≤ ε) → ∀ k,
        ‖p.coeff k - ∑ x ∈ s, g x * a x k‖ ≤
          (D + 1 : ℝ) * (ε * ((1 + R) / (R * √(θ / (D + 1)))) ^ D) := by
  obtain ⟨s, a, hs, hc, ha, heval⟩ := diskRecoveryDemo D hR hθ hE harea
  refine ⟨s, a, hs, hc, ?_⟩
  intro p hp g ε hε hg k
  rw [heval p hp k, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_card_nsmul s (fun x => ‖p.eval x * a x k - g x * a x k‖)
    (ε * ((1 + R) / (R * √(θ / (D + 1)))) ^ D) (fun x hx => by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hg x hx) (ha x hx k) (norm_nonneg _) hε)
  simpa only [hc, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

end GoldbachCircleToolkit.BoundedInterpolation
