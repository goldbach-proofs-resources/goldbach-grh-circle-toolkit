import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Coefficient recovery from separated samples

Independent reformulations of W. Gautschi, *On inverses of Vandermonde and
confluent Vandermonde matrices* (1962), pp. 118–119, (2.1) and Theorem 1,
and the one-variable argument in OpenAI, *Arithmetic tensor geometry*
(December 2026), Lemma 16.6, p. 82. A common set of evaluation points works
for every polynomial within the degree budget and every coefficient index.
-/

namespace GoldbachCircleToolkit.BoundedInterpolation

open Finset Metric Polynomial MeasureTheory
open scoped ENNReal

variable {𝕜 : Type*} [NormedField 𝕜]

private theorem sum_mul_X_le (p : 𝕜[X]) (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ k ∈ range m, ‖(p * X).coeff k‖ * w ^ k ≤
      (∑ k ∈ range m, ‖p.coeff k‖ * w ^ k) * w := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', coeff_mul_X_zero, norm_zero, zero_mul, add_zero]
    simp only [coeff_mul_X, pow_succ, ← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_succ m)) (fun _ _ _ => by positivity)) hw

private theorem sum_basisDivisor_mul_le (p : 𝕜[X]) (x y : 𝕜) (m : ℕ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∑ k ∈ range m, ‖(Lagrange.basisDivisor x y * p).coeff k‖ * w ^ k ≤
      (w + ‖y‖) / ‖x - y‖ * ∑ k ∈ range m, ‖p.coeff k‖ * w ^ k := by
  rw [Lagrange.basisDivisor, mul_assoc, mul_comm (X - C y) p, mul_sub]
  let S := ∑ k ∈ range m, ‖p.coeff k‖ * w ^ k
  calc
    _ ≤ ‖x - y‖⁻¹ * ((∑ k ∈ range m, ‖(p * X).coeff k‖ * w ^ k) + S * ‖y‖) := by
      dsimp only [S]
      rw [sum_mul, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [coeff_C_mul, coeff_sub, coeff_mul_C, norm_mul, norm_inv]
      calc
        _ ≤ ‖x - y‖⁻¹ * (‖(p * X).coeff k‖ + ‖p.coeff k * y‖) * w ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
            (by positivity)) (by positivity)
        _ = _ := by rw [norm_mul]; ring
    _ ≤ ‖x - y‖⁻¹ * (S * w + S * ‖y‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (sum_mul_X_le p m hw) le_rfl) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; dsimp only [S]; ring

/-- Weighted row bound for an inverse Vandermonde matrix, independently reformulated
from Gautschi (1962), Theorem 1, (3.1), p. 119. The nodes are a finite set, so each
denominator is nonzero. For `x ∈ s`, take `w = 1` and `m = s.card` for the full row. -/
theorem sum_norm_coeff_basis_le [DecidableEq 𝕜] (s : Finset 𝕜) (x : 𝕜)
    (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ k ∈ range m, ‖(Lagrange.basis s id x).coeff k‖ * w ^ k ≤
      ∏ y ∈ s.erase x, (w + ‖y‖) / ‖x - y‖ := by
  rw [Lagrange.basis]
  simp only [id_eq]
  induction s.erase x using Finset.induction_on with
  | empty =>
    cases m with
    | zero => simp
    | succ m => simp [sum_range_succ', coeff_one]
  | @insert y t hy ih =>
    rw [prod_insert hy, prod_insert hy]
    exact (sum_basisDivisor_mul_le _ _ _ _ hw).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-- A greedy step from the one-variable proof of OpenAI, *Arithmetic tensor geometry*,
Lemma 16.6, p. 82, independently reformulated for a measure on a pseudometric space.
If `D` closed balls centered in `E` cannot account for its mass, one can choose
`D + 1` points more than `δ` apart. No measurability of `E` or of the balls is required. -/
theorem exists_separated_of_measure {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} {E : Set α} {D : ℕ} {δ : ℝ} {V : ℝ≥0∞} (hδ : 0 ≤ δ)
    (hball : ∀ x ∈ E, μ (closedBall x δ) ≤ V) (hmass : (D : ℝ≥0∞) * V < μ E) :
    ∃ s : Finset α, ↑s ⊆ E ∧ #s = D + 1 ∧
      (s : Set α).Pairwise (fun x y => δ < dist x y) := by
  classical
  suffices ∀ n : ℕ, n ≤ D + 1 → ∃ s : Finset α, ↑s ⊆ E ∧ #s = n ∧
      (s : Set α).Pairwise (fun x y => δ < dist x y) from this _ le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    have hle : n ≤ D := Nat.le_of_succ_le_succ hn
    obtain ⟨s, hs, hcard, hsep⟩ := ih (hle.trans (Nat.le_succ D))
    have hsmall : μ (⋃ x ∈ s, closedBall x δ) < μ E := by
      calc
        _ ≤ ∑ x ∈ s, μ (closedBall x δ) := measure_biUnion_finset_le _ _
        _ ≤ #s • V := sum_le_card_nsmul _ _ _ fun x hx => hball x (hs hx)
        _ ≤ (D : ℝ≥0∞) * V := by
          rw [hcard, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le
        _ < _ := hmass
    obtain ⟨x, hx, hout⟩ := Set.not_subset.mp (fun h => hsmall.not_ge (measure_mono h))
    have hfar (y) (hy : y ∈ s) : δ < dist x y := by
      exact lt_of_not_ge fun h => hout (Set.mem_iUnion₂.mpr ⟨y, hy, mem_closedBall.mpr h⟩)
    have hnew : x ∉ s := fun h => (hfar x h).not_ge (by simpa using hδ)
    refine ⟨insert x s, ?_, by rw [card_insert_of_notMem hnew, hcard], ?_⟩
    · rw [coe_insert]
      exact Set.insert_subset hx hs
    · rw [coe_insert, Set.pairwise_insert]
      exact ⟨hsep, fun y hy _ => ⟨hfar y hy, by rw [dist_comm]; exact hfar y hy⟩⟩

/-- All coefficients can be read from the same `D + 1` sample values with uniformly
bounded multipliers. Independent normed-field version of the one-variable argument
in OpenAI, *Arithmetic tensor geometry*, Lemma 16.6, p. 82, using Gautschi (1962),
Theorem 1, p. 119. Only an upper bound on the mass of a ball is needed. -/
theorem exists_bounded_coeff_recovery [MeasurableSpace 𝕜] {μ : Measure 𝕜}
    {E : Set 𝕜} {D : ℕ} {R δ : ℝ} {V : ℝ≥0∞} (hE : E ⊆ closedBall 0 R)
    (hδ : 0 < δ) (hball : ∀ x ∈ E, μ (closedBall x δ) ≤ V)
    (hmass : (D : ℝ≥0∞) * V < μ E) :
    ∃ (s : Finset 𝕜) (a : 𝕜 → ℕ → 𝕜), ↑s ⊆ E ∧ #s = D + 1 ∧
      (s : Set 𝕜).Pairwise (fun x y => δ < dist x y) ∧
      (∀ x ∈ s, ∀ k, ‖a x k‖ ≤ ((1 + R) / δ) ^ D) ∧
      ∀ p : 𝕜[X], p.natDegree ≤ D → ∀ k, p.coeff k = ∑ x ∈ s, p.eval x * a x k := by
  classical
  obtain ⟨s, hs, hcard, hsep⟩ := exists_separated_of_measure hδ.le hball hmass
  refine ⟨s, fun x k => (Lagrange.basis s id x).coeff k, hs, hcard, hsep, ?_, ?_⟩
  · intro x hx k
    have hnorm (y) (hy : y ∈ s) : ‖y‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using hE (hs hy)
    have hR := (norm_nonneg x).trans (hnorm x hx)
    have hrow := sum_norm_coeff_basis_le s x (k + 1) (w := 1) zero_le_one
    simp only [one_pow, mul_one] at hrow
    calc
      _ ≤ ∑ j ∈ range (k + 1), ‖(Lagrange.basis s id x).coeff j‖ :=
        single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_self k))
      _ ≤ _ := hrow
      _ ≤ ∏ _y ∈ s.erase x, (1 + R) / δ := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun y hy => ?_
        obtain ⟨hyx, hys⟩ := mem_erase.mp hy
        have hxy : δ < dist x y := hsep hx hys (Ne.symm hyx)
        rw [dist_eq_norm] at hxy
        exact div_le_div₀ (by positivity) (add_le_add le_rfl (hnorm y hys)) hδ hxy.le
      _ = _ := by rw [prod_const, card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
  · intro p hp k
    have hdeg : p.degree < #s := degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by rw [hcard]; exact Nat.lt_succ_of_le hp))
    have heq := congrArg (fun q : 𝕜[X] => q.coeff k)
      (Lagrange.eq_interpolate (s := s) (v := id) (Set.injOn_id _) hdeg)
    simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id_eq] using heq

end GoldbachCircleToolkit.BoundedInterpolation
