/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.ThresholdStability

section Slices
open Finset

variable {X : Type*} (s : Finset X) (T : Finset ℝ) (a w : X → ℝ) {δ : ℝ}
  (hw : ∀ x ∈ s, 0 ≤ w x)
  (hsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2 * δ ≤ |t - u|)

include hsep in
private theorem at_most_one (v : ℝ) :
    (T.filter fun t => |v - t| < δ).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro t ht u hu
  obtain ⟨ht, hvt⟩ := mem_filter.mp ht
  obtain ⟨hu, hvu⟩ := mem_filter.mp hu
  by_contra hn
  have h := hsep t ht u hu hn
  rw [abs_lt] at hvt hvu
  exact h.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

include hw hsep

/-- Open strips of radius δ around separated thresholds share at most the total weight. -/
theorem sum_slices :
    ∑ t ∈ T, ∑ x ∈ s with |a x - t| < δ, w x ≤ ∑ x ∈ s, w x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hw x hx) (by exact_mod_cast at_most_one T hsep (a x))

/-- A nonempty menu contains a strip with at most the average share of the weight. -/
theorem exists_slice (hne : T.Nonempty) :
    ∃ t ∈ T, (∑ x ∈ s with |a x - t| < δ, w x) * (T.card : ℝ) ≤ ∑ x ∈ s, w x := by
  let f := fun t => ∑ x ∈ s with |a x - t| < δ, w x
  obtain ⟨t, ht, hmin⟩ := exists_min_image T f hne
  refine ⟨t, ht, ?_⟩
  calc
    f t * (T.card : ℝ) = ∑ _u ∈ T, f t := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ T, f u := sum_le_sum hmin
    _ ≤ ∑ x ∈ s, w x := sum_slices s T a w hw hsep

end Slices

section Crossing
open Finset

private theorem gap_le_error {a b t δ : ℝ} (hl : min a b ≤ t) (hr : t ≤ max a b)
    (hg : δ ≤ |a - t|) : δ ≤ |a - b| := by
  refine hg.trans (abs_le.mpr ⟨?_, ?_⟩)
  · rcases le_max_iff.mp hr with h | h
    · linarith [abs_nonneg (a - b)]
    · linarith [neg_le_abs (a - b)]
  · rcases min_le_iff.mp hl with h | h
    · linarith [abs_nonneg (a - b)]
    · linarith [le_abs_self (a - b)]

variable {I : Type*} (s : Finset I) (w : I → ℝ)

/-- For nonnegative weights, bound all closed crossings, including endpoint ties. -/
theorem crossing_mass (a b : I → ℝ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s with min (a i) (b i) ≤ t ∧ t ≤ max (a i) (b i), w i) ≤
      (∑ i ∈ s with |a i - t| < δ, w i) +
        (∑ i ∈ s, w i * (a i - b i) ^ 2) / δ ^ 2 := by
  rw [sum_filter, sum_filter, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← div_eq_mul_inv]
  have hp : 0 ≤ w i * (a i - b i) ^ 2 / δ ^ 2 :=
    div_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (sq_nonneg _)
  split_ifs with h hn hn
  · exact le_add_of_nonneg_right hp
  · rw [zero_add, le_div_iff₀ (pow_pos hδ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le
      (gap_le_error h.1 h.2 (le_of_not_gt hn)) 2
  · exact add_nonneg (hw i hi) hp
  · exact add_nonneg le_rfl hp

/-- For seminorms the squared perturbation of the vectors suffices. -/
theorem norm_crossing_mass {E : Type*} [SeminormedAddCommGroup E]
    (a b : I → E) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s with min ‖a i‖ ‖b i‖ ≤ t ∧ t ≤ max ‖a i‖ ‖b i‖, w i) ≤
      (∑ i ∈ s with |‖a i‖ - t| < δ, w i) +
        (∑ i ∈ s, w i * ‖a i - b i‖ ^ 2) / δ ^ 2 := by
  refine (crossing_mass s w (fun i => ‖a i‖) (fun i => ‖b i‖) t hδ hw).trans ?_
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (sum_le_sum ?_) (sq_nonneg _))
  intro i hi
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_norm_sub_norm_le (a i) (b i)) 2

end Crossing

open Finset
open scoped ComplexConjugate

/-- The real part of a Hermitian product. -/
noncomputable def pair (g h : ℂ) : ℝ := (g * conj h).re

private theorem complex_error (g g₀ h h₀ : ℂ) :
    ‖g * conj h - g₀ * conj h₀‖ ≤ ‖g - g₀‖ * ‖h₀‖ + ‖g‖ * ‖h - h₀‖ := by
  have he : g * conj h - g₀ * conj h₀ = (g - g₀) * conj h₀ + g * conj (h - h₀) := by
    rw [map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

private theorem pair_error (g g₀ h h₀ : ℂ) :
    |pair g h - pair g₀ h₀| ≤ ‖g - g₀‖ * ‖h₀‖ + ‖g‖ * ‖h - h₀‖ :=
  (Complex.abs_re_le_norm (g * conj h - g₀ * conj h₀)).trans (complex_error g g₀ h h₀)

private theorem pair_sq (g g₀ h h₀ : ℂ) {R : ℝ} (hg : ‖g‖ ≤ R) (hh : ‖h₀‖ ≤ R) :
    (pair g h - pair g₀ h₀) ^ 2 ≤ 2 * R ^ 2 * (‖g - g₀‖ ^ 2 + ‖h - h₀‖ ^ 2) := by
  have he := (pair_error g g₀ h h₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  have hs := (pow_le_pow_left₀ (abs_nonneg _) he 2).trans add_sq_le
  rw [sq_abs] at hs
  exact hs.trans_eq (by ring)

/-- Bound the mean square change of real pairings using radii on opposite endpoints only. -/
theorem pair_perturbation {ι : Type*} (s : Finset ι) (w : ι → ℝ) (g g₀ h h₀ : ι → ℂ)
    {R : ℝ} (hw : ∀ j ∈ s, 0 ≤ w j)
    (hg : ∀ j ∈ s, ‖g j‖ ≤ R) (hh : ∀ j ∈ s, ‖h₀ j‖ ≤ R) :
    (∑ j ∈ s, w j * (pair (g j) (h j) - pair (g₀ j) (h₀ j)) ^ 2) ≤
      2 * R ^ 2 * ∑ j ∈ s, w j * (‖g j - g₀ j‖ ^ 2 + ‖h j - h₀ j‖ ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm (2 * R ^ 2)]
  exact mul_le_mul_of_nonneg_left (pair_sq _ _ _ _ (hg j hj) (hh j hj)) (hw j hj)

/-- Select a single threshold from the reference norms before the comparison vectors are given. -/
theorem simultaneous_norm {I E : Type*} [SeminormedAddCommGroup E] (s : Finset I) (T : Finset ℝ) (a : I → E)
    (w : I → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2 * δ ≤ |t - u|) (hne : T.Nonempty) :
    ∃ t ∈ T, ∀ b : I → E,
    (∑ i ∈ s with min ‖a i‖ ‖b i‖ ≤ t ∧ t ≤ max ‖a i‖ ‖b i‖, w i) ≤
    (∑ i ∈ s, w i) / (T.card : ℝ) +
         (∑ i ∈ s, w i * ‖a i - b i‖ ^ 2) / δ ^ 2 := by
  obtain ⟨t, ht, ht'⟩ := exists_slice s T (fun i => ‖a i‖) w hw hsep hne
  refine ⟨t, ht, fun b => (norm_crossing_mass s w a b t hδ hw).trans ?_⟩
  have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
  exact add_le_add ((le_div_iff₀ hc).mpr ht') le_rfl

/-- A separated nonempty menu gives one threshold valid for every signed comparison. -/
theorem simultaneous_real {I : Type*} (s : Finset I) (T : Finset ℝ) (a : I → ℝ)
    (w : I → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 2 * δ ≤ |t - u|) (hne : T.Nonempty) :
    ∃ t ∈ T, ∀ b : I → ℝ,
    (∑ i ∈ s with min (a i) (b i) ≤ t ∧ t ≤ max (a i) (b i), w i) ≤
    (∑ i ∈ s, w i) / (T.card : ℝ) +
         (∑ i ∈ s, w i * (a i - b i) ^ 2) / δ ^ 2 := by
  obtain ⟨t, ht, ht'⟩ := exists_slice s T a w hw hsep hne
  refine ⟨t, ht, fun b => (crossing_mass s w a b t hδ hw).trans ?_⟩
  have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
  exact add_le_add ((le_div_iff₀ hc).mpr ht') le_rfl

end GoldbachCircleToolkit.ThresholdStability
