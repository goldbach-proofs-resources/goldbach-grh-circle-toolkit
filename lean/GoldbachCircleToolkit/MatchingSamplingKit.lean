/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Second moments for sampling cells by a random matching.
The affine permutations of a finite field realize the required two-point law.
All expectations are finite sums with explicit normalization. -/

namespace GoldbachCircleToolkit.MatchingSampling

open Finset

section Moments

variable {ι τ ρ σ : Type*} (I : Finset ι) (T : Finset τ) (A : ι → ℝ)
    (w : τ → ℝ) (X : ι → τ → ℝ)

private theorem expand :
    ∑ t ∈ T, w t * (∑ i ∈ I, A i * X i t) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, A i * A j * ∑ t ∈ T, w t * (X i t * X j t) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun j _ => ?_
  exact sum_congr rfl fun t _ => by ring

/-- The ordered pairs include the diagonal. -/
noncomputable def collision [DecidableEq ρ] (p : ι → ρ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, A i * A j * (if p i = p j then 1 else 0)

/-- Empty rows may be included in the set of row labels. -/
theorem collision_eq [DecidableEq ρ] (p : ι → ρ) (U : Finset ρ)
    (hp : ∀ i ∈ I, p i ∈ U) :
    collision I A p = ∑ u ∈ U, (∑ i ∈ I, if p i = u then A i else 0) ^ 2 := by
  unfold collision
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (p i) (hp i hi)]
  · by_cases he : p i = p j
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]
  · intro u _ hu
    simp [Ne.symm hu]

variable [DecidableEq ι] [DecidableEq ρ] [DecidableEq σ]
    (r : ι → ρ) (c : ι → σ) {N L : ℝ}

/-- A prescribed pair matrix determines the second moment for arbitrary signed
coefficients. For a uniform matching on an N by N array, take X to be N times
the hit indicator and L = N / (N - 1). The algebra also allows signed weights. -/
theorem matching_second
    (h : ∀ i ∈ I, ∀ j ∈ I, ∑ t ∈ T, w t * (X i t * X j t) =
      (N + L) * (if i = j then 1 else 0) +
      L * (1 - (if r i = r j then 1 else 0) - (if c i = c j then 1 else 0))) :
    ∑ t ∈ T, w t * (∑ i ∈ I, A i * X i t) ^ 2 =
      (N + L) * (∑ i ∈ I, A i ^ 2) +
      L * ((∑ i ∈ I, A i) ^ 2 - collision I A r - collision I A c) := by
  have diag : (∑ i ∈ I, A i ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, A i * A j * (if i = j then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    simp [mul_ite, hi, sq]
  rw [expand, diag, sq]
  unfold collision
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← mul_sum, h i hi j hj]
  ring

end Moments

/-- Apply to the row totals of the array. -/
private theorem row_energy {α : Type*} (T : Finset α) (r : α → ℝ) :
    (∑ i ∈ T, r i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, (r i) ^ 2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) r

/-- The supplied second moment retains both row and column exclusions. -/
private theorem variance_le {N S E R C B : ℝ} (hN : 1 < N)
    (hB : B = N * E + N / (N - 1) * (S ^ 2 - R - C + E))
    (hR : S ^ 2 ≤ N * R) (hC : 0 ≤ C) :
    B - S ^ 2 ≤ N ^ 2 / (N - 1) * E := by
  have hd := sub_pos.mpr hN
  rw [hB, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd,
    sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith only [hR, mul_nonneg (zero_lt_one.trans hN).le hC]

/-- The probability law of every pair is enough. No independence of disjoint
edges, sign condition on the coefficients, or control of the mean is assumed. -/
theorem matching_variance_le {ι τ ρ σ : Type*}
    [DecidableEq ι] [DecidableEq ρ] [DecidableEq σ]
    (I : Finset ι) (T : Finset τ) (A : ι → ℝ) (w : τ → ℝ) (X : ι → τ → ℝ)
    (r : ι → ρ) (c : ι → σ) (U : Finset ρ) (V : Finset σ)
    (hr : ∀ i ∈ I, r i ∈ U) (hc : ∀ i ∈ I, c i ∈ V)
    {N : ℝ} (hcard : (U.card : ℝ) = N) (hN : 1 < N)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∑ t ∈ T, w t * (X i t * X j t) =
      (N + N / (N - 1)) * (if i = j then 1 else 0) +
      N / (N - 1) * (1 - (if r i = r j then 1 else 0) - (if c i = c j then 1 else 0))) :
    (∑ t ∈ T, w t * (∑ i ∈ I, A i * X i t) ^ 2) - (∑ i ∈ I, A i) ^ 2 ≤
       N ^ 2 / (N - 1) * ∑ i ∈ I, A i ^ 2 := by
  refine variance_le (R := collision I A r)
    (C := collision I A c) hN ?_ ?_ ?_
  · rw [matching_second I T A w X r c (N := N) (L := N / (N-1)) h]
    ring
  · have he := row_energy U (fun u => ∑ i ∈ I, if r i = u then A i else 0)
    have ht : (∑ u ∈ U, ∑ i ∈ I, if r i = u then A i else 0) = ∑ i ∈ I, A i := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => by simp [hr i hi]
    rw [ht, hcard] at he
    rw [collision_eq I A r U hr]
    exact he
  · rw [collision_eq I A c V hc]
    exact sum_nonneg fun i _ => sq_nonneg _

section Affine

variable {K : Type*} [Field K] {x x' y y' : K}

/-- Distinct inputs and distinct outputs determine one affine permutation
over any field. The parameters are the slope and the intercept. -/
theorem two_hits (hx : x ≠ x') (hy : y ≠ y') :
    ∃! p : K × K, p.1 ≠ 0 ∧ p.1 * x + p.2 = y ∧ p.1 * x' + p.2 = y' := by
  let u := (y - y') / (x - x')
  have hd := sub_ne_zero.mpr hx
  have hdiff : u * x - u * x' = y - y' := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ hd
  refine ⟨(u, y - u * x), ⟨div_ne_zero (sub_ne_zero.mpr hy) hd, ?_, ?_⟩, ?_⟩
  · exact add_sub_cancel _ _
  · change u * x' + (y - u * x) = y'
    apply add_left_cancel (a := u * x - u * x')
    rw [← add_assoc, sub_add_cancel, add_sub_cancel, hdiff, sub_add_cancel]
  · rintro ⟨v, w⟩ ⟨_, h, h'⟩
    change v * x + w = y at h
    change v * x' + w = y' at h'
    have hv : v = u := by
      apply (eq_div_iff hd).mpr
      rw [mul_sub, ← h, ← h', add_sub_add_right_eq_sub]
    exact Prod.ext hv (by change w = y - u * x; rw [← hv, ← h, add_sub_cancel_left])

variable [Fintype K] [DecidableEq K]

/-- Field cardinality as a real number for the sampling formulas. -/
noncomputable def fieldSize (F : Type*) [Fintype F] : ℝ := Fintype.card F

/-- All nonconstant affine maps, represented by slope and intercept. -/
def parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  (univ.erase 0) ×ˢ univ

/-- Probability assigned to each affine permutation. -/
noncomputable def mass (F : Type*) [Fintype F] : ℝ :=
  (fieldSize F * (fieldSize F - 1))⁻¹

/-- An inverse-probability weighted observation of a cell on an affine graph. -/
noncomputable def hit (i p : K × K) : ℝ :=
  if p.1 * i.1 + p.2 = i.2 then fieldSize K else 0

private theorem size_gt_one (F : Type*) [Field F] [Fintype F] : 1 < fieldSize F := by
  unfold fieldSize
  exact_mod_cast Fintype.one_lt_card (α := F)

private theorem slopes (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ((univ.erase (0 : F)).card : ℝ) = fieldSize F - 1 := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_one, ← Nat.cast_add,
    card_erase_add_one (mem_univ _), card_univ]
  rfl

/-- Uniform weights on all nonzero slopes and all intercepts have total mass one. -/
theorem mass_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∑ _p ∈ parameters F, mass F = 1 := by
  have h := size_gt_one F
  have h₀ := (zero_lt_one.trans h).ne'
  have h₁ := (sub_pos.mpr h).ne'
  rw [sum_const, nsmul_eq_mul, parameters, card_product, Nat.cast_mul, slopes, card_univ,
    mul_comm (fieldSize F - 1), mass]
  exact mul_inv_cancel₀ (mul_ne_zero h₀ h₁)

/-- Every cell lies on exactly one graph for each nonzero slope. -/
theorem hit_mean (i : K × K) :
    ∑ p ∈ parameters K, mass K * hit i p = 1 := by
  have h := size_gt_one K
  have h₀ := (zero_lt_one.trans h).ne'
  have h₁ := (sub_pos.mpr h).ne'
  have hi (a : K) : ∑ b : K, hit i (a, b) = fieldSize K := by
    rw [sum_eq_single_of_mem (i.2 - a * i.1) (mem_univ _)]
    · simp [hit]
    · intro b _ hb
      exact ite_eq_right (fun he => hb (by rw [← he, add_sub_cancel_left]))
  rw [← mul_sum, parameters, sum_product]
  simp only [hi, sum_const, nsmul_eq_mul, slopes, mass]
  rw [mul_comm (fieldSize K - 1), inv_mul_cancel₀ (mul_ne_zero h₀ h₁)]

/-- The pair law of scaled cell observations includes the diagonal and
the two exclusion cases. No independence assumption is needed. -/
theorem hit_pair (i j : K × K) :
    ∑ p ∈ parameters K, mass K * (hit i p * hit j p) =
      (fieldSize K + fieldSize K / (fieldSize K - 1)) * (if i = j then 1 else 0) +
      fieldSize K / (fieldSize K - 1) *
        (1 - (if i.1 = j.1 then 1 else 0) - (if i.2 = j.2 then 1 else 0)) := by
  by_cases he : i = j
  · subst j
    have hs (p : K × K) : hit i p * hit i p = hit i p * fieldSize K := by
      unfold hit
      split <;> simp
    simp only [hs, ← mul_assoc, ← sum_mul, hit_mean, ite_true]
    ring
  have hz (h : i.1 = j.1 ∨ i.2 = j.2) :
      ∑ p ∈ parameters K, mass K * (hit i p * hit j p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hp₀ := (mem_erase.mp (mem_product.mp hp).1).1
    unfold hit
    split <;> split <;> simp
    next h₁ h₂ =>
      exfalso
      rcases h with hr | hc
      · exact he (Prod.ext hr (by rw [← h₁, ← h₂, hr]))
      · exact he (Prod.ext (mul_left_cancel₀ hp₀ (add_right_cancel
          (h₁.trans (hc.trans h₂.symm)))) hc)
  by_cases hr : i.1 = j.1
  · have hc : i.2 ≠ j.2 := fun hc => he (Prod.ext hr hc)
    rw [hz (.inl hr)]
    simp [hr, hc, he]
  by_cases hc : i.2 = j.2
  · rw [hz (.inr hc)]
    simp [hr, hc, he]
  obtain ⟨p, ⟨hp, hi, hj⟩, hu⟩ := two_hits hr hc
  have hp' : p ∈ parameters K := by simp [parameters, hp]
  rw [sum_eq_single_of_mem p hp']
  · have h := size_gt_one K
    have h₀ := (zero_lt_one.trans h).ne'
    have h₁ := (sub_pos.mpr h).ne'
    simp only [hit, hi, hj, ite_true, ite_eq_right he, ite_eq_right hr, ite_eq_right hc, mass,
      mul_zero, sub_zero, mul_one, zero_add]
    field_simp
  · intro t ht ht'
    have ht₀ := (mem_erase.mp (mem_product.mp ht).1).1
    unfold hit
    split <;> split <;> simp
    next hi' hj' => exact (ht' (hu t ⟨ht₀, hi', hj'⟩)).elim

variable (I : Finset (K × K)) (A : K × K → ℝ)

/-- Estimate the total of a sparse real array from its intersection with
one graph, multiplying the observed entries by the field size. -/
noncomputable def estimate (p : K × K) : ℝ :=
  ∑ i ∈ I, A i * hit i p

/-- The uniform affine sample estimates the total without bias. -/
theorem estimate_mean :
    ∑ p ∈ parameters K, mass K * estimate I A p = ∑ i ∈ I, A i := by
  simp only [estimate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm (mass K) (A i)]
  rw [← mul_sum, hit_mean, mul_one]

/-- Centering the affine sample subtracts the squared total. Combine with
`matching_second` and `hit_pair` to retain the exact row and column corrections. -/
theorem estimate_variance_eq :
    ∑ p ∈ parameters K, mass K * (estimate I A p - ∑ i ∈ I, A i) ^ 2 =
      (∑ p ∈ parameters K, mass K * (estimate I A p) ^ 2) - (∑ i ∈ I, A i) ^ 2 := by
  let s := ∑ i ∈ I, A i
  have he (p : K × K) :
      mass K * (estimate I A p - s) ^ 2 =
        mass K * (estimate I A p) ^ 2 - (mass K * estimate I A p) * (2 * s) +
          mass K * s ^ 2 := by ring
  change ∑ p ∈ parameters K, mass K * (estimate I A p - s) ^ 2 = _
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, estimate_mean, mass_sum]
  unfold s
  ring

/-- For any set of distinct cells and any real weights, the uniform affine
sampler has mean squared error at most q²/(q-1) times the array energy. -/
theorem estimate_variance_le :
    ∑ p ∈ parameters K, mass K * (estimate I A p - ∑ i ∈ I, A i) ^ 2 ≤
      fieldSize K ^ 2 / (fieldSize K - 1) * ∑ i ∈ I, A i ^ 2 := by
  rw [estimate_variance_eq]
  exact matching_variance_le I (parameters K) A (fun _ => mass K) hit Prod.fst Prod.snd
    univ univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (by rw [card_univ]; rfl) (size_gt_one K) (fun i _ j _ => hit_pair i j)

end Affine

end GoldbachCircleToolkit.MatchingSampling
