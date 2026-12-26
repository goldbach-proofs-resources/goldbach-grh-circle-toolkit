/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Convert pairwise overlap and class estimates into half-coverage bounds for soft masks. Includes noisy active-count bounds, collision estimates and recovery from truncated moments.
-/
namespace GoldbachCircleToolkit.SoftMaskOverlap

/-! Two weighted Cauchy bounds for a mask, noise and test on a finite sample.
The noise and test may be signed. No normalization of the weights is needed. -/
namespace MaskNoise
open Finset

variable {I : Type*}

theorem weighted_cs (s : Finset I) (w a b : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤
      (∑ i ∈ s, w i * a i ^ 2) * ∑ i ∈ s, w i * b i ^ 2 := by
  have prod_eq (i : I) (hi : i ∈ s) :
      √(w i) * a i * (√(w i) * b i) = w i * a i * b i := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi), mul_assoc]
  have sq_eq (v : I → ℝ) : (∑ i ∈ s, (√(w i) * v i) ^ 2) = ∑ i ∈ s, w i * v i ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * a i) (fun i => √(w i) * b i)
  rwa [sum_congr rfl prod_eq, sq_eq a, sq_eq b] at h

variable (s : Finset I) (t u e g : I → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (hu : ∀ i ∈ s, 0 ≤ u i)
include ht hu

theorem masked_sq :
    (∑ i ∈ s, t i * u i * e i * g i) ^ 2 ≤
      (∑ i ∈ s, t i * u i * g i ^ 2) * ∑ i ∈ s, t i * u i * e i ^ 2 := by
  rw [mul_comm (∑ i ∈ s, t i * u i * g i ^ 2)]
  exact weighted_cs s (fun i => t i * u i) e g (fun i hi => mul_nonneg (ht i hi) (hu i hi))

/-- Use the second moment of a mask and the fourth moment of the noise separately. -/
theorem masked_fourth :
    (∑ i ∈ s, t i * u i * e i * g i) ^ 4 ≤
      (∑ i ∈ s, t i * u i * g i ^ 2) ^ 2 * (∑ i ∈ s, t i * u i ^ 2) *
        ∑ i ∈ s, t i * e i ^ 4 := by
  have h := pow_four_le_pow_two_of_pow_two_le (masked_sq s t u e g ht hu)
  rw [mul_pow] at h
  have he := weighted_cs s t u (fun i => e i ^ 2) ht
  have h4 (a : ℝ) : (a ^ 2) ^ 2 = a ^ 4 := (pow_mul a 2 2).symm
  simp only [h4] at he
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

end MaskNoise

/-! Select the positive excess classes once, so the additive remainder in the
subset estimate is paid only once. -/
namespace PositiveClasses
open Finset

/-- A positive class must have enough local mass to control its squared radius. -/
theorem radius_sq {A u r q : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hsmall : u ≤ A / 3200)
    (h : A * r / 40 ≤ √(A * (q + u * r ^ 2))) :
    A * r ^ 2 ≤ 3200 * q := by
  rcases hA.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg (by norm_num) hq
  have hs := pow_le_pow_left₀ (div_nonneg (mul_nonneg hA hr) (by norm_num)) h 2
  rw [Real.sq_sqrt (mul_nonneg hA (add_nonneg hq (mul_nonneg hu (sq_nonneg r))))] at hs
  have ht := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hA (sq_nonneg r))
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hs, ht]

variable {I : Type*} [Fintype I] (r q x : I → ℝ) {A u : ℝ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hr : ∀ c, 0 ≤ r c) (hq : ∀ c, 0 ≤ q c)
    (hsmall : u ≤ A / 3200)
    (hsub : ∀ S : Finset I, ∑ c ∈ S, x c ≤ √(A * ((∑ c ∈ S, r c ^ 2) + u)))
include hA hu hr hq hsmall hsub

theorem adaptive
    (hlocal : ∀ c, 0 < x c → A * r c / 40 ≤ √(A * (q c + u * r c ^ 2))) :
    ∑ c, x c ≤ √(3200 * (∑ c, q c) + A * u) := by
  let S := univ.filter fun c => 0 < x c
  have hpos : ∑ c, x c ≤ ∑ c ∈ S, x c := by
    refine sum_le_sum_of_subset_of_nonpos (subset_univ S) fun c hc hn => ?_
    exact le_of_not_gt fun hx => hn (mem_filter.mpr ⟨hc, hx⟩)
  have hs : (∑ c ∈ S, A * r c ^ 2) ≤ ∑ c ∈ S, 3200 * q c :=
    sum_le_sum fun c hc => radius_sq hA hu (hr c) (hq c) hsmall
      (hlocal c (mem_filter.mp hc).2)
  rw [← mul_sum, ← mul_sum] at hs
  refine hpos.trans ((hsub S).trans (Real.sqrt_le_sqrt ?_))
  rw [mul_add]
  exact add_le_add (hs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun c _ _ => hq c)) (by norm_num))) le_rfl

/-- Select only classes with positive excess and pay the additive subset error once. -/
theorem adaptive_of_excess
    (hl : ∀ c, x c ≤ -(A * r c / 40) + √(A * (q c + u * r c ^ 2))) :
    ∑ c, x c ≤ √(3200 * (∑ c, q c) + A * u) := by
  refine adaptive r q x hA hu hr hq hsmall hsub fun c hx => ?_
  exact sub_nonneg.mp (by rw [sub_eq_neg_add]; exact hx.le.trans (hl c))

end PositiveClasses

/-! Pairwise local overlaps and excess above half coverage for soft masks. -/
namespace LocalOverlap
open Finset
variable {I X : Type*} [Fintype I] [Fintype X]
    (w : I → ℝ) (μ : X → ℝ) (a : I → X → ℝ) (h : X → ℝ)
    (hh : ∀ x, h x = ∑ i, w i * a i x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (ha : ∀ i x, 0 ≤ a i x) (ha1 : ∀ i x, a i x ≤ 1)

include hh in
/-- Expand weighted coverage squared into an ordered sum of pairwise overlaps. -/
theorem moment_eq :
    (∑ x, μ x * h x ^ 2) =
      ∑ i, ∑ j, w i * w j * ∑ x, μ x * a i x * a j x := by
  simp only [hh, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ac_rfl

include hh hw hw1 hμ in
/-- Diagonal overlap is nonnegative even for signed masks. -/
theorem off_diagonal {θ : ℝ}
    (hp : ∀ i j, i ≠ j → θ ≤ ∑ x, μ x * a i x * a j x) :
    θ * (1 - ∑ i, w i ^ 2) ≤ ∑ x, μ x * h x ^ 2 := by
  classical
  rw [moment_eq w μ a h hh]
  have row (i : I) : θ * (w i - w i ^ 2) ≤
      ∑ j, w i * w j * ∑ x, μ x * a i x * a j x := by
    have he : ∑ j ∈ univ.erase i, w j = 1 - w i :=
      eq_sub_of_add_eq ((sum_erase_add univ w (mem_univ i)).trans hw1)
    calc
      _ = ∑ j ∈ univ.erase i, w i * w j * θ := by
        rw [← sum_mul, ← mul_sum, he]
        ring
      _ ≤ ∑ j ∈ univ.erase i, w i * w j * ∑ x, μ x * a i x * a j x :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (hp i j (mem_erase.mp hj).1.symm) (mul_nonneg (hw i) (hw j))
      _ ≤ _ := by
        conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
        refine le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) (sum_nonneg fun x _ => ?_))
        rw [mul_assoc]
        exact mul_nonneg (hμ x) (mul_self_nonneg _)
  have hs := sum_le_sum (s := univ) fun i _ => row i
  rwa [← mul_sum, sum_sub_distrib, hw1] at hs

include hh hw hw1 ha ha1 in
omit [Fintype X] in
theorem unit_bounds (x : X) : 0 ≤ h x ∧ h x ≤ 1 := by
  rw [hh]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (ha i x),
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (ha1 i x)).trans_eq hw1⟩

include hμ hμ1 in
/-- The excess above half coverage controls the second moment relative to one quarter. -/
theorem half_absolute (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (∑ x, μ x * h x ^ 2) ≤ 1 / 4 + (3 / 2) * ∑ x, μ x * max 0 (h x - 1 / 2) := by
  have step (x : X) : h x ^ 2 ≤ 1 / 4 + (3 / 2) * max 0 (h x - 1 / 2) := by
    obtain ⟨hl, hu⟩ := hb x
    rcases le_total (h x - 1 / 2) 0 with he | he
    · rw [max_eq_left he]
      nlinarith
    · rw [max_eq_right he]
      nlinarith
  have hs := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (step x) (hμ x)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hμ1, one_mul, mul_left_comm (μ _) (3 / 2),
    ← mul_sum] at hs
  exact hs

include hμ in
/-- Compare the second moment to half the first moment plus the same excess. -/
theorem half_relative (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (∑ x, μ x * h x ^ 2) ≤ (∑ x, μ x * h x) / 2 + ∑ x, μ x * max 0 (h x - 1 / 2) := by
  have step (x : X) : h x ^ 2 ≤ h x / 2 + max 0 (h x - 1 / 2) := by
    obtain ⟨hl, hu⟩ := hb x
    rcases le_total (h x - 1 / 2) 0 with he | he
    · rw [max_eq_left he]
      nlinarith
    · rw [max_eq_right he]
      nlinarith
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (step x) (hμ x)

end LocalOverlap

/-! Convert conditional estimates on classes of positive excess into local
overlap bounds, without assuming that the active mass dominates the noise. -/
namespace LocalThreshold
open Finset LocalOverlap

variable {X C : Type*} [Fintype X] [Fintype C]
    (μ h : X → ℝ) (r q x : C → ℝ) {A u E : ℝ}
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1)
    (hA : A = ∑ y with 1 / 2 < h y, μ y)
    (hu : 0 ≤ u) (hE : 0 ≤ E) (hr : ∀ c, 0 ≤ r c) (hq : ∀ c, 0 ≤ q c)
    (hsplit : ∑ c, x c = (∑ y, μ y * max 0 (h y - 1 / 2)) - E)
    (hsub : ∀ S : Finset C, ∑ c ∈ S, x c ≤ √(A * ((∑ c ∈ S, r c ^ 2) + u)))
    (hl : ∀ c, x c ≤ -(A * r c / 40) + √(A * (q c + u * r c ^ 2)))

include hμ hA in
theorem excess_cap (hb : ∀ y, h y ≤ 1) :
    ∑ y, μ y * max 0 (h y - 1 / 2) ≤ A / 2 := by
  rw [div_eq_mul_one_div A, hA, sum_filter, sum_mul]
  refine sum_le_sum fun y _ => ?_
  split_ifs with hy
  · exact mul_le_mul_of_nonneg_left (max_le (by norm_num) (by linarith [hb y])) (hμ y)
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hy)), mul_zero, zero_mul]

include hμ hμ1 hA hu hE hr hq hsplit hsub hl

/-- Combine the positive-class estimate with the trivial bound when the active mass is small. -/
theorem excess (hb : ∀ y, h y ≤ 1) :
    ∑ y, μ y * max 0 (h y - 1 / 2) ≤ E + √(3200 * ((∑ c, q c) + u)) := by
  have ha : 0 ≤ A := hA.symm ▸ sum_nonneg fun y _ => hμ y
  have ha1 : A ≤ 1 := by
    rw [hA]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hμ y)).trans_eq hμ1
  by_cases hs : u ≤ A / 3200
  · have hpos := PositiveClasses.adaptive_of_excess r q x ha hu hr hq hs hsub hl
    rw [hsplit] at hpos
    refine sub_le_iff_le_add'.mp (hpos.trans (Real.sqrt_le_sqrt ?_))
    nlinarith only [mul_le_of_le_one_left hu ha1, hu]
  · have hroot : A / 2 ≤ √(800 * u) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [lt_of_not_ge hs, mul_le_of_le_one_right ha ha1]
    refine (excess_cap μ h hμ hA hb).trans
      (hroot.trans (le_add_of_nonneg_of_le hE (Real.sqrt_le_sqrt ?_)))
    have hq0 : 0 ≤ ∑ c, q c := sum_nonneg fun c _ => hq c
    linarith

variable {I : Type*} [Fintype I] (w : I → ℝ) (M : I → X → ℝ) {θ : ℝ}
    (hh : ∀ y, h y = ∑ i, w i * M i y)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : ∀ i y, 0 ≤ M i y) (hm1 : ∀ i y, M i y ≤ 1)
    (hp : ∀ i j, i ≠ j → θ ≤ ∑ y, μ y * M i y * M j y)
include hh hw hw1 hm hm1 hp

/-- Bound a common off-diagonal overlap floor, keeping the actual diagonal weight. -/
theorem absolute :
    θ * (1 - ∑ i, w i ^ 2) ≤ 1 / 4 + (3 / 2) * (E + √(3200 * ((∑ c, q c) + u))) := by
  have hb := unit_bounds w M h hh hw hw1 hm hm1
  have he := excess μ h r q x hμ hμ1 hA hu hE hr hq hsplit hsub hl (fun y => (hb y).2)
  exact (off_diagonal w μ M h hh hw hw1 hμ hp).trans
    ((half_absolute μ h hμ hμ1 hb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))))

/-- Replace the quarter baseline with half the observed mean coverage. -/
theorem relative :
    θ * (1 - ∑ i, w i ^ 2) ≤
      (∑ y, μ y * h y) / 2 + (E + √(3200 * ((∑ c, q c) + u))) := by
  have hb := unit_bounds w M h hh hw hw1 hm hm1
  have he := excess μ h r q x hμ hμ1 hA hu hE hr hq hsplit hsub hl (fun y => (hb y).2)
  exact (off_diagonal w μ M h hh hw hw1 hμ hp).trans
    ((half_relative μ h hμ hb).trans (add_le_add le_rfl he))

end LocalThreshold

/-! Moment estimates for a nonnegative active count on a finite weighted space. -/
namespace MaskedGram
open Finset

variable {Ω : Type*} [Fintype Ω] (μ L R : Ω → ℝ) {m u U : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hL : ∀ x, 0 ≤ L x)

noncomputable def avg : ℝ := ∑ x, μ x * L x
noncomputable def energy : ℝ := ∑ x, μ x * L x ^ 2

include hμ in
theorem energy_nonneg : 0 ≤ energy μ L :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)

include hμ in
theorem weighted_cs :
    ∑ x, μ x * L x * R x ≤ Real.sqrt (energy μ L) * Real.sqrt (energy μ R) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun x => Real.sqrt (μ x) * L x) (fun x => Real.sqrt (μ x) * R x)
  simp only [mul_pow, Real.sq_sqrt (hμ _)] at h
  refine le_trans (sum_le_sum fun x _ => le_of_eq ?_) h
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), Real.mul_self_sqrt (hμ x), mul_assoc]

include hμ hL in
/-- Deduce a necessary second-moment bound with an additive error in the weighted norm. -/
theorem noisy (e : Ω → ℝ) (hp : ∀ x, m * L x ≤ R x + e x)
    (hr : energy μ R ≤ avg μ L + U) :
    m * Real.sqrt (energy μ L) ≤ Real.sqrt (avg μ L + U) + Real.sqrt (energy μ e) := by
  by_cases hb : 0 < energy μ L
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hb)
    rw [← mul_assoc, mul_comm (Real.sqrt _) m, mul_assoc, Real.mul_self_sqrt hb.le, mul_add]
    refine le_trans ?_ (add_le_add ((weighted_cs μ L R hμ).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)))
        (weighted_cs μ L e hμ))
    unfold energy
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact le_trans (le_of_eq (show m * (μ x * L x ^ 2) = μ x * L x * (m * L x) by ring))
      (mul_le_mul_of_nonneg_left (hp x) (mul_nonneg (hμ x) (hL x)))
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hb), mul_zero]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

include hμ hL in
theorem avg_sq (hn : ∑ x, μ x = 1) : avg μ L ^ 2 ≤ energy μ L := by
  have h := weighted_cs μ L (fun _ => 1) hμ
  simp only [energy, one_pow, mul_one, hn, Real.sqrt_one] at h
  have hc := pow_le_pow_left₀ (sum_nonneg (s := univ)
    (f := fun x => μ x * L x) (fun x _ => mul_nonneg (hμ x) (hL x))) h 2
  exact hc.trans_eq (Real.sq_sqrt (energy_nonneg μ L hμ))

variable (hm : 0 < m) (hgap : u < m ^ 2) (hp : ∀ x, m * L x ≤ R x)
    (hr : energy μ R ≤ avg μ L + u * (energy μ L - avg μ L))

include hμ hL hm hgap hp hr in
theorem clean_energy :
    energy μ L ≤ (1 - u) / (m ^ 2 - u) * avg μ L := by
  have he : m ^ 2 * energy μ L ≤ energy μ R := by
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hm.le (hL x)) (hp x) 2) (hμ x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hgap)]
  linarith only [he, hr]

variable (hn : ∑ x, μ x = 1)

include hμ hL hm hgap hp hr hn in
theorem clean_avg_or_zero :
    avg μ L = 0 ∨ avg μ L ≤ (1 - u) / (m ^ 2 - u) := by
  have ha : 0 ≤ avg μ L := sum_nonneg fun x _ => mul_nonneg (hμ x) (hL x)
  rcases ha.eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  apply le_of_mul_le_mul_right _ h
  rw [← pow_two]
  exact (avg_sq μ L hμ hL hn).trans (clean_energy μ L R hμ hL hm hgap hp hr)

include hμ hL hm hgap hp hr hn in
/-- Cap the mean active count, including the zero-count branch. -/
theorem clean_avg_max : avg μ L ≤ max ((1 - u) / (m ^ 2 - u)) 0 := by
  rcases clean_avg_or_zero μ L R hμ hL hm hgap hp hr hn with h | h
  · exact h.le.trans (le_max_right _ _)
  · exact h.trans (le_max_left _ _)

include hμ hL hm hgap hp hr hn in
theorem clean_avg (hu : u ≤ 1) : avg μ L ≤ (1 - u) / (m ^ 2 - u) := by
  rcases clean_avg_or_zero μ L R hμ hL hm hgap hp hr hn with h | h
  · rw [h]
    exact div_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr hgap).le
  · exact h

include hμ hL hm hgap hp hr hn in
/-- Bound the factorial second moment of an active count under the clean energy hypotheses. -/
theorem pair_bound (hm1 : m ≤ 1) :
    energy μ L - avg μ L ≤
      (1 - u) / (m ^ 2 - u) * ((1 - u) / (m ^ 2 - u) - 1) := by
  have hs : m ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hm.le hm1 2
  have hc : 1 ≤ (1 - u) / (m ^ 2 - u) := by
    rw [le_div_iff₀ (sub_pos.mpr hgap), one_mul]
    exact sub_le_sub hs le_rfl
  have ha := clean_avg μ L R hμ hL hm hgap hp hr hn (hgap.le.trans hs)
  refine le_trans (sub_le_sub (clean_energy μ L R hμ hL hm hgap hp hr) le_rfl) ?_
  rw [mul_comm _ (avg μ L), ← mul_sub_one]
  exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hc)

end MaskedGram

/-! Testing a weighted vector sum against one common input. -/
namespace TestGram
open Finset

variable {I C E : Type*} [Fintype I] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : I → ℝ) (c : I → C) (v : I → E) {u A : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, ‖v i‖ ^ 2 ≤ 1) (hu : 0 ≤ u)
    (hoff : ∀ i j, c i ≠ c j → (inner ℂ (v i) (v j)).re ≤ u)

include hw hv hu hoff in
/-- Separate same-class ordered pairs from the uniform off-class Gram bound. -/
theorem energy_le :
    ‖∑ i, (w i : ℂ) • v i‖ ^ 2 ≤
      (∑ i, ∑ j with c j = c i, w i * w j) + u * (∑ i, w i) ^ 2 := by
  have hnorm (i : I) : ‖v i‖ ≤ 1 :=
    le_of_sq_le_sq (by simpa using hv i) zero_le_one
  have he : ‖∑ i, (w i : ℂ) • v i‖ ^ 2 =
      (inner ℂ (∑ i, (w i : ℂ) • v i) (∑ i, (w i : ℂ) • v i)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [he, pow_two, sum_mul, mul_sum, ← sum_add_distrib]
  simp only [sum_inner, inner_sum, Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm (w j), mul_comm u]
  have hp := mul_nonneg (hw i) (hw j)
  by_cases h : c j = c i
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hp hu))
    apply mul_le_of_le_one_right hp
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hnorm i)).trans (hnorm j)))
  · rw [ite_eq_right h, zero_add]
    exact mul_le_mul_of_nonneg_left (hoff j i h) hp

include hw hv hu hoff in
/-- Control the real response to one common test using weighted class collisions. -/
theorem test_le (g : E) (hg : ‖g‖ ^ 2 ≤ A) :
    |(inner ℂ g (∑ i, (w i : ℂ) • v i)).re| ≤
      Real.sqrt (A * ((∑ i, ∑ j with c j = c i, w i * w j) + u * (∑ i, w i) ^ 2)) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact mul_le_mul hg (energy_le w c v hw hv hu hoff) (sq_nonneg _) ((sq_nonneg _).trans hg)

end TestGram

/-! Ordered collision mass from two labels whose joint map separates the indices. -/
namespace FiberSplit
open Finset

variable {I S C : Type*} [Fintype I] [DecidableEq S] [DecidableEq C]
    (w : I → ℝ) (s : I → S) (c : I → C) (t : ℝ)

noncomputable def mass (a : S) : ℝ := ∑ i with s i = a, w i

noncomputable def light : Finset I := univ.filter fun i => mass w s (s i) ≤ t
noncomputable def heavy : Finset I := univ.filter fun i => t < mass w s (s i)

omit [Fintype I] in
noncomputable def pairs (A : Finset I) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A with c j = c i, w i * w j

omit [Fintype I] in
/-- Regroup ordered collision mass into squares of fiber masses. -/
theorem pairs_eq (A : Finset I) :
    pairs w c A = ∑ b ∈ A.image c, (∑ i ∈ A with c i = b, w i) ^ 2 := by
  have hc : ∀ i ∈ A, c i ∈ A.image c := fun _ hi => mem_image_of_mem c hi
  unfold pairs
  rw [← sum_fiberwise_of_maps_to hc (fun i => ∑ j ∈ A with c j = c i, w i * w j)]
  refine sum_congr rfl fun b _ => ?_
  rw [pow_two, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2, mul_sum]

variable (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (ht : 0 < t)
    (hinj : Function.Injective (fun i => (s i, c i)))

include hw hn ht in
/-- Light first-label fibers contribute at most the threshold to same-label pairs. -/
theorem light_le : pairs w s (light w s t) ≤ t := by
  have hsum : ∑ i ∈ light w s t, w i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)).trans_eq hn
  refine le_trans ?_ (mul_le_of_le_one_left ht.le hsum)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  refine le_trans ?_ (show mass w s (s i) ≤ t from (mem_filter.mp hi).2)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun j _ _ => hw j)

include hw hn ht hinj in
theorem heavy_card (b : C) :
    (((heavy w s t).filter fun i => c i = b).card : ℝ) ≤ 1 / t := by
  let A := (heavy w s t).filter fun i => c i = b
  have hsi : Set.InjOn s (A : Set I) := by
    intro i hi j hj he
    exact hinj (Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  apply (le_div_iff₀ ht).mpr
  calc
    _ = ∑ _i ∈ A, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, mass w s (s i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ∈ heavy w s t := (mem_filter.mp hi).1
      exact (show t < mass w s (s i) from (mem_filter.mp h).2).le
    _ = ∑ a ∈ A.image s, mass w s a := (sum_image hsi).symm
    _ ≤ ∑ a ∈ univ.image s, mass w s a := by
      refine sum_le_sum_of_subset_of_nonneg (image_mono s (subset_univ A)) ?_
      exact fun a _ _ => sum_nonneg fun i _ => hw i
    _ = 1 := by
      have hc : ∀ i ∈ univ, s i ∈ univ.image s := fun _ hi => mem_image_of_mem s hi
      exact (sum_fiberwise_of_maps_to hc w).trans hn

include hw hn ht hinj in
/-- Joint separation limits second-label collisions among heavy first-label fibers. -/
theorem heavy_le :
    pairs w c (heavy w s t) ≤ (∑ i, w i ^ 2) / t := by
  let A := heavy w s t
  have hc : ∀ i ∈ A, c i ∈ A.image c := fun _ hi => mem_image_of_mem c hi
  rw [pairs_eq]
  calc
    _ ≤ ∑ b ∈ A.image c, (1 / t) * ∑ i ∈ A with c i = b, w i ^ 2 := by
      refine sum_le_sum fun b _ => ?_
      let F := A.filter fun i => c i = b
      have hs : (∑ i ∈ F, w i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, w i ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) w
      exact hs.trans (mul_le_mul_of_nonneg_right (heavy_card w s c t hw hn ht hinj b)
        (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hc (fun i => w i ^ 2), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)) ht.le

end FiberSplit

/-! Truncating the ordered pair count by one level. -/
namespace Truncation

/-- Truncation at one below the maximum changes the second factorial moment only at full coverage. -/
theorem truncate {M n : ℕ} (h : M ≤ n) :
    M * (M - 1) ≤ min M (n - 1) * (min M (n - 1) - 1) +
      (if M = n then 2 * (n - 1) else 0) := by
  by_cases he : M = n
  · subst M
    rw [ite_eq_left rfl, min_eq_right (Nat.sub_le n 1)]
    match n with
    | 0 | 1 => decide
    | k + 2 => change (k + 2) * (k + 1) ≤ (k + 1) * k + 2 * (k + 1); exact le_of_eq (by ring)
  · simp [he, min_eq_left (show M ≤ n - 1 by omega)]

end Truncation

/-! Finite weighted all-hit recovery, from a bound on a truncated factorial moment. -/
namespace AllHits
open Finset

variable {I : Type*} [Fintype I]

noncomputable def moment (w : I → ℝ) (N : I → ℕ) : ℝ :=
  ∑ i, w i * ((N i * (N i - 1) : ℕ) : ℝ)

noncomputable def allMass (w : I → ℝ) (N : I → ℕ) (n : ℕ) : ℝ :=
  ∑ i with N i = n, w i

/-- N counts real hits. M is a pointwise upper bound on the hit count.
Only N determines the all-hit mass. -/
theorem truncated (w : I → ℝ) (N M : I → ℕ) (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hN : ∀ i, N i ≤ n) (hM : ∀ i, N i ≤ M i) :
    moment w N ≤ moment w (fun i => min (M i) (n - 1)) +
      2 * ((n - 1 : ℕ) : ℝ) * allMass w N n := by
  unfold moment allMass
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hm := min_le_min_right (n - 1) (hM i)
  have hp := (Truncation.truncate (hN i)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)) _)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hp
  have h := mul_le_mul_of_nonneg_left hcast (hw i)
  rw [Nat.cast_add, mul_add] at h
  by_cases hi : N i = n
  · simpa only [hi, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, mul_comm (w i) (2 * _)] using h
  · simpa only [hi, ↓reduceIte, Nat.cast_zero, mul_zero] using h

/-- Compare the measured pair moment to a truncated majorant to force mass at complete coverage. -/
theorem recovery {w : I → ℝ} {N M : I → ℕ} {n : ℕ} {θ B : ℝ}
    (hn : 2 ≤ n) (hw : ∀ i, 0 ≤ w i) (hN : ∀ i, N i ≤ n) (hM : ∀ i, N i ≤ M i)
    (hθ : θ * n * ((n - 1 : ℕ) : ℝ) ≤ moment w N)
    (hB : moment w (fun i => min (M i) (n - 1)) ≤ B * n * ((n - 1 : ℕ) : ℝ)) :
    θ ≤ B + 2 * allMass w N n / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sub_le_iff_le_add', le_div_iff₀ hn0]
  apply le_of_mul_le_mul_right _ hn1
  linarith only [hθ, hB, truncated w N M n hw hN hM]

end AllHits

end GoldbachCircleToolkit.SoftMaskOverlap
