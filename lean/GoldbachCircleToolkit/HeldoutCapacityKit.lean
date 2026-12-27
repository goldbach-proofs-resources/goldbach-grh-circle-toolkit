/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a signed prediction to a held-out sample and rescale an allocation from estimated capacities to actual ones with unit loss coefficient. Includes masked cancellation and sparse restrictions. -/
namespace GoldbachCircleToolkit.HeldoutCapacity

/-! Exact sampling variance for real coordinate vectors.
Only the centered second-moment matrix enters the identity. -/
namespace SampleVariance
open Finset

variable {I Ω K : Type*} [DecidableEq I] (s : Finset I) (t : Finset Ω)
    (w : Ω → ℝ) (m : Ω → I → ℝ) (a : I → ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ s,
      (∑ ω ∈ t, w ω * (m ω i - 1) * (m ω j - 1)) = if i = j then a i else 0)

include hc

/-- Transfer diagonal sampling covariances to a bilinear form. -/
theorem mixed (x y : I → ℝ) :
    (∑ ω ∈ t, w ω * (∑ i ∈ s, (m ω i - 1) * x i) *
      (∑ j ∈ s, (m ω j - 1) * y j)) = ∑ i ∈ s, a i * x i * y i := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, (if i = j then a i else 0) * x j * y i := by
      refine sum_congr rfl fun j hj => ?_
      rw [← hc i hi j hj, sum_mul, sum_mul]
      exact sum_congr rfl fun ω _ => by ring
    _ = _ := by simp [ite_mul, hi]

theorem scalar (x : I → ℝ) :
    (∑ ω ∈ t, w ω * (∑ i ∈ s, (m ω i - 1) * x i) ^ 2) =
      ∑ i ∈ s, a i * x i ^ 2 := by
  simpa only [sq, mul_assoc] using mixed s t w m a hc x x

/-- Sum the variance over coordinates using the same diagonal covariance assumption. -/
theorem coordinates (u : Finset K) (x : I → K → ℝ) :
    (∑ ω ∈ t, w ω * ∑ k ∈ u, (∑ i ∈ s, (m ω i - 1) * x i k) ^ 2) =
      ∑ i ∈ s, a i * ∑ k ∈ u, x i k ^ 2 := by
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := s)]
  exact sum_congr rfl fun k _ => scalar s t w m a hc (fun i => x i k)

end SampleVariance

/-! Removing a forbidden set and replacing a predictor in a signed correlation. -/
namespace Heldout
open Finset
variable {I : Type*} {s : Finset I} {w z t r : I → ℝ} {m B D e η : ℝ}

private theorem weighted_bound (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∑ i ∈ s, w i * z i ^ 2 ≤ B) (ht : ∑ i ∈ s, w i * t i ^ 2 ≤ D) :
    (∑ i ∈ s, w i * z i * t i) ≤ √(B * D) := by
  have hn (f : I → ℝ) (i : I) (hi : i ∈ s) : 0 ≤ w i * f i ^ 2 :=
    mul_nonneg (hw i hi) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul hz ht (sum_nonneg (hn t)) ((sum_nonneg (hn z)).trans hz))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s (hn z) (hn t) (fun i _ => by apply le_of_eq; ring)

variable [DecidableEq I] {E : Finset I}

/-- Remove the observed labels at a cost controlled by their signal energy. -/
theorem heldout (hE : E ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : m ≤ ∑ i ∈ s, w i * z i * t i)
    (he : ∑ i ∈ E, w i * z i ^ 2 ≤ e) (ht : ∑ i ∈ s, w i * t i ^ 2 ≤ D) :
    m ≤ √(e * D) + ∑ i ∈ s \ E, w i * z i * t i := by
  have htE : ∑ i ∈ E, w i * t i ^ 2 ≤ D :=
    (sum_le_sum_of_subset_of_nonneg hE fun i hi _ =>
      mul_nonneg (hw i hi) (sq_nonneg _)).trans ht
  refine hm.trans ?_
  rw [← sum_sdiff hE, add_comm]
  exact add_le_add (weighted_bound (fun i hi => hw i (hE hi)) he htE) le_rfl

/-- Combine deletion of observed labels and replacement of the predictor in one lower bound. -/
theorem replace_predictor (hE : E ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : m ≤ ∑ i ∈ s, w i * z i * t i)
    (he : ∑ i ∈ E, w i * z i ^ 2 ≤ e) (ht : ∑ i ∈ s, w i * t i ^ 2 ≤ D)
    (hz : ∑ i ∈ s, w i * z i ^ 2 ≤ B)
    (hr : ∑ i ∈ s, w i * |r i - t i| ^ 2 ≤ η) :
    m ≤ √(e * D) + √(B * η) + ∑ i ∈ s \ E, w i * z i * r i := by
  have sub (f : I → ℝ) : (∑ i ∈ s \ E, w i * f i ^ 2) ≤ ∑ i ∈ s, w i * f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _)
  have herr : ∑ i ∈ s \ E, w i * (t i - r i) ^ 2 ≤ η := by
    refine (sub (fun i => t i - r i)).trans ?_
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hr
    rw [sq_abs, ← neg_sub (r i) (t i), neg_sq]
  have h := weighted_bound (fun i hi => hw i (mem_sdiff.mp hi).1) ((sub z).trans hz) herr
  simp only [mul_sub, sum_sub_distrib] at h
  rw [add_assoc]
  exact (heldout hE hw hm he ht).trans (add_le_add le_rfl (sub_le_iff_le_add.mp h))

end Heldout

/-! Transferring feasible capacities to attenuated readings, including zero-energy slots. -/
namespace Retained
open Finset

variable {I : Type*} {s : Finset I} {f E w T G : I → ℝ} {C : ℝ}

noncomputable def ratio (f E : I → ℝ) (b : I) : ℝ := f b / E b

theorem slot {b : I} (hf : 0 ≤ f b) (he : f b ≤ E b) :
    0 ≤ ratio f E b ∧ ratio f E b ≤ 1 ∧ ratio f E b * E b = f b ∧
      ratio f E b ^ 2 * E b ≤ f b := by
  rcases (hf.trans he).eq_or_lt with h | h
  · have hz := le_antisymm (he.trans h.ge) hf
    simp [ratio, hz]
  have h0 : 0 ≤ ratio f E b := div_nonneg hf h.le
  have h1 : ratio f E b ≤ 1 := (div_le_iff₀ h).mpr (by simpa using he)
  have h2 : ratio f E b * E b = f b := div_mul_cancel₀ _ h.ne'
  refine ⟨h0, h1, h2, ?_⟩
  rw [sq, mul_assoc, h2]
  exact mul_le_of_le_one_left hf h1

theorem mass (hf : ∀ b ∈ s, 0 ≤ f b) (he : ∀ b ∈ s, f b ≤ E b) :
    (∑ b ∈ s, ratio f E b * E b) = ∑ b ∈ s, f b :=
  sum_congr rfl fun b hb => (slot (hf b hb) (he b hb)).2.2.1

theorem energy (hf : ∀ b ∈ s, 0 ≤ f b) (he : ∀ b ∈ s, f b ≤ E b) :
    (∑ b ∈ s, ratio f E b ^ 2 * E b) ≤ ∑ b ∈ s, f b :=
  sum_le_sum fun b hb => (slot (hf b hb) (he b hb)).2.2.2

/-- Preserve a nonnegative weighted constraint when passing to attenuated energy. -/
theorem masked (hf : ∀ b ∈ s, 0 ≤ f b) (he : ∀ b ∈ s, f b ≤ E b)
    (hw : ∀ b ∈ s, 0 ≤ w b) (hC : (∑ b ∈ s, w b * f b) ≤ C) :
    (∑ b ∈ s, w b * ratio f E b ^ 2 * E b) ≤ C := by
  refine le_trans (sum_le_sum fun b hb => ?_) hC
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (slot (hf b hb) (he b hb)).2.2.2 (hw b hb)

/-- Bound the correlation with a control after attenuation, including slots of zero capacity. -/
theorem reading (hf : ∀ b ∈ s, 0 ≤ f b) (he : ∀ b ∈ s, f b ≤ E b)
    (hg : ∀ b ∈ s, 0 ≤ G b) (ht : ∀ b ∈ s, T b ^ 2 ≤ E b * G b) :
    |∑ b ∈ s, ratio f E b * T b| ^ 2 ≤ (∑ b ∈ s, f b) * ∑ b ∈ s, G b := by
  have hbound (b : I) (hb : b ∈ s) : |ratio f E b * T b| ≤ √(f b) * √(G b) := by
    rw [← Real.sqrt_mul (hf b hb)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, mul_pow]
    refine (mul_le_mul_of_nonneg_left (ht b hb) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slot (hf b hb) (he b hb)).2.2.2 (hg b hb)
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hbound)
  refine (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun b => √(f b)) (fun b => √(G b))
  rwa [sum_congr rfl (fun b hb => Real.sq_sqrt (hf b hb)),
    sum_congr rfl (fun b hb => Real.sq_sqrt (hg b hb))] at hcs

end Retained

/-! Transfer a feasible allocation learned under estimated capacities to true capacities. -/
namespace CapacityTransfer
open Finset

variable {I : Type*} {s : Finset I} {E T f g : I → ℝ}

open Retained

theorem discrepancy (E : I → ℝ) {i : I} (hg : 0 ≤ g i) (ht : g i ≤ T i) :
    |g i - ratio g T i * E i| ≤ |E i - T i| := by
  obtain ⟨h0, h1, hr, _⟩ := slot hg ht
  calc
    _ = |ratio g T i * (T i - E i)| := by rw [mul_sub, hr]
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg h0, abs_sub_comm (T i)]
      exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem clipped {i : I} (he : 0 ≤ E i) (hg : 0 ≤ g i) (ht : g i ≤ T i) :
    |min (g i) (E i) - ratio g T i * E i| ≤ |E i - T i| := by
  obtain ⟨h0, h1, hr, _⟩ := slot hg ht
  rcases le_total (g i) (E i) with h | h
  · rw [min_eq_left h]
    exact discrepancy E hg ht
  rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left he h1))]
  exact (sub_le_sub h le_rfl).trans ((le_abs_self _).trans (discrepancy E hg ht))

/-- Clipping and rescaling can incur positive losses only on opposite sides
of the comparison between the estimated and true capacities. -/
theorem transfer_sharp (hf : ∀ i ∈ s, f i ≤ E i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (ht : ∀ i ∈ s, g i ≤ T i)
    (hopt : (∑ i ∈ s, min (f i) (T i)) ≤ ∑ i ∈ s, g i) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, ratio g T i * E i) + ∑ i ∈ s, |E i - T i| := by
  have hl : (∑ i ∈ s, ((f i - min (f i) (T i)) + (g i - ratio g T i * E i))) ≤
      ∑ i ∈ s, |E i - T i| := by
    refine sum_le_sum fun i hi => ?_
    rcases le_total (f i) (T i) with h | h
    · rw [min_eq_left h, sub_self, zero_add]
      exact (le_abs_self _).trans (discrepancy E (hg i hi) (ht i hi))
    obtain ⟨h0, _, hr, _⟩ := slot (hg i hi) (ht i hi)
    have hle := hr.ge.trans (mul_le_mul_of_nonneg_left (h.trans (hf i hi)) h0)
    rw [min_eq_right h]
    exact (add_le_of_nonpos_right (sub_nonpos.mpr hle)).trans
      ((sub_le_sub (hf i hi) le_rfl).trans (le_abs_self _))
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at hl
  linarith only [hl, hopt]

end CapacityTransfer

/-! Matching positive and negative capacity within each cell.
The error penalty per cell only needs the larger of the two losses. -/
namespace MatchedMass
open Finset

private theorem cell {A B P C e f : ℝ} (ha : P ≤ A + e) (hb : -C ≤ B + f) :
    P - |P + C| - max e f ≤ min A B := by
  apply le_min
  · linarith only [ha, abs_nonneg (P + C), le_max_left e f]
  · linarith only [hb, le_abs_self (P + C), le_max_right e f]

variable {I : Type*} (s : Finset I) (A B P C : I → ℝ)

/-- Charge the larger of the two local losses in each cell. -/
theorem losses (e f : I → ℝ)
    (ha : ∀ i ∈ s, P i ≤ A i + e i) (hb : ∀ i ∈ s, -C i ≤ B i + f i) :
    (∑ i ∈ s, P i) - (∑ i ∈ s, |P i + C i|) - (∑ i ∈ s, max (e i) (f i)) ≤
      ∑ i ∈ s, min (A i) (B i) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i hi => cell (ha i hi) (hb i hi)

theorem matched (ha : ∀ i ∈ s, P i ≤ A i) (hb : ∀ i ∈ s, -C i ≤ B i) :
    (∑ i ∈ s, P i) - (∑ i ∈ s, |P i + C i|) ≤ ∑ i ∈ s, min (A i) (B i) := by
  simpa using losses s A B P C (fun _ => 0) (fun _ => 0)
    (by simpa using ha) (by simpa using hb)

/-- Retain matched mass from two signed readings with separate budgets for truncation errors. -/
theorem budget (e f : I → ℝ) {E F : ℝ}
    (ha : ∀ i ∈ s, P i ≤ A i + e i) (hb : ∀ i ∈ s, -C i ≤ B i + f i)
    (he : ∀ i ∈ s, 0 ≤ e i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hE : ∑ i ∈ s, e i ≤ E) (hF : ∑ i ∈ s, f i ≤ F) :
    (∑ i ∈ s, P i) - (∑ i ∈ s, |P i + C i|) - (E + F) ≤
      ∑ i ∈ s, min (A i) (B i) := by
  refine le_trans (sub_le_sub_left ?_ _) (losses s A B P C e f ha hb)
  refine le_trans ?_ (add_le_add hE hF)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => max_le (le_add_of_nonneg_right (hf i hi))
    (le_add_of_nonneg_left (he i hi))

theorem subset (t : Finset I) (ht : t ⊆ s)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (ha : ∀ i ∈ t, P i ≤ A i) (hb : ∀ i ∈ t, -C i ≤ B i) :
    (∑ i ∈ t, P i) - (∑ i ∈ t, |P i + C i|) ≤ ∑ i ∈ s, min (A i) (B i) :=
  (matched t A B P C ha hb).trans (sum_le_sum_of_subset_of_nonneg ht fun i hi _ =>
    le_min (hA i hi) (hB i hi))

end MatchedMass

/-! Sparse restriction with separate absolute and signed guarantees. -/
namespace SparseRestriction
open Finset

variable {I J : Type*}

/-- Only the domination on the selected set is needed. -/
theorem restrict (s : Finset I) (R : I → Prop) [DecidablePred R] (w a : I → ℝ)
    {r C K b : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (ha : ∀ i ∈ s, R i → |a i| ≤ C * w i)
    (hw : (∑ i ∈ s with R i, w i) ≤ K / r)
    (hb : b / r ≤ ∑ i ∈ s with R i, a i) :
    r * (∑ i ∈ s with R i, |a i|) ≤ C * K ∧ b ≤ r * (∑ i ∈ s with R i, a i) := by
  constructor
  · rw [mul_comm, ← le_div_iff₀ hr, mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hC)
    rw [mul_sum]
    exact sum_le_sum fun i hi => ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · rw [mul_comm]
    exact (div_le_iff₀ hr).mp hb

/-- The scale, support, weights and signed data may all vary with the branch. -/
theorem mixture (t : Finset J) (p r : J → ℝ) (s : J → Finset I)
    (R : J → I → Prop) [∀ j, DecidablePred (R j)] (w a : J → I → ℝ)
    {C K b : ℝ} (hp : ∀ j ∈ t, 0 ≤ p j) (h1 : ∑ j ∈ t, p j = 1)
    (hr : ∀ j ∈ t, 0 < r j) (hC : 0 ≤ C)
    (ha : ∀ j ∈ t, ∀ i ∈ s j, R j i → |a j i| ≤ C * w j i)
    (hw : ∀ j ∈ t, (∑ i ∈ s j with R j i, w j i) ≤ K / r j)
    (hb : ∀ j ∈ t, b / r j ≤ ∑ i ∈ s j with R j i, a j i) :
    (∑ j ∈ t, p j * (r j * ∑ i ∈ s j with R j i, |a j i|)) ≤ C * K ∧
      b ≤ ∑ j ∈ t, p j * (r j * ∑ i ∈ s j with R j i, a j i) := by
  have h (j : J) (hj : j ∈ t) :=
    restrict (s j) (R j) (w j) (a j) (hr j hj) hC (ha j hj) (hw j hj) (hb j hj)
  constructor
  · refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj).1 (hp j hj)).trans_eq ?_
    rw [← sum_mul, h1, one_mul]
  · refine le_trans ?_ (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj).2 (hp j hj))
    rw [← sum_mul, h1, one_mul]

end SparseRestriction

/-! Cancellation of a row-independent sieve main term under balanced coefficients. -/
namespace CRTBalance
open Finset

variable {I D : Type*} (s : Finset I) (t : Finset D)
    (c : I → ℝ) (a : D → ℝ) (K : D → D → ℝ)

theorem balance (hc : ∑ i ∈ s, c i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ t, ∑ e ∈ t,
      c i * c j * a d * a e * K d e) = 0 := by
  simp only [mul_assoc, ← mul_sum, ← sum_mul, hc, zero_mul, mul_zero, sum_const_zero]

/-- M marks removed pairs. No symmetry or diagonal convention is required. -/
theorem complementary (M : I → I → Prop) [DecidableRel M] (hc : ∑ i ∈ s, c i = 0) :
    (∑ i ∈ s, ∑ j ∈ s with ¬ M i j, ∑ d ∈ t, ∑ e ∈ t,
      c i * c j * a d * a e * K d e) =
      -(∑ i ∈ s, ∑ j ∈ s with M i j, ∑ d ∈ t, ∑ e ∈ t,
        c i * c j * a d * a e * K d e) := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← sum_add_distrib]
  simp_rw [sum_filter_add_sum_filter_not]
  exact balance s t c a K hc

/-- Bound the surviving main term by the absolute weight of the deleted pairs. -/
theorem masked (M : I → I → Prop) [DecidableRel M] (hc : ∑ i ∈ s, c i = 0) :
    |∑ i ∈ s, ∑ j ∈ s with ¬ M i j, ∑ d ∈ t, ∑ e ∈ t,
      c i * c j * a d * a e * K d e| ≤
      (∑ i ∈ s, ∑ j ∈ s with M i j, |c i| * |c j|) *
        ∑ d ∈ t, ∑ e ∈ t, |a d * a e * K d e| := by
  rw [complementary s t c a K M hc, abs_neg, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  simp only [abs_mul, mul_assoc, le_refl]

end CRTBalance

/-! Centered finite moments and the exceptional pairs of a CRT kernel. -/
namespace CRTResidual
open Finset

variable {Ω I : Type*}

theorem covariance (s : Finset Ω) (w X Y : Ω → ℝ) {a b t : ℝ}
    (hw : ∑ i ∈ s, w i = 1) (hx : ∑ i ∈ s, w i * X i = a)
    (hy : ∑ i ∈ s, w i * Y i = b) (ht : ∑ i ∈ s, w i * X i * Y i = t) :
    (∑ i ∈ s, w i * (X i - a) * (Y i - b)) = t - a * b := by
  calc
    _ = ∑ i ∈ s, (w i * X i * Y i - w i * X i * b - w i * Y i * a +
        w i * (a * b)) := sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        ← sum_mul, hw, hx, hy, ht]
      ring

noncomputable def mass (g : ℕ) (h : ℤ) : ℝ := if (g : ℤ) ∣ h then g else 0

private theorem coprime (h : ℤ) (v w : ℝ) : (mass 1 h - 1) / (v * w) = 0 := by
  simp [mass]

/-- Bound the residual by the contribution of pairs with nontrivial common divisor parameter. -/
theorem residual (s : Finset I) (c v : I → ℝ) (g : I → I → ℕ) (h : I → I → ℤ)
    (hv : ∀ i ∈ s, 0 < v i) :
    |∑ i ∈ s, ∑ j ∈ s, c i * c j * ((mass (g i j) (h i j) - 1) / (v i * v j))| ≤
      ∑ i ∈ s, ∑ j ∈ s with g i j ≠ 1,
        |c i| / v i * (|c j| / v j) * (1 + mass (g i j) (h i j)) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  by_cases hg : g i j = 1
  · simp [hg, coprime]
  rw [ite_eq_left hg, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (hv i hi),
    abs_of_pos (hv j hj)]
  let r := mass (g i j) (h i j)
  have hr : 0 ≤ r := by
    unfold r mass
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hb : |r - 1| ≤ 1 + r := by
    simpa only [abs_of_nonneg hr, abs_one, add_comm] using abs_sub r (1 : ℝ)
  calc
    _ = |c i| / v i * (|c j| / v j) * |r - 1| := by
      unfold r
      rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg
      (div_nonneg (abs_nonneg _) (hv i hi).le) (div_nonneg (abs_nonneg _) (hv j hj).le))

end CRTResidual

end GoldbachCircleToolkit.HeldoutCapacity
