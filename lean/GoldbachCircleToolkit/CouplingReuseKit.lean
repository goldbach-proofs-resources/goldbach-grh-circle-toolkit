/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Compare two nonnegative arrays with matching marginals by swap_bound, then use shared to extract a repeatedly used label of positive mass. -/
namespace GoldbachCircleToolkit.CouplingReuse

/-! Comparing two couplings by residual energies on just one of them. -/
section Main
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]
  {p q : I → J → ℝ} {a : I → ℝ} {b : J → ℝ}

/-- Only the two conditional cancellations are needed for centering. -/
theorem center
    (hb : ∀ i, ∑ j, (p i j - q i j) * b j = 0)
    (ha : ∀ j, ∑ i, (p i j - q i j) * a i = 0)
    (A : I → ℝ) (B : J → ℝ) :
    (∑ i, ∑ j, (p i j - q i j) * A i * B j) =
      ∑ i, ∑ j, (p i j - q i j) * (A i - a i) * (B j - b j) := by
  have col : (∑ i, ∑ j, (p i j - q i j) * a i * B j) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← sum_mul, ha j, zero_mul]
  have row : (∑ i, ∑ j, (p i j - q i j) * (A i - a i) * b j) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp only [mul_right_comm _ (A i - a i) (b _), ← sum_mul, hb i, zero_mul]
  conv_rhs =>
    enter [2, i, 2, j]
    rw [mul_sub]
  simp only [sum_sub_distrib, row, sub_zero]
  conv_rhs =>
    enter [2, i, 2, j]
    rw [mul_sub, sub_mul]
  simp only [sum_sub_distrib, col, sub_zero]

theorem marginal_energy
    (hr : ∀ i, ∑ j, p i j = ∑ j, q i j)
    (hc : ∀ j, ∑ i, p i j = ∑ i, q i j)
    (X : I → ℝ) (Y : J → ℝ) :
    (∑ i, ∑ j, p i j * (X i ^ 2 + Y j ^ 2)) =
      ∑ i, ∑ j, q i j * (X i ^ 2 + Y j ^ 2) := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, hr i]
  · rw [sum_comm, sum_comm (f := fun i j => q i j * Y j ^ 2)]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, ← sum_mul, hc j]

private theorem single (hp : ∀ i j, 0 ≤ p i j) (X : I → ℝ) (Y : J → ℝ) :
    2 * |∑ i, ∑ j, p i j * X i * Y j| ≤
      ∑ i, ∑ j, p i j * (X i ^ 2 + Y j ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hp i j)]
  have h := mul_nonneg (hp i j) (sq_nonneg (|X i| - |Y j|))
  rw [sub_sq, sq_abs, sq_abs] at h
  linarith only [h]

/-- No factor depending on either cardinality or the number of blocks. Control a bilinear change by the residual energy of just the first coupling. -/
theorem swap_bound (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, ∑ j, p i j = ∑ j, q i j)
    (hc : ∀ j, ∑ i, p i j = ∑ i, q i j)
    (hb : ∀ i, ∑ j, (p i j - q i j) * b j = 0)
    (ha : ∀ j, ∑ i, (p i j - q i j) * a i = 0)
    (A : I → ℝ) (B : J → ℝ) :
    |∑ i, ∑ j, (p i j - q i j) * A i * B j| ≤
      ∑ i, ∑ j, p i j * ((A i - a i) ^ 2 + (B j - b j) ^ 2) := by
  let X := fun i => A i - a i
  let Y := fun j => B j - b j
  have h := single hq X Y
  rw [← marginal_energy hr hc X Y] at h
  rw [center hb ha]
  simp only [sub_mul, sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  linarith only [single hp X Y, h]

end Main

/-! A large aggregate forces a low conductor of positive mass with large reuse. -/
section Main
open Finset

variable {I J : Type*} {F : Finset I} {Q : Finset J}
  {A : I → ℝ} {w : J → I → ℝ} {L : I → Prop} {U B τ : ℝ}

/-- Separate labels with bounded reuse before estimating the remaining contributions. -/
theorem split_budget [DecidablePred L] (hA : ∀ f ∈ F, 0 ≤ A f)
    (hB : ∑ f ∈ F, A f ≤ B) (hU : 0 ≤ U)
    (hhigh : ∀ f ∈ F, ¬ L f → ∑ q ∈ Q, w q f ≤ U)
    (hrow : ∀ q ∈ Q, τ ≤ ∑ f ∈ F, w q f * A f) :
    (Q.card : ℝ) * τ ≤ U * B + ∑ q ∈ Q, ∑ f ∈ F.filter L, w q f * A f := by
  let H := F.filter fun f => ¬ L f
  have hh : ∑ q ∈ Q, ∑ f ∈ H, w q f * A f ≤ U * B := by
    rw [sum_comm]
    calc
      _ ≤ ∑ f ∈ H, U * A f := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨hF, hL⟩ := mem_filter.mp hf
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hhigh f hF hL) (hA f hF)
      _ ≤ U * B := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ => hA f hf).trans hB) hU
  calc
    _ = ∑ _q ∈ Q, τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q, ∑ f ∈ F, w q f * A f := sum_le_sum hrow
    _ = (∑ q ∈ Q, ∑ f ∈ H, w q f * A f) +
        ∑ q ∈ Q, ∑ f ∈ F.filter L, w q f * A f := by
      rw [add_comm, ← sum_add_distrib]
      exact sum_congr rfl fun q _ =>
        (sum_filter_add_sum_filter_not F L (fun f => w q f * A f)).symm
    _ ≤ _ := add_le_add_left hh _

/-- Only the positive-mass support is used in extracting a reusable label. -/
theorem shared (hA : ∀ f ∈ F, 0 ≤ A f)
    (hB : ∑ f ∈ F, A f ≤ B) (hU : 0 ≤ U)
    (hhigh : ∀ f ∈ F, ¬ L f → ∑ q ∈ Q, w q f ≤ U)
    (hrow : ∀ q ∈ Q, τ ≤ ∑ f ∈ F, w q f * A f)
    (hlarge : 2 * U * B < (Q.card : ℝ) * τ) :
    ∃ f ∈ F, L f ∧ 0 < A f ∧ (Q.card : ℝ) * τ < 2 * B * ∑ q ∈ Q, w q f := by
  classical
  let c := fun f => ∑ q ∈ Q, w q f
  have hs := split_budget hA hB hU hhigh hrow
  rw [sum_comm (s := Q)] at hs
  simp only [← sum_mul] at hs
  have h0 := mul_nonneg hU ((sum_nonneg hA).trans hB)
  have hp : 0 < ∑ f ∈ F.filter L, c f * A f := by
    unfold c
    linarith only [hs, h0, hlarge]
  let S := (F.filter L).filter fun f => 0 < c f * A f
  have hn : S.Nonempty := by
    by_contra he
    apply hp.not_ge
    exact sum_nonpos fun f hf => le_of_not_gt fun h => he ⟨f, mem_filter.mpr ⟨hf, h⟩⟩
  obtain ⟨f, hf, hm⟩ := exists_max_image S c hn
  obtain ⟨hfL, hpos⟩ := mem_filter.mp hf
  obtain ⟨hfF, hl⟩ := mem_filter.mp hfL
  have hcf : 0 < c f := lt_of_not_ge fun h =>
    hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg h (hA f hfF))
  have haf : 0 < A f := lt_of_not_ge fun h =>
    hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hcf.le h)
  refine ⟨f, hfF, hl, haf, ?_⟩
  have hb : ∑ i ∈ F.filter L, c i * A i ≤ c f * B := by
    calc
      _ ≤ ∑ i ∈ F.filter L, c f * A i := by
        refine sum_le_sum fun i hi => ?_
        have ha := hA i (mem_filter.mp hi).1
        by_cases hi' : 0 < c i * A i
        · exact mul_le_mul_of_nonneg_right (hm i (mem_filter.mpr ⟨hi, hi'⟩)) ha
        · exact (le_of_not_gt hi').trans (mul_nonneg hcf.le ha)
      _ ≤ c f * B := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hA i hi).trans hB) hcf.le
  unfold c at hb
  linarith only [hs, hb, hlarge]

end Main

/-! Aggregate readings over moduli while charging each conductor its full column weight. -/
namespace Columns
open Finset

variable {I J K : Type*} {F : Finset I} {D : Finset J} {S : Finset K}
  {A : I → ℝ} {G : J → ℝ} {w : J → I → ℝ} {L B τ : ℝ}

/-- Once the column bound is known, individual entries may even have either sign. -/
theorem budget (hA : ∀ f ∈ F, 0 ≤ A f)
    (hrow : ∀ d ∈ D, ∑ f ∈ F, w d f * A f ≤ G d)
    (hcol : ∀ f ∈ F, L ≤ ∑ d ∈ D, w d f)
    (hB : ∑ d ∈ D, G d ≤ B) : L * ∑ f ∈ F, A f ≤ B := by
  calc
    _ = ∑ f ∈ F, L * A f := mul_sum _ _ _
    _ ≤ ∑ f ∈ F, (∑ d ∈ D, w d f) * A f :=
      sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hcol f hf) (hA f hf)
    _ = ∑ d ∈ D, ∑ f ∈ F, w d f * A f := by simp only [sum_mul]; rw [sum_comm]
    _ ≤ ∑ d ∈ D, G d := sum_le_sum hrow
    _ ≤ B := hB

/-- Distinct witness moduli certify a lower bound for one column. -/
theorem column (f : I) {κ : K → J} {b : K → ℝ}
    (hw : ∀ d ∈ D, 0 ≤ w d f) (hmem : ∀ s ∈ S, κ s ∈ D)
    (hinj : Set.InjOn κ ↑S) (hb : ∀ s ∈ S, b s ≤ w (κ s) f) :
    ∑ s ∈ S, b s ≤ ∑ d ∈ D, w d f := by
  classical
  calc
    _ ≤ ∑ s ∈ S, w (κ s) f := sum_le_sum hb
    _ = ∑ d ∈ S.image κ, w d f := by rw [sum_image hinj]
    _ ≤ ∑ d ∈ D, w d f := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun d hd _ => hw d hd)
      intro d hd
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
      exact hmem s hs

/-- Count labels reaching the given positive mass threshold. -/
theorem exceptional [DecidablePred fun f => τ ≤ A f]
    (hA : ∀ f ∈ F, 0 ≤ A f)
    (hrow : ∀ d ∈ D, ∑ f ∈ F, w d f * A f ≤ G d)
    (hcol : ∀ f ∈ F, L ≤ ∑ d ∈ D, w d f)
    (hB : ∑ d ∈ D, G d ≤ B) (hL : 0 < L) (hτ : 0 < τ) :
    ((F.filter fun f => τ ≤ A f).card : ℝ) ≤ B / (L * τ) := by
  let E := F.filter fun f => τ ≤ A f
  have h : (E.card : ℝ) * τ ≤ ∑ f ∈ F, A f := by
    calc
      _ = ∑ _f ∈ E, τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ E, A f := sum_le_sum fun _ hf => (mem_filter.mp hf).2
      _ ≤ ∑ f ∈ F, A f :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ => hA f hf
  rw [le_div_iff₀ (mul_pos hL hτ), mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h hL.le).trans (budget hA hrow hcol hB)

end Columns

/-! Truncated overlaps from pointwise domination by one or two tables. -/
namespace Overlap
open Finset
variable {I : Type*} (A : Finset I) (f g z e : I → ℝ) {K : ℝ}

theorem single (hK : 1 ≤ K) (hf : ∀ i ∈ A, 0 ≤ f i) (he : ∀ i ∈ A, 0 ≤ e i)
    (h : ∀ i ∈ A, f i ≤ K * (g i + e i)) :
    (∑ i ∈ A, f i) / K - (∑ i ∈ A, e i) ≤ ∑ i ∈ A, min (f i) (g i) := by
  rw [sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => le_min ?_ ?_
  · exact (sub_le_self _ (he i hi)).trans (div_le_self (hf i hi) hK)
  · rw [sub_le_iff_le_add, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hK), mul_comm]
    exact h i hi

theorem two (hK : 1 ≤ K) (hf : ∀ i ∈ A, 0 ≤ f i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (hz : ∀ i ∈ A, 0 ≤ z i) (he : ∀ i ∈ A, 0 ≤ e i)
    (h : ∀ i ∈ A, f i ≤ K * (g i + z i + e i)) :
    (∑ i ∈ A, f i) / K - (∑ i ∈ A, e i) ≤
      (∑ i ∈ A, min (f i) (g i)) + ∑ i ∈ A, min (f i) (z i) := by
  refine (single A f (fun i => g i + z i) e hK hf he h).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rcases le_total (f i) (g i) with hfg | hgf
  · rw [min_eq_left hfg]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min (hf i hi) (hz i hi)))
  rw [min_eq_right hgf]
  rcases le_total (f i) (z i) with hfz | hzf
  · rw [min_eq_left hfz]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (hg i hi))
  rw [min_eq_right hzf]
  exact min_le_right _ _

/-- One of two comparison tables retains at least half the guaranteed truncated overlap. -/
theorem witness (hK : 1 ≤ K) (hf : ∀ i ∈ A, 0 ≤ f i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (hz : ∀ i ∈ A, 0 ≤ z i) (he : ∀ i ∈ A, 0 ≤ e i)
    (h : ∀ i ∈ A, f i ≤ K * (g i + z i + e i)) :
    ((∑ i ∈ A, f i) / K - (∑ i ∈ A, e i)) / 2 ≤ (∑ i ∈ A, min (f i) (g i)) ∨
    ((∑ i ∈ A, f i) / K - (∑ i ∈ A, e i)) / 2 ≤ (∑ i ∈ A, min (f i) (z i)) := by
  by_cases hg' : ((∑ i ∈ A, f i) / K - (∑ i ∈ A, e i)) / 2 ≤ (∑ i ∈ A, min (f i) (g i))
  · exact Or.inl hg'
  right
  linarith only [hg', two A f g z e hK hf hg hz he h]

end Overlap

end GoldbachCircleToolkit.CouplingReuse
