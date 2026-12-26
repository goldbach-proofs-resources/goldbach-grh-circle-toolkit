/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Dual certificates for finite families of complex subspace distances, cluster prices and simultaneous approximation.
Use JointDistance.joint_iff for duality and SharedSphere.exists_preimage for a common input. -/
namespace GoldbachCircleToolkit.JointWidth

/-! A norming functional on the seminormed quotient detects distance even for
a nonclosed subspace. The approximation conclusion uses a strict tolerance. -/
namespace SubspaceDistance
open Metric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (S : Submodule 𝕜 E) (x : E) {B : ℝ}

/-- The dual maximum is attained, including at points of the closure. -/
theorem exists_norming :
    ∃ ℓ : E →L[𝕜] 𝕜, ‖ℓ‖ ≤ 1 ∧ (∀ y ∈ S, ℓ y = 0) ∧
      ‖ℓ x‖ = infDist x (S : Set E) := by
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' 𝕜 (S.mkQL x)
  refine ⟨g.comp S.mkQL, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    exact (g.le_opNorm (S.mkQL y)).trans
      (mul_le_mul hg (Submodule.Quotient.norm_mk_le S y) (norm_nonneg _) zero_le_one)
  · intro y hy
    have hy0 : S.mkQL y = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr hy
    rw [ContinuousLinearMap.comp_apply, hy0, map_zero]
  · rw [ContinuousLinearMap.comp_apply, hx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x

theorem infDist_le_of_dual
    (h : ∀ ℓ : E →L[𝕜] 𝕜, ‖ℓ‖ ≤ 1 → (∀ y ∈ S, ℓ y = 0) → ‖ℓ x‖ ≤ B) :
    infDist x (S : Set E) ≤ B := by
  obtain ⟨ℓ, hℓ, hz, hx⟩ := exists_norming S x
  exact hx.symm.le.trans (h ℓ hℓ hz)

/-- Test distance by all continuous annihilators in the dual unit ball. -/
theorem infDist_le_iff_dual :
    infDist x (S : Set E) ≤ B ↔
      ∀ ℓ : E →L[𝕜] 𝕜, ‖ℓ‖ ≤ 1 → (∀ y ∈ S, ℓ y = 0) → ‖ℓ x‖ ≤ B := by
  refine ⟨?_, infDist_le_of_dual S x⟩
  intro h ℓ hℓ hz
  refine le_trans ?_ h
  apply (le_infDist ⟨0, S.zero_mem⟩).mpr
  intro y hy
  rw [dist_eq_norm]
  have hxy := (ℓ.le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))
  simpa only [map_sub, hz y hy, sub_zero, one_mul] using hxy

/-- A strict tolerance recovers a primal witness without a closedness hypothesis. -/
theorem exists_approx
    (h : ∀ ℓ : E →L[𝕜] 𝕜, ‖ℓ‖ ≤ 1 → (∀ y ∈ S, ℓ y = 0) → ‖ℓ x‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ S, ‖x - y‖ < B + ε := by
  have hlt := (infDist_le_of_dual S x h).trans_lt (lt_add_of_pos_right B hε)
  obtain ⟨y, hy, hd⟩ := (infDist_lt_iff ⟨0, S.zero_mem⟩).mp hlt
  exact ⟨y, hy, by rwa [dist_eq_norm] at hd⟩

end SubspaceDistance

/-! Exact joint duality for a finite family of possibly nonclosed complex subspaces. -/
namespace JointDistance
open Metric Finset

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The value itself is real and nonnegative, so summation incurs no phase loss. -/
theorem exists_aligned (S : Submodule ℂ E) (x : E) :
    ∃ f : E →L[ℂ] ℂ, ‖f‖ ≤ 1 ∧ (∀ y ∈ S, f y = 0) ∧
      f x = (infDist x (S : Set E) : ℂ) := by
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℂ (S.mkQL x)
  refine ⟨g.comp S.mkQL, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    exact (g.le_opNorm (S.mkQL y)).trans
      (mul_le_mul hg (Submodule.Quotient.norm_mk_le S y) (norm_nonneg _) zero_le_one)
  · intro y hy
    have hy0 : S.mkQL y = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr hy
    rw [ContinuousLinearMap.comp_apply, hy0, map_zero]
  · have hd : ‖S.mkQL x‖ = infDist x (S : Set E) :=
      QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x
    rw [ContinuousLinearMap.comp_apply, hx, hd]
    rfl

variable [Fintype I] (S : I → Submodule ℂ E) (x : I → E) {B : ℝ}

/-- Simultaneous testing on annihilators implies the squared-distance budget. -/
theorem joint_le (hB : 0 ≤ B)
    (h : ∀ f : I → E →L[ℂ] ℂ, (∀ i, ‖f i‖ ≤ 1) → (∀ i, ∀ y ∈ S i, f i y = 0) →
      ∀ c : I → ℝ, (∀ i, 0 ≤ c i) →
        ‖∑ i, (c i : ℂ) * f i (x i)‖ ^ 2 ≤ B * ∑ i, c i ^ 2) :
    ∑ i, infDist (x i) (S i : Set E) ^ 2 ≤ B := by
  choose f hf hz hx using fun i => exists_aligned (S i) (x i)
  let d := fun i => infDist (x i) (S i : Set E)
  have ht := h f hf hz d (fun _ => infDist_nonneg)
  have he : (∑ i, (d i : ℂ) * f i (x i)) = ((∑ i, d i ^ 2 : ℝ) : ℂ) := by
    simp only [hx, Complex.ofReal_sum, Complex.ofReal_mul, pow_two, d]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two] at ht
  by_cases hp : 0 < ∑ i, d i ^ 2
  · exact le_of_mul_le_mul_right ht hp
  · exact (le_of_not_gt hp).trans hB

/-- The optimal sum of squared distances is detected by nonnegative real tests. -/
theorem joint_iff (hB : 0 ≤ B) :
    (∑ i, infDist (x i) (S i : Set E) ^ 2 ≤ B) ↔
      ∀ f : I → E →L[ℂ] ℂ, (∀ i, ‖f i‖ ≤ 1) → (∀ i, ∀ y ∈ S i, f i y = 0) →
      ∀ c : I → ℝ, (∀ i, 0 ≤ c i) →
        ‖∑ i, (c i : ℂ) * f i (x i)‖ ^ 2 ≤ B * ∑ i, c i ^ 2 := by
  refine ⟨?_, joint_le S x hB⟩
  intro h f hf hz c hc
  have hdist (i : I) : ‖f i (x i)‖ ≤ infDist (x i) (S i : Set E) :=
    (SubspaceDistance.infDist_le_iff_dual (S i) (x i)).mp le_rfl (f i) (hf i) (hz i)
  have hs : ‖∑ i, (c i : ℂ) * f i (x i)‖ ≤ ∑ i, infDist (x i) (S i : Set E) * c i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc i), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdist i) (hc i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ (fun i => infDist (x i) (S i : Set E)) c).trans
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)))

end JointDistance

/-! Exact price of a cluster majorant and a lower bound after clipping. -/
namespace ClusterPrice
open Finset

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C] (π : I → C) (p : I → ℝ)

noncomputable def price (c : C) : ℝ := ∑ i with π i = c, p i

omit [Fintype C] in
theorem price_nonneg (hp : ∀ i, 0 ≤ p i) (c : C) : 0 ≤ price π p c :=
  sum_nonneg fun i _ => hp i

theorem regroup (y : C → ℝ) :
    (∑ i, p i * y (π i)) = ∑ c, price π p c * y c := by
  have hc : ∀ i ∈ univ, π i ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hc (fun i => p i * y (π i))]
  refine sum_congr rfl fun c _ => ?_
  rw [price, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Aggregate prices before applying the squared norm estimate. -/
theorem price_le (x : I → ℝ) (y : C → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y (π i)) :
    (∑ i, p i * x i) ^ 2 ≤ (∑ c, price π p c ^ 2) * ∑ c, y c ^ 2 := by
  have hl : (∑ i, p i * x i) ≤ ∑ i, p i * y (π i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hp i)
  rw [regroup π p y] at hl
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)) hl 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (price π p) y)

/-- For nonnegative prices this witness is admissible by price_nonneg. -/
theorem price_sharp :
    (∑ i, p i * price π p (π i)) ^ 2 =
      (∑ c, price π p c ^ 2) * ∑ c, price π p c ^ 2 := by
  rw [regroup]
  simp only [pow_two]

omit [DecidableEq C] in
theorem clipped_le (P : C → ℝ) (t : ℝ) {m : ℕ}
    (hm : m ≤ (univ.filter fun c => t ≤ P c).card) :
    (m : ℝ) * t ^ 2 ≤ ∑ c, min (P c) t ^ 2 := by
  let s := univ.filter fun c => t ≤ P c
  calc
    _ ≤ (s.card : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
    _ = ∑ c ∈ s, min (P c) t ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun c hc => by rw [min_eq_right (mem_filter.mp hc).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _

end ClusterPrice

/-! Directional support witnesses imply exact coverage by one convex image. -/
namespace SharedSphere
open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : ℝ}

/-- The witness may depend on the direction. The zero direction supplies nonemptiness. -/
theorem mem_of_support {C : Set E} (hc : IsComplete C) (hv : Convex ℝ C)
    (h : ∀ y : E, ∃ z ∈ C, R * ‖y‖ ≤ ⟪y, z⟫) {x : E} (hx : ‖x‖ ≤ R) :
    x ∈ C := by
  obtain ⟨a, ha, _⟩ := h 0
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨a, ha⟩ hc hv x
  obtain ⟨w, hw, hsup⟩ := h (x - z)
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hv hz).mp hmin w hw
  rw [inner_sub_right, sub_nonpos] at hproj
  have hn : ‖x - z‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, sub_nonpos]
    calc
      _ ≤ ‖x - z‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖x - z‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = R * ‖x - z‖ := mul_comm _ _
      _ ≤ _ := hsup.trans hproj
  have heq : x = z := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))))
  exact heq.symm ▸ hz

theorem closedBall_subset {C : Set E} (hc : IsCompact C) (hv : Convex ℝ C)
    (h : ∀ y : E, ∃ z ∈ C, R * ‖y‖ ≤ ⟪y, z⟫) :
    closedBall (0 : E) R ⊆ C := by
  intro x hx
  exact mem_of_support hc.isComplete hv h (by simpa using hx)

/-- A single preimage realizes the entire requested output vector. -/
theorem exists_preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hc : IsCompact K) (hv : Convex ℝ K) (T : F →L[ℝ] E)
    (h : ∀ y : E, ∃ u ∈ K, R * ‖y‖ ≤ ⟪y, T u⟫) {x : E} (hx : ‖x‖ ≤ R) :
    ∃ u ∈ K, T u = x := by
  refine mem_of_support (hc.image T.continuous).isComplete (hv.linear_image T.toLinearMap) ?_ hx
  intro y
  obtain ⟨u, hu, hy⟩ := h y
  exact ⟨T u, ⟨u, hu, rfl⟩, hy⟩

/-- Lift one target in the output ball to the given finite-dimensional input ball. -/
theorem finite_ball_preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (T : F →ₗ[ℝ] E) {B : ℝ}
    (h : ∀ y : E, ∃ u, ‖u‖ ≤ B ∧ R * ‖y‖ ≤ ⟪y, T u⟫) {x : E} (hx : ‖x‖ ≤ R) :
    ∃ u, ‖u‖ ≤ B ∧ T u = x := by
  simpa using exists_preimage (isCompact_closedBall (0 : F) B) (convex_closedBall _ _)
    T.toContinuousLinearMap (R := R) (by simpa using h) hx

/-- All directional witnesses together certify ball containment in a finite convex hull. -/
theorem finite_hull {I : Type*} [Finite I] (v : I → E)
    (h : ∀ y : E, ∃ i, R * ‖y‖ ≤ ⟪y, v i⟫) :
    closedBall (0 : E) R ⊆ convexHull ℝ (Set.range v) := by
  refine closedBall_subset ((Set.finite_range v).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ?_
  intro y
  obtain ⟨i, hi⟩ := h y
  exact ⟨v i, subset_convexHull ℝ _ (Set.mem_range_self i), hi⟩

end SharedSphere

/-! Weighted annihilator certificates for distance in the sum of absolute values. -/
namespace Leverage
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]

/-- The mass lost by downweighting is bounded by the total leverage divided
by the threshold. No integrality assumption on the weights is needed. -/
theorem weight_lower (w lev : α → ℝ) {τ d : ℝ} (hτ : 0 < τ)
    (hw : ∀ a, 0 ≤ w a) (hl : ∀ a, 0 ≤ lev a)
    (hhigh : ∀ a, w a < 1 → τ ≤ lev a) (hd : ∑ a, lev a ≤ d) :
    (Fintype.card α : ℝ) - d / τ ≤ ∑ a, w a := by
  have step (a : α) : 1 - w a ≤ lev a / τ := by
    by_cases h : w a < 1
    · exact (sub_le_self _ (hw a)).trans ((one_le_div hτ).mpr (hhigh a h))
    exact (sub_nonpos.mpr (le_of_not_gt h)).trans (div_nonneg (hl a) hτ.le)
  have ht := sum_le_sum (s := univ) fun a _ => step a
  rw [sum_sub_distrib, ← sum_div] at ht
  apply sub_le_comm.mp
  simpa using ht.trans (div_le_div_of_nonneg_right hd hτ.le)

variable (w : α → ℝ) (f g m : α → ℂ) {ε : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1)
    (hf : ∀ a, ‖f a‖ = 1) (hg : ∀ a, ‖g a‖ ≤ ε)
    (hpair : (∑ a, conj (g a) * m a) = ∑ a, (w a : ℂ) * conj (f a) * m a)
include hw hw1 hf hg hpair

/-- Only the output g of the kernel on f is needed, together with the
pairing identity on the candidate m. -/
theorem weighted_pairing (x : α → ℂ) (hx : ∀ a, ‖x a‖ ≤ 1) :
    (∑ a, w a * (conj (f a) * x a).re) - Fintype.card α * ε ≤
      (1 + ε) * ∑ a, ‖x a - m a‖ := by
  let t (a : α) := (w a : ℂ) * conj (f a) - conj (g a)
  have ht (a : α) : ‖t a‖ ≤ 1 + ε := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw a),
      RCLike.norm_conj, hf, mul_one, RCLike.norm_conj]
    exact add_le_add (hw1 a) (hg a)
  have hz : (∑ a, t a * m a) = 0 := by
    simp only [t, sub_mul, sum_sub_distrib, hpair, sub_self]
  have hid : (∑ a, t a * (x a - m a)) =
      (∑ a, (w a : ℂ) * (conj (f a) * x a)) - ∑ a, conj (g a) * x a := by
    simp only [mul_sub, sum_sub_distrib, hz, sub_zero]
    simp only [t, sub_mul, sum_sub_distrib, mul_assoc]
  have herr : (∑ a, conj (g a) * x a).re ≤ Fintype.card α * ε := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hsum : (∑ a, ‖conj (g a) * x a‖) ≤ ∑ _ : α, ε := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx a)).trans (hg a)
    simpa using hsum
  have hb : (∑ a, t a * (x a - m a)).re ≤ (1 + ε) * ∑ a, ‖x a - m a‖ := by
    rw [mul_sum]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht a) (norm_nonneg _)
  rw [hid, Complex.sub_re] at hb
  have hreal : (∑ a, (w a : ℂ) * (conj (f a) * x a)).re =
      ∑ a, w a * (conj (f a) * x a).re := by
    simp [Complex.re_sum, Complex.mul_re]
  rw [hreal] at hb
  exact (sub_le_sub_left herr _).trans hb

theorem distance :
    (∑ a, w a) - Fintype.card α * ε ≤ (1 + ε) * ∑ a, ‖f a - m a‖ := by
  have he (a : α) : conj (f a) * f a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
    simp
  simpa only [he, Complex.one_re, mul_one] using
    weighted_pairing w f g m hw hw1 hf hg hpair f (fun a => (hf a).le)

/-- The unit test f and the bounded input x may differ. -/
theorem pairing_cost (x : α → ℂ) (hx : ∀ a, ‖x a‖ ≤ 1)
    (lev : α → ℝ) {τ d : ℝ} (hτ : 0 < τ)
    (hl : ∀ a, 0 ≤ lev a) (hhigh : ∀ a, w a < 1 → τ ≤ lev a)
    (hd : ∑ a, lev a ≤ d) :
    (∑ a, (conj (f a) * x a).re) - d / τ - Fintype.card α * ε ≤
      (1 + ε) * ∑ a, ‖x a - m a‖ := by
  refine le_trans (sub_le_sub ?_ le_rfl) (weighted_pairing w f g m hw hw1 hf hg hpair x hx)
  apply sub_le_comm.mp
  rw [← sum_sub_distrib]
  have step (a : α) : (conj (f a) * x a).re - w a * (conj (f a) * x a).re ≤ 1 - w a := by
    have hr : (conj (f a) * x a).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, hf, one_mul]
      exact hx a
    have ht := mul_le_of_le_one_right (sub_nonneg.mpr (hw1 a)) hr
    rwa [sub_mul, one_mul] at ht
  refine (sum_le_sum fun a _ => step a).trans ?_
  rw [sum_sub_distrib]
  simpa using sub_le_comm.mp (weight_lower w lev hτ hw hl hhigh hd)

/-- Charge coordinates above a leverage threshold by the total leverage divided by that threshold. -/
theorem distance_of_leverage (lev : α → ℝ) {τ d : ℝ} (hτ : 0 < τ)
    (hl : ∀ a, 0 ≤ lev a) (hhigh : ∀ a, w a < 1 → τ ≤ lev a)
    (hd : ∑ a, lev a ≤ d) :
    Fintype.card α * (1 - ε) - d / τ ≤ (1 + ε) * ∑ a, ‖f a - m a‖ := by
  rw [mul_sub, mul_one, sub_right_comm]
  exact (sub_le_sub (weight_lower w lev hτ hw hl hhigh hd) le_rfl).trans
    (distance w f g m hw hw1 hf hg hpair)

end Leverage

/-! Clipping with a radius proportional to the local weight. -/
namespace WeightedClip
open Finset

noncomputable def clip (b x : ℝ) : ℝ := max (-b) (min b x)

theorem abs_clip_le (b y : ℝ) (hb : 0 ≤ b) : |clip b y| ≤ b :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hb) (min_le_left _ _)⟩

theorem pointwise (b x y : ℝ) :
    |x - clip b y| ≤ |x - y| + max (|x| - b) 0 := by
  have hp := le_max_left (|x| - b) 0
  have hz := le_max_right (|x| - b) 0
  have hx := le_abs_self x
  have hnx := neg_le_abs x
  have hy := le_abs_self (x - y)
  have hny := neg_le_abs (x - y)
  have hc := abs_nonneg (x - y)
  unfold clip
  apply abs_le.mpr
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply max_le
    · linarith
    · exact (min_le_right b y).trans (by linarith)
  · rw [sub_le_iff_le_add']
    rcases le_total b y with h | h
    · have he := le_max_right (-b) (min b y)
      rw [min_eq_left h] at he ⊢
      linarith
    · have he := le_max_right (-b) (min b y)
      rw [min_eq_right h] at he ⊢
      linarith

theorem excess_le (p τ x : ℝ) (hτ : 0 < τ) :
    p * max (|x| - p / τ) 0 ≤ τ / 4 * x ^ 2 := by
  rcases le_total (|x| - p / τ) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg (div_nonneg hτ.le (by norm_num)) (sq_nonneg _)
  rw [max_eq_left h]
  apply le_of_mul_le_mul_right _ hτ
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hτ.ne']
  have hs := sq_nonneg (τ * |x| - 2 * p)
  rw [sub_sq, mul_pow, sq_abs] at hs
  linarith only [hs]

variable {I : Type*} [Fintype I]

/-- Control weighted clipping error by the approximation cost and a quadratic penalty. -/
theorem weighted_error (p x y : I → ℝ) (τ : ℝ) (hp : ∀ i, 0 ≤ p i) (hτ : 0 < τ) :
    (∑ i, p i * |x i - clip (p i / τ) (y i)|) ≤
      (∑ i, p i * |x i - y i|) + τ / 4 * ∑ i, (x i) ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (pointwise (p i / τ) (x i) (y i)) (hp i)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (excess_le _ _ _ hτ)

/-- Estimate the energy left after clipping with weight-dependent thresholds. -/
theorem weighted_energy (p y : I → ℝ) (τ M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hτ : 0 < τ) (hM : ∀ i, p i ≤ M) :
    (∑ i, p i ^ 2 * |clip (p i / τ) (y i)| ^ 2) ≤
      M ^ 2 / τ ^ 2 * ∑ i, p i ^ 2 := by
  rw [mul_sum, ← div_pow]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  have h := (abs_clip_le _ (y i) (div_nonneg (hp i) hτ.le)).trans
    (div_le_div_of_nonneg_right (hM i) hτ.le)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (sq_nonneg _)

end WeightedClip

/-! A deterministic failure count using a uniform subset bound for signed projections. -/
namespace Majority
open Finset WeightedClip

variable {I X : Type*} [Fintype I] [Fintype X] {t s B E : ℝ}

/-- Use the subset of failed labels itself as a test set. -/
theorem failure_count (x y z e : I → ℝ) (s : ℝ)
    (hx : ∀ i, t ≤ x i) (hz : ∀ i, x i - y i - e i ≤ z i)
    (he : ∀ i, 0 ≤ e i) (hE : ∑ i, e i ≤ E)
    (hB : ∀ J : Finset I, ∑ i ∈ J, y i ≤ B) :
    (t - s) * ((univ.filter fun i => z i < s).card : ℝ) ≤ B + E := by
  let J := univ.filter fun i => z i < s
  have hs : ∑ i ∈ J, e i ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => he i)).trans hE
  calc
    _ = ∑ _i ∈ J, (t - s) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ J, (y i + e i) := by
      refine sum_le_sum fun i hi => ?_
      have hlt : z i < s := (mem_filter.mp hi).2
      linarith only [hx i, hz i, hlt]
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hB J) hs

noncomputable def proj (p σ u : X → ℝ) : ℝ := ∑ j, p j * (σ j * u j)

noncomputable def clipped (p v : X → ℝ) (τ : ℝ) (j : X) : ℝ := clip (p j / τ) (v j)

noncomputable def cost (p u v : X → ℝ) : ℝ := ∑ j, p j * |u j - v j|

noncomputable def excess (u : X → ℝ) (τ : ℝ) : ℝ := τ / 4 * ∑ j, u j ^ 2

theorem row_le (p σ u v : X → ℝ) (τ : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hσ : ∀ j, |σ j| ≤ 1) (hτ : 0 < τ) :
    proj p σ u - proj p σ (clipped p v τ) ≤ cost p u v + excess u τ := by
  refine le_trans ?_ (weighted_error p u v τ hp hτ)
  unfold proj clipped
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hp j)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hσ j)

/-- Each label may have its own weighting and clipping parameter. -/
theorem table_count (p σ u v : I → X → ℝ) (τ z : I → ℝ) (s : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hσ : ∀ i j, |σ i j| ≤ 1) (hτ : ∀ i, 0 < τ i)
    (hx : ∀ i, t ≤ proj (p i) (σ i) (u i))
    (hz : ∀ i, cost (p i) (u i) (v i) ≤ z i)
    (hE : ∑ i, excess (u i) (τ i) ≤ E)
    (hB : ∀ J : Finset I, ∑ i ∈ J, proj (p i) (σ i) (clipped (p i) (v i) (τ i)) ≤ B) :
    (t - s) * ((univ.filter fun i => z i < s).card : ℝ) ≤ B + E := by
  refine failure_count _ _ z (fun i => excess (u i) (τ i)) s hx ?_ ?_ hE hB
  · intro i
    exact sub_le_iff_le_add.mpr ((row_le (p i) (σ i) (u i) (v i) (τ i)
      (hp i) (hσ i) (hτ i)).trans (add_le_add (hz i) le_rfl))
  · intro i
    exact mul_nonneg (div_nonneg (hτ i).le (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)

end Majority

end GoldbachCircleToolkit.JointWidth
