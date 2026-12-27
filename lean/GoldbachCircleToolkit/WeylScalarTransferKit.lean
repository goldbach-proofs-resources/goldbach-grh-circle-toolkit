/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weyl pairing, twisted changes of variables and trace recovery for finite complex arrays.
Start with WeylScalar.pairing and ScalarExchange.exchange_error. Use ScalarRank.trace_le to recover a common diagonal. -/
namespace GoldbachCircleToolkit.WeylScalarTransfer

/-! Scalar Weyl operators for a unit-modulus bicharacter. No symmetry is assumed. -/
namespace WeylScalar
open Finset
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] (e : G → G → ℂ)
    (h₁ : ∀ a b x, e (a + b) x = e a x * e b x)
    (h₂ : ∀ a x y, e a (x + y) = e a x * e a y)
    (hu : ∀ a x, ‖e a x‖ = 1)

/-- Translate by s and modulate at t, with the phase evaluated at the original point. -/
noncomputable def W (s t : G) (f : G → ℂ) (x : G) : ℂ := e t x * f (x + s)

/-- Undo modulation at the translated point, then recover the original value. -/
noncomputable def Winv (s t : G) (f : G → ℂ) (x : G) : ℂ :=
  conj (e t (x - s)) * f (x - s)

include hu in
omit [AddCommGroup G] in
theorem unit_mul (a x : G) : e a x * conj (e a x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  simp

include hu in
theorem right_inverse (s t : G) (f : G → ℂ) : W e s t (Winv e s t f) = f := by
  funext x
  simp only [W, Winv, add_sub_cancel_right, ← mul_assoc, unit_mul e hu, one_mul]

include hu in
theorem left_inverse (s t : G) (f : G → ℂ) : Winv e s t (W e s t f) = f := by
  funext x
  simp only [W, Winv, sub_add_cancel, ← mul_assoc]
  rw [mul_comm (conj _), unit_mul e hu, one_mul]

include h₁ h₂ in
/-- Compose two shifts and record the scalar introduced by crossing a modulation. -/
theorem product (s t u v : G) (f : G → ℂ) (x : G) :
    W e s t (W e u v f) x = e v s * W e (s + u) (t + v) f x := by
  simp only [W, h₂ v x s, h₁, add_assoc]
  ac_rfl

include h₁ h₂ hu in
/-- Exchange two Weyl operators with the full commutator phase. -/
theorem commute_phase (s t u v : G) (f : G → ℂ) (x : G) :
    W e s t (W e u v f) x = e v s * conj (e t u) * W e u v (W e s t f) x := by
  rw [product e h₁ h₂, product e h₁ h₂, add_comm u s, add_comm v t,
    mul_assoc (e v s), ← mul_assoc (conj _), mul_comm (conj _), unit_mul e hu, one_mul]

include h₁ h₂ hu in
/-- The four-step commutator acts by a scalar even for nonsymmetric bicharacters. -/
theorem closed_loop (s t u v : G) (f : G → ℂ) (x : G) :
    W e s t (W e u v (Winv e s t (Winv e u v f))) x =
      e v s * conj (e t u) * f x := by
  rw [commute_phase e h₁ h₂ hu, right_inverse e hu, right_inverse e hu]

variable [Fintype G]

include hu in
/-- Translation and unit modulation preserve the total squared modulus. -/
theorem energy (s t : G) (f : G → ℂ) :
    ∑ x, ‖W e s t f x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  simp only [W, norm_mul, hu, one_mul]
  exact Equiv.sum_comp (Equiv.addRight s) (fun x => ‖f x‖ ^ 2)

include hu in
theorem l2_norm (s t : G) (f : G → ℂ) :
    Real.sqrt (∑ x, ‖W e s t f x‖ ^ 2) = Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
  rw [energy e hu]

include h₁ h₂ hu in
/-- Reduce a cross pairing to one relative shift with an explicit scalar phase. -/
theorem pairing (s t u v : G) (f g : G → ℂ) :
    (∑ x, W e s t f x * conj (W e u v g x)) =
      conj (e (t - v) u) * ∑ y, W e (s - u) (t - v) f y * conj (g y) := by
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight u)
    (fun y => conj (e (t - v) u) * (W e (s - u) (t - v) f y * conj (g y)))]
  refine sum_congr rfl fun x _ => ?_
  have hd : e t x * conj (e v x) = e (t - v) x := by
    rw [← sub_add_cancel t v, h₁, mul_assoc, unit_mul e hu, mul_one, add_sub_cancel_right]
  simp only [W, Equiv.coe_addRight, map_mul, h₂ (t - v) x u,
    show x + u + (s - u) = x + s by abel]
  calc
    _ = (e t x * conj (e v x)) * (f (x + s) * conj (g (x + u))) := by ac_rfl
    _ = (e (t - v) u * conj (e (t - v) u)) *
        (e (t - v) x * (f (x + s) * conj (g (x + u)))) := by
      rw [hd, unit_mul e hu, one_mul]
    _ = _ := by ac_rfl

end WeylScalar

/-! Scalar row exchange by reindexing. The weight displacement is charged explicitly. -/
namespace ScalarExchange
open Finset

variable {X : Type*} [Fintype X]

/-- The same test function is used on both rows. -/
theorem row_error (u w ψ : X → ℂ) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ‖(∑ x, u x * ψ x) - ∑ x, w x * ψ x‖ ≤ ∑ x, ‖u x - w x‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hψ x)

/-- Compare the original row with a permuted test and a constant scalar twist. -/
theorem exchange_error (σ : Equiv.Perm X) (w ψ : X → ℂ) (z : ℂ)
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ‖(∑ x, w x * ψ x) - z * ∑ x, w x * ψ (σ x)‖ ≤ ∑ x, ‖w (σ x) - z * w x‖ := by
  rw [← Equiv.sum_comp σ (fun x => w x * ψ x), mul_sum]
  simp only [← mul_assoc]
  exact row_error (fun x => w (σ x)) (fun x => z * w x) (fun x => ψ (σ x))
    (fun x => hψ (σ x))

/-- A unit twist does not change the size of the comparison sum. -/
theorem exchange_le (σ : Equiv.Perm X) (w ψ : X → ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hψ : ∀ x, ‖ψ x‖ ≤ 1) {A D : ℝ}
    (hs : ‖∑ x, w x * ψ (σ x)‖ ≤ A)
    (hd : ∑ x, ‖w (σ x) - z * w x‖ ≤ D) :
    ‖∑ x, w x * ψ x‖ ≤ A + D := by
  rw [add_comm]
  refine (norm_le_norm_sub_add (∑ x, w x * ψ x) (z * ∑ x, w x * ψ (σ x))).trans ?_
  refine add_le_add ((exchange_error σ w ψ z hψ).trans hd) ?_
  rw [norm_mul, hz, one_mul]
  exact hs

variable {G : Type*} [Fintype G] [AddGroup G] [Mul G]

theorem shift_error (a h : G) (w ψ : G → ℂ) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ‖(∑ v, w (a * (v + h)) * ψ (v + h)) - ∑ v, w (a * v) * ψ (v + h)‖ ≤
      ∑ v, ‖w (a * (v + h)) - w (a * v)‖ :=
  row_error (fun v => w (a * (v + h))) (fun v => w (a * v)) (fun v => ψ (v + h))
    (fun v => hψ (v + h))

theorem shift_twist_le (a h : G) (w ψ : G → ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hψ : ∀ x, ‖ψ x‖ ≤ 1) {A D : ℝ}
    (hs : ‖∑ v, w (a * v) * ψ (v + h)‖ ≤ A)
    (hd : ∑ v, ‖w (a * (v + h)) - z * w (a * v)‖ ≤ D) :
    ‖∑ v, w (a * v) * ψ v‖ ≤ A + D :=
  exchange_le (Equiv.addRight h) (fun v => w (a * v)) ψ z hz hψ hs hd

theorem shift_le (a h : G) (w ψ : G → ℂ) (hψ : ∀ x, ‖ψ x‖ ≤ 1) {A D : ℝ}
    (hs : ‖∑ v, w (a * v) * ψ (v + h)‖ ≤ A)
    (hd : ∑ v, ‖w (a * (v + h)) - w (a * v)‖ ≤ D) :
    ‖∑ v, w (a * v) * ψ v‖ ≤ A + D :=
  shift_twist_le a h w ψ 1 norm_one hψ hs (by simpa only [one_mul] using hd)

end ScalarExchange

/-! Trace against an approximate left annihilator of a constant-diagonal matrix. -/
namespace ScalarRank
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
    (M P : I → I → ℂ) (R t : ℂ)
    (diag : ∀ i, M i i = R) (cap : ∀ i j, ‖P i j‖ ≤ 1) (tr : ∑ i, P i i = t)

include diag cap in
theorem row_le (i : I) :
    ‖P i i * R‖ ≤ ‖∑ j, P i j * M j i‖ + ∑ j with j ≠ i, ‖M j i‖ := by
  have split : (∑ j, P i j * M j i) =
      P i i * R + ∑ j with j ≠ i, P i j * M j i := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => j = i)]
    have hf : univ.filter (fun j => j = i) = {i} := by ext; simp
    rw [hf, sum_singleton, diag]
  have hid : P i i * R = (∑ j, P i j * M j i) - ∑ j with j ≠ i, P i j * M j i := by
    rw [split, add_sub_cancel_right]
  rw [hid]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cap i j)

include diag cap tr in
/-- Charge a constant diagonal against the trace, allowing a residual product diagonal. -/
theorem trace_le :
    ‖t‖ * ‖R‖ ≤ (∑ i, ‖∑ j, P i j * M j i‖) + ∑ i, ∑ j with j ≠ i, ‖M j i‖ := by
  rw [← norm_mul, ← tr, sum_mul, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => row_le M P R diag cap i)

include diag cap tr in
/-- Vanishing on the diagonal of the product already suffices. -/
theorem trace_le_of_diag_zero (hz : ∀ i, ∑ j, P i j * M j i = 0) :
    ‖t‖ * ‖R‖ ≤ ∑ i, ∑ j with j ≠ i, ‖M j i‖ := by
  simpa only [hz, norm_zero, sum_const_zero, zero_add] using trace_le M P R t diag cap tr

include diag cap tr in
theorem trace_le_of_mul_zero (hz : ∀ i k, ∑ j, P i j * M j k = 0) :
    ‖t‖ * ‖R‖ ≤ ∑ i, ∑ j with j ≠ i, ‖M j i‖ :=
  trace_le_of_diag_zero M P R t diag cap tr (fun i => hz i i)

end ScalarRank

/-! Reciprocal mass and weighted energy for a finite complex pairing. -/
namespace ScalarBudget
open Finset

variable {X : Type*} [Fintype X]

/-- The reciprocal sum uses the actual positive weight on every index. -/
theorem weighted_sq (f : X → ℝ) (W T : X → ℂ) {B M : ℝ}
    (hf : ∀ x, 0 < f x) (hW : ∀ x, ‖W x‖ ≤ 1)
    (hB : ∑ x, 1 / f x ≤ B) (hM : ∑ x, f x * ‖T x‖ ^ 2 ≤ M) :
    ‖∑ x, W x * T x‖ ^ 2 ≤ B * M := by
  let a (x : X) := (Real.sqrt (f x))⁻¹
  let b (x : X) := Real.sqrt (f x) * ‖T x‖
  have hpair : ‖∑ x, W x * T x‖ ≤ ∑ x, a x * b x := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    unfold a b
    rw [inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hf x)).ne', norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW x)
  have ha : ∑ x, a x ^ 2 ≤ B := by
    simpa only [a, inv_pow, Real.sq_sqrt (hf _).le, one_div] using hB
  have hb : ∑ x, b x ^ 2 ≤ M := by
    simpa only [b, mul_pow, Real.sq_sqrt (hf _).le] using hM
  exact (pow_le_pow_left₀ (norm_nonneg _) hpair 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ a b).trans
      (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
        ((sum_nonneg fun _ _ => sq_nonneg _).trans ha)))

/-- A majorant may pay for the energy while the reciprocal budget stays with f. -/
theorem majorant_sq (f g : X → ℝ) (W T : X → ℂ) {B M : ℝ}
    (hf : ∀ x, 0 < f x) (hfg : ∀ x, f x ≤ g x) (hW : ∀ x, ‖W x‖ ≤ 1)
    (hB : ∑ x, 1 / f x ≤ B) (hM : ∑ x, g x * ‖T x‖ ^ 2 ≤ M) :
    ‖∑ x, W x * T x‖ ^ 2 ≤ B * M :=
  weighted_sq f W T hf hW hB
    ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hfg x) (sq_nonneg _)).trans hM)

end ScalarBudget

/-! Localize the reciprocal moment to the actual support, including the empty case. -/
namespace ScalarSupport
open Finset

variable {X : Type*} {p q A M : ℝ}

/-- Hölder against the constant one, with no condition outside s. -/
private theorem support_moment (s : Finset X) (h : X → ℝ)
    (hpq : Real.HolderConjugate p q) (hh : ∀ x ∈ s, 0 ≤ h x) :
    ∑ x ∈ s, h x ≤ (s.card : ℝ) ^ (1 / q) * (∑ x ∈ s, h x ^ p) ^ (1 / p) := by
  simpa using Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun _ => (1 : ℝ))
    (g := h) hpq.symm (fun _ _ => zero_le_one) hh

theorem support_sq (s : Finset X) (h : X → ℝ)
    (hpq : Real.HolderConjugate p q) (hh : ∀ x ∈ s, 0 ≤ h x)
    (hM : 0 ≤ M) (ha : A ^ 2 ≤ M * ∑ x ∈ s, h x) :
    A ^ 2 ≤ M * ((s.card : ℝ) ^ (1 / q) * (∑ x ∈ s, h x ^ p) ^ (1 / p)) :=
  ha.trans (mul_le_mul_of_nonneg_left (support_moment s h hpq hh) hM)

/-- Use reciprocal weights only at the active centers. -/
theorem weighted_sq (s : Finset X) (f : X → ℝ) (W T : X → ℂ)
    (hpq : Real.HolderConjugate p q) (hf : ∀ x ∈ s, 0 < f x)
    (hW : ∀ x ∈ s, ‖W x‖ ≤ 1) (hM : ∑ x ∈ s, f x * ‖T x‖ ^ 2 ≤ M) :
    ‖∑ x ∈ s, W x * T x‖ ^ 2 ≤
      (s.card : ℝ) ^ (1 / q) * (∑ x ∈ s, (1 / f x) ^ p) ^ (1 / p) * M := by
  have hb := support_moment s (fun x => 1 / f x) hpq
    (fun x hx => (one_div_pos.mpr (hf x hx)).le)
  rw [← sum_coe_sort (f := fun x => W x * T x)]
  refine ScalarBudget.weighted_sq (fun x : s => f x) (fun x => W x) (fun x => T x)
    (fun x => hf x x.property) (fun x => hW x x.property) ?_ ?_
  · rwa [sum_coe_sort (f := fun x => 1 / f x)]
  · rwa [sum_coe_sort (f := fun x => f x * ‖T x‖ ^ 2)]

end ScalarSupport

/-! Finite real inequalities for the common-input phase bounds.
The edge index includes both endpoints. Matrix transport, spectral estimates
and bounds on the mass of each representation are inputs to these lemmas. -/
namespace PhaseCapacity
open Finset

variable {E : Type*} [Fintype E] {m a b r q : E → ℝ}
    {u v x y τ δ : ℝ}

/-- Weighted pairing bounded by a sum of squared overlaps divided by endpoint
lengths. The local inequality also applies when either length is zero. -/
theorem pairing_sq (hm : ∀ e, 0 ≤ m e) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hq : ∀ e, 0 ≤ q e) (hloc : ∀ e, r e ^ 2 ≤ (a e * b e) * q e)
    (hA : ∑ e, m e * a e ^ 2 ≤ 1) (hB : ∑ e, m e * b e ^ 2 ≤ 1) :
    (∑ e, m e * r e) ^ 2 ≤ ∑ e, m e * q e := by
  have hab : ∑ e, m e * (a e * b e) ≤ 1 := by
    calc
      _ ≤ ∑ e, (m e * a e ^ 2 + m e * b e ^ 2) / 2 := by
        refine sum_le_sum fun e _ => ?_
        nlinarith only [mul_nonneg (hm e) (sq_nonneg (a e - b e))]
      _ ≤ _ := by
        simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
        linarith only [hA, hB]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun e => m e * (a e * b e)) (g := fun e => m e * q e)
    (fun e _ => mul_nonneg (hm e) (mul_nonneg (ha e) (hb e)))
    (fun e _ => mul_nonneg (hm e) (hq e)) (fun e _ => ?_)).trans ?_
  · rw [mul_pow, mul_mul_mul_comm (m e) (a e * b e), ← sq]
    exact mul_le_mul_of_nonneg_left (hloc e) (sq_nonneg _)
  · exact mul_le_of_le_one_left (sum_nonneg fun e _ => mul_nonneg (hm e) (hq e)) hab

/-- Scalar and traceless components can have unequal endpoint lengths.
For a d-dimensional fiber use δ = 1/d. -/
theorem two_components (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hu : u ^ 2 ≤ δ) (hv : v ^ 2 ≤ δ)
    (hx : u ^ 2 + x ^ 2 ≤ 1) (hy : v ^ 2 + y ^ 2 ≤ 1) :
    u * v + τ * (x * y) ≤ δ + (1 - δ) * τ := by
  have hp : x * y ≤ 1 - (u ^ 2 + v ^ 2) / 2 := by
    nlinarith only [hx, hy, sq_nonneg (x - y)]
  have hd : (u ^ 2 + v ^ 2) / 2 ≤ δ := by linarith only [hu, hv]
  nlinarith only [sq_nonneg (u - v), mul_le_mul_of_nonneg_left hp hτ,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hτ')]

/-- Combined form with the scalar/traceless pairing estimate as input. -/
theorem response_sq (hm : ∀ e, 0 ≤ m e) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hq : ∀ e, 0 ≤ q e) (hloc : ∀ e, r e ^ 2 ≤ (a e * b e) * q e)
    (hA : ∑ e, m e * a e ^ 2 ≤ 1) (hB : ∑ e, m e * b e ^ 2 ≤ 1)
    (hpair : ∑ e, m e * q e ≤ u * v + τ * (x * y))
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hu : u ^ 2 ≤ δ) (hv : v ^ 2 ≤ δ)
    (hx : u ^ 2 + x ^ 2 ≤ 1) (hy : v ^ 2 + y ^ 2 ≤ 1) :
    (∑ e, m e * r e) ^ 2 ≤ δ + (1 - δ) * τ :=
  (pairing_sq hm ha hb hq hloc hA hB).trans
    (hpair.trans (two_components hτ hτ' hu hv hx hy))

variable {I : Type*} [Fintype I] {z price cap f g n dim : I → ℝ} {t d D : ℝ}

/-- Pay a common threshold and charge only the excess on the expensive modes. -/
theorem capacity_cut (hz : ∀ i, 0 ≤ z i) (hcap : ∀ i, z i ≤ cap i)
    (hmass : ∑ i, z i ≤ 1) (ht : 0 ≤ t) :
    ∑ i, price i * z i ≤ t + ∑ i ∈ univ.filter (fun i => t < price i),
        (price i - t) * cap i := by
  rw [sum_filter]
  calc
    _ ≤ ∑ i, (t * z i + if t < price i then (price i - t) * cap i else 0) := by
      refine sum_le_sum fun i _ => ?_
      split
      · next h =>
          nlinarith only [mul_le_mul_of_nonneg_left (hcap i) (sub_nonneg.mpr h.le)]
      · next h =>
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hz i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add_left (mul_le_of_le_one_right ht hmass) _

/-- Each side is separately bounded in weighted energy. No common choice of
singular vectors is required for the price estimate. -/
theorem two_sided_cut (hprice : ∀ i, 0 ≤ price i)
    (hf : ∑ i, f i ^ 2 ≤ 1) (hg : ∑ i, g i ^ 2 ≤ 1)
    (hfc : ∀ i, f i ^ 2 ≤ cap i) (hgc : ∀ i, g i ^ 2 ≤ cap i)
    (ht : 0 ≤ t) :
    ∑ i, price i * (f i * g i) ≤ t + ∑ i ∈ univ.filter (fun i => t < price i),
        (price i - t) * cap i := by
  let mass (i : I) := (f i ^ 2 + g i ^ 2) / 2
  have hz (i : I) : 0 ≤ mass i :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two
  have hc (i : I) : mass i ≤ cap i := by
    unfold mass
    linarith only [hfc i, hgc i]
  have hm : ∑ i, mass i ≤ 1 := by
    unfold mass
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    linarith only [hf, hg]
  refine le_trans ?_ (capacity_cut hz hc hm ht)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hprice i)
  unfold mass
  nlinarith only [sq_nonneg (f i - g i)]

/-- Dimension form. Each isotypic space has dimension dim i and its
irreducible constituent has dimension n i. -/
theorem low_dim_cut (hn : ∀ i, 0 < n i) (hD : 0 < D)
    (hf : ∑ i, f i ^ 2 ≤ 1) (hg : ∑ i, g i ^ 2 ≤ 1)
    (hfc : ∀ i, f i ^ 2 ≤ dim i / d) (hgc : ∀ i, g i ^ 2 ≤ dim i / d) :
    ∑ i, (1 / n i) * (f i * g i) ≤
        1 / D + (1 / d) * ∑ i ∈ univ.filter (fun i => n i < D),
          dim i * (1 / n i - 1 / D) := by
  have h := two_sided_cut (price := fun i => 1 / n i)
    (fun i => (one_div_pos.mpr (hn i)).le) hf hg hfc hgc (one_div_pos.mpr hD).le
  simp only [one_div_lt_one_div hD (hn _)] at h
  refine h.trans_eq ?_
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

end PhaseCapacity

/-! Column Gram identities for finite complex arrays. The two row spaces may differ. -/
namespace Gram
open Finset
open scoped ComplexConjugate

variable {J K X Y : Type*} [Fintype J] [Fintype K] [Fintype X] [Fintype Y]

/-- Column kernel, linear in its first column. -/
private def gram (A : J → X → ℂ) (x y : X) : ℂ :=
  ∑ j, A j x * conj (A j y)

private theorem polarized (A : J → X → ℂ) (f g : X → ℂ) :
    (∑ j, (∑ x, A j x * f x) * conj (∑ y, A j y * g y)) =
      ∑ x, ∑ y, gram A x y * (f x * conj (g y)) := by
  conv_rhs => rw [sum_comm]
  simp only [gram, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

end Gram

/-! Keep the complex phases of the model kernel and charge only entrywise errors. -/
namespace PhaseGram
open Finset
open scoped ComplexConjugate

variable {I V : Type*} [Fintype I] [Fintype V]
    (f : I → V → ℂ) (c : I → ℂ) (K : I → I → ℂ) (err : I → I → ℝ)
    (h : ∀ i j, ‖(∑ v, f i v * conj (f j v)) - K i j‖ ≤ err i j)
include h

/-- No Hermitian or positivity hypothesis on the model kernel is needed. -/
theorem energy_error :
    ‖((∑ v, ‖∑ i, c i * f i v‖ ^ 2 : ℝ) : ℂ) -
      ∑ i, ∑ j, c i * conj (c j) * K i j‖ ≤
      ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * err i j := by
  have hid := Gram.polarized (fun v i => f i v) c c
  simp only [mul_comm (f _ _) (c _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum] at hid
  rw [hid, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_comm (Gram.gram _ i j), ← mul_sub, norm_mul, norm_mul,
    RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pair the whole signed combination with the same input before applying Cauchy–Schwarz. -/
theorem common_input_sq (w : V → ℂ) :
    ‖∑ i, c i * ∑ v, w v * f i v‖ ^ 2 ≤
      (∑ v, ‖w v‖ ^ 2) * ((∑ i, ∑ j, c i * conj (c j) * K i j).re +
        ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * err i j) := by
  have hr := (Complex.re_le_norm _).trans (energy_error f c K err h)
  rw [Complex.sub_re, Complex.ofReal_re, sub_le_iff_le_add', ] at hr
  have hid : (∑ i, c i * ∑ v, w v * f i v) = ∑ v, w v * ∑ i, c i * f i v := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  rw [hid]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun v => ‖w v‖)
    (fun v => ‖∑ i, c i * f i v‖)).trans
    (mul_le_mul_of_nonneg_left hr (sum_nonneg fun _ _ => sq_nonneg _))

end PhaseGram

/-! Lift an entrywise model on overlaps to a sum of local quadratic forms.
The model is per center, while the errors already bound the entire overlaps. -/
namespace ScalarLift
open Finset
open scoped ComplexConjugate

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

/-- Exchange the center and row sums without dropping phases or diagonal terms. -/
theorem overlap_sum (S : I → Finset X) (A : I → I → ℂ) :
    (∑ x, ∑ i with x ∈ S i, ∑ j with x ∈ S j, A i j) =
      ∑ i, ∑ j, ((S i ∩ S j).card : ℂ) * A i j := by
  have localSum (x : X) : (∑ i with x ∈ S i, ∑ j with x ∈ S j, A i j) =
      ∑ i, ∑ j, if x ∈ S i ∩ S j then A i j else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ S i <;> simp [hi, sum_filter]
  simp_rw [localSum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- An empty overlap contributes zero to the model without requiring division. -/
theorem energy_error (S : I → Finset X) (ψ : I → X → ℂ) (c : I → ℂ)
    (M : I → I → ℂ) (err : I → I → ℝ)
    (h : ∀ i j, ‖(∑ x ∈ S i ∩ S j, ψ i x * conj (ψ j x)) -
      ((S i ∩ S j).card : ℂ) * M i j‖ ≤ err i j) :
    ‖((∑ x, ‖∑ i with x ∈ S i, c i * ψ i x‖ ^ 2 : ℝ) : ℂ) -
      ∑ x, ∑ i with x ∈ S i, ∑ j with x ∈ S j, c i * conj (c j) * M i j‖ ≤
      ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * err i j := by
  let f (i : I) (x : X) := if x ∈ S i then ψ i x else 0
  have hf (i j : I) : (∑ x, f i x * conj (f j x)) =
      ∑ x ∈ S i ∩ S j, ψ i x * conj (ψ j x) := by
    conv_rhs => rw [← univ_inter (S i ∩ S j), ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [f, hi, hj]
  have hc (x : X) : (∑ i with x ∈ S i, c i * ψ i x) = ∑ i, c i * f i x := by
    simp only [sum_filter, f, mul_ite, mul_zero]
  have hm (i j : I) : ((S i ∩ S j).card : ℂ) * (c i * conj (c j) * M i j) =
      c i * conj (c j) * (((S i ∩ S j).card : ℂ) * M i j) := by ac_rfl
  rw [overlap_sum S (fun i j => c i * conj (c j) * M i j)]
  simp_rw [hc, hm]
  refine PhaseGram.energy_error f c
    (fun i j => ((S i ∩ S j).card : ℂ) * M i j) err fun i j => ?_
  rw [hf]
  exact h i j

end ScalarLift

end GoldbachCircleToolkit.WeylScalarTransfer
