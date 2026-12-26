/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average Bessel bounds from one-sided synthesis comparisons at the analysis coefficients. A square-summable error pairs with the fourth moments of the test vectors. -/
namespace GoldbachCircleToolkit.GramComparison

/-! Schur synthesis and Bessel analysis on finite sections of complex Gram matrices. -/
namespace Schur
open Finset
open scoped InnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Finset I} {f : I → E} {B : ℝ}

/-- Use an absolute Gram row bound for complex synthesis. -/
theorem synthesis (h : ∀ i ∈ s, (∑ j ∈ s, ‖⟪f i, f j⟫_ℂ‖) ≤ B) (c : I → ℂ) :
    ‖∑ i ∈ s, c i • f i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  let M (i j : I) := ‖⟪f i, f j⟫_ℂ‖ * ‖c i‖ ^ 2
  have pair (i j : I) :
      2 * (⟪c i • f i, c j • f j⟫_ℂ).re ≤ M i j + M j i := by
    refine le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two) ?_
    unfold M
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
      norm_inner_symm (𝕜 := ℂ) (f j) (f i)]
    linarith only [mul_nonneg (norm_nonneg ⟪f i, f j⟫_ℂ) (sq_nonneg (‖c i‖ - ‖c j‖))]
  have hr : (∑ i ∈ s, ∑ j ∈ s, M i j) ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold M
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have ht := sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ => pair i j
  simp only [← mul_sum, sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => M j i)] at ht
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪_, _⟫_ℂ).re ≤ _
  rw [sum_inner]
  simp only [inner_sum, Complex.re_sum]
  linarith only [ht, hr]

/-- The synthesis bound is needed only at the analysis coefficients of the test vector. -/
theorem bessel_at {x : E} (hB : 0 ≤ B)
    (h : ‖∑ i ∈ s, ⟪f i, x⟫_ℂ • f i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖⟪f i, x⟫_ℂ‖ ^ 2) :
    (∑ i ∈ s, ‖⟪f i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  let c := fun i => ⟪f i, x⟫_ℂ
  let A := ∑ i ∈ s, ‖c i‖ ^ 2
  let v := ∑ i ∈ s, c i • f i
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have he : (⟪v, x⟫_ℂ).re = A := by
    simp only [v, A, c, sum_inner, Complex.re_sum, inner_smul_left]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : A ≤ ‖v‖ * ‖x‖ :=
    he.ge.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hs := pow_le_pow_left₀ ha hle 2
  rw [mul_pow] at hs
  have hsq : A ^ 2 ≤ B * A * ‖x‖ ^ 2 :=
    hs.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  change A ≤ _
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hB (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsq]

/-- Use the same row bound to control analysis coefficients. -/
theorem bessel (hB : 0 ≤ B) (h : ∀ i ∈ s, (∑ j ∈ s, ‖⟪f i, f j⟫_ℂ‖) ≤ B) (x : E) :
    (∑ i ∈ s, ‖⟪f i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  exact bessel_at hB (synthesis h (fun i => ⟪f i, x⟫_ℂ))

end Schur

/-! Average Bessel estimates from a comparison of synthesis energies.
Only the main family needs a uniform Schur bound. -/
section Main
open Finset
open scoped InnerProductSpace
variable {I X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {s : Finset I} {B : ℝ}

variable {t : Finset X} {f : X → I → E} {g : X → I → F} {u : X → E} {err : X → ℝ}

private theorem average_bound (a : Finset X) (b : ℝ) (e r : X → ℝ) :
    (∑ x ∈ a, (b + e x) * r x ^ 2) ≤ b * (∑ x ∈ a, r x ^ 2) +
      Real.sqrt (∑ x ∈ a, e x ^ 2) * Real.sqrt (∑ x ∈ a, r x ^ 4) := by
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  have h := Real.sum_mul_le_sqrt_mul_sqrt a e (fun x => r x ^ 2)
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 from rfl] at h
  exact add_le_add le_rfl h

/-- A one-sided comparison at just one coefficient vector per fibre suffices. -/
theorem bessel_of_comparison (hB : 0 ≤ B) (he : ∀ x ∈ t, 0 ≤ err x)
    (hrow : ∀ x ∈ t, ∀ i ∈ s, (∑ j ∈ s, ‖⟪g x i, g x j⟫_ℂ‖) ≤ B)
    (hcmp : ∀ x ∈ t,
      ‖∑ i ∈ s, ⟪f x i, u x⟫_ℂ • f x i‖ ^ 2 ≤
        ‖∑ i ∈ s, ⟪f x i, u x⟫_ℂ • g x i‖ ^ 2 +
        err x * ∑ i ∈ s, ‖⟪f x i, u x⟫_ℂ‖ ^ 2) :
    (∑ x ∈ t, ∑ i ∈ s, ‖⟪f x i, u x⟫_ℂ‖ ^ 2) ≤
      B * (∑ x ∈ t, ‖u x‖ ^ 2) +
      Real.sqrt (∑ x ∈ t, err x ^ 2) * Real.sqrt (∑ x ∈ t, ‖u x‖ ^ 4) := by
  calc
    _ ≤ ∑ x ∈ t, (B + err x) * ‖u x‖ ^ 2 := by
      refine sum_le_sum fun x hx => Schur.bessel_at (add_nonneg hB (he x hx)) ?_
      rw [add_mul]
      exact (hcmp x hx).trans (add_le_add
        (Schur.synthesis (hrow x hx) (fun i => ⟪f x i, u x⟫_ℂ)) le_rfl)
    _ ≤ _ := average_bound t B err (fun x => ‖u x‖)

/-- A fibre-dependent row bound, with its excess charged in mean square. -/
theorem bessel (hB : 0 ≤ B) (he : ∀ x ∈ t, 0 ≤ err x)
    (hrow : ∀ x ∈ t, ∀ i ∈ s, (∑ j ∈ s, ‖⟪f x i, f x j⟫_ℂ‖) ≤ B + err x)
    (u : X → E) :
    (∑ x ∈ t, ∑ i ∈ s, ‖⟪f x i, u x⟫_ℂ‖ ^ 2) ≤
      B * (∑ x ∈ t, ‖u x‖ ^ 2) +
      Real.sqrt (∑ x ∈ t, err x ^ 2) * Real.sqrt (∑ x ∈ t, ‖u x‖ ^ 4) := by
  calc
    _ ≤ ∑ x ∈ t, (B + err x) * ‖u x‖ ^ 2 := by
      exact sum_le_sum fun x hx =>
        Schur.bessel (add_nonneg hB (he x hx)) (hrow x hx) (u x)
    _ ≤ _ := average_bound t B err (fun x => ‖u x‖)

end Main

/-! Transfer of a diagonal bound and uniform off-diagonal errors to a complex blend. -/
namespace Blend
open Finset
open scoped ComplexConjugate
variable {V X : Type*} [Fintype V] [Fintype X]

theorem gram_expansion (a : V → ℂ) (F : V → X → ℂ) :
    (∑ x, ‖∑ v, a v * F v x‖ ^ 2) =
      ∑ v, ∑ w, (conj (a v) * a w * ∑ x, conj (F v x) * F w x).re := by
  have h (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  conv_rhs => rw [sum_comm]
  simp only [h, map_sum, map_mul, sum_mul, mul_sum, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm]

/-- Combine a diagonal energy bound and uniform off-diagonal correlations for a diffuse blend. -/
theorem decorrelate {a : V → ℂ} {F : V → X → ℂ} {p : V → ℝ} {η D E : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1) (hη : ∀ v, p v ≤ η)
    (ha : ∀ v, ‖a v‖ ≤ p v) (_hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ v, ∑ x, ‖F v x‖ ^ 2 ≤ D)
    (he : ∀ v w, v ≠ w → ‖∑ x, conj (F v x) * F w x‖ ≤ E) :
    ∑ x, ‖∑ v, a v * F v x‖ ^ 2 ≤ η * D + E := by
  classical
  rw [gram_expansion]
  calc
    _ ≤ ∑ v, p v * (η * D + E) := by
      refine sum_le_sum fun v _ => ?_
      calc
        _ ≤ ∑ w, p v * ((if w = v then η * D else 0) + p w * E) := by
          refine sum_le_sum fun w _ => (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
          refine mul_le_mul (ha v) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hp v)
          by_cases hw : w = v
          · subst w
            rw [ite_eq_left rfl]
            refine le_add_of_le_of_nonneg ?_ (mul_nonneg (hp v) hE)
            refine mul_le_mul ((ha v).trans (hη v)) ?_ (norm_nonneg _) ((hp v).trans (hη v))
            refine (norm_sum_le _ _).trans (le_trans ?_ (hd v))
            exact sum_le_sum fun x _ => by rw [norm_mul, Complex.norm_conj, sq]
          · rw [ite_eq_right hw, zero_add]
            exact mul_le_mul (ha w) (he v w (Ne.symm hw)) (norm_nonneg _) (hp w)
        _ = _ := by rw [← mul_sum, sum_add_distrib, ← sum_mul, hs]; simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

end Blend

/-! Second moments for a shared sample whose covariance is supported on bad pairs.
The covariance bound suffices without a separate normalization of the sample weights. -/
namespace Sample
open Finset
variable {I S : Type*} (A : Finset I) (B : Finset S) (w : S → ℝ) (r : S → I → ℝ)
    (Bad : I → I → Prop) [DecidableRel Bad] {C δ : ℝ}

theorem expand (a : I → ℝ) :
    (∑ s ∈ B, w s * (∑ i ∈ A, a i * (r s i - 1)) ^ 2) =
      ∑ i ∈ A, ∑ j ∈ A, (a i * a j) *
        ∑ s ∈ B, w s * (r s i - 1) * (r s j - 1) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := B)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring

/-- Bound sampling fluctuations supported on exceptional pairs. -/
theorem covariance (a : I → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ A, |∑ s ∈ B, w s * (r s i - 1) * (r s j - 1)| ≤
      if Bad i j then C else 0) :
    (∑ s ∈ B, w s * (∑ i ∈ A, a i * (r s i - 1)) ^ 2) ≤
      C * ∑ i ∈ A, |a i| * ∑ j ∈ A, if Bad i j then |a j| else 0 := by
  rw [expand]
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  refine (le_abs_self _).trans ?_
  rw [← mul_sum, abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  split <;> exact le_of_eq (by ring)

theorem symmetric_bound (p x : I → ℝ) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hs : ∀ i ∈ A, ∀ j ∈ A, Bad i j ↔ Bad j i)
    (hd : ∀ i ∈ A, (∑ j ∈ A, if Bad i j then p j else 0) ≤ δ) :
    (∑ i ∈ A, |p i * x i| * ∑ j ∈ A, if Bad i j then |p j * x j| else 0) ≤
      δ * ∑ i ∈ A, p i * x i ^ 2 := by
  let M (i j : I) := p i * x i ^ 2 * (if Bad i j then p j else 0)
  have pair (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) :
      2 * (|p i * x i| * (if Bad i j then |p j * x j| else 0)) ≤ M i j + M j i := by
    unfold M
    simp only [← hs i hi j hj, abs_mul, abs_of_nonneg (hp i hi), abs_of_nonneg (hp j hj)]
    split
    · have hh := mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (sq_nonneg (|x i| - |x j|))
      rw [sub_sq, sq_abs, sq_abs] at hh
      linarith only [hh]
    · simp
  have hr : (∑ i ∈ A, ∑ j ∈ A, M i j) ≤ δ * ∑ i ∈ A, p i * x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold M
    rw [← mul_sum, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hd i hi) (mul_nonneg (hp i hi) (sq_nonneg _))
  have ht := sum_le_sum fun i hi => sum_le_sum (pair i hi)
  simp only [← mul_sum, sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => M j i)] at ht
  linarith only [ht, hr]

/-- Pay once for the maximum exceptional neighborhood mass. -/
theorem weighted (p x : I → ℝ) (hp : ∀ i ∈ A, 0 ≤ p i) (hC : 0 ≤ C)
    (h : ∀ i ∈ A, ∀ j ∈ A, |∑ s ∈ B, w s * (r s i - 1) * (r s j - 1)| ≤
      if Bad i j then C else 0)
    (hs : ∀ i ∈ A, ∀ j ∈ A, Bad i j ↔ Bad j i)
    (hd : ∀ i ∈ A, (∑ j ∈ A, if Bad i j then p j else 0) ≤ δ) :
    (∑ s ∈ B, w s * (∑ i ∈ A, p i * x i * (r s i - 1)) ^ 2) ≤
      C * δ * ∑ i ∈ A, p i * x i ^ 2 := by
  rw [mul_assoc C]
  exact (covariance A B w r Bad (fun i => p i * x i) h).trans
    (mul_le_mul_of_nonneg_left (symmetric_bound A Bad p x hp hs hd) hC)

end Sample

/-! Threshold mass and two readings of the same row, with diagonal loss. -/
namespace Coherence
open Finset

variable {I J : Type*} (s : Finset I) (w x : I → ℝ) {K τ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hτ : 0 ≤ τ)
    (hx : ∀ i ∈ s, |x i| ≤ K)
    (hm : τ * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * x i)

include hw hτ hx hm in
theorem mass :
    τ * (∑ i ∈ s, w i) ≤ 2 * K * ∑ i ∈ s with τ / 2 ≤ x i, w i := by
  have h : (∑ i ∈ s, w i * x i) ≤
      τ / 2 * (∑ i ∈ s, w i) + K * ∑ i ∈ s with τ / 2 ≤ x i, w i := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rcases le_or_gt (τ / 2) (x i) with he | he
    · rw [ite_eq_left he, mul_comm (w i)]
      exact le_add_of_nonneg_of_le (mul_nonneg (by linarith only [hτ]) (hw i hi))
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hx i hi)) (hw i hi))
    · rw [ite_eq_right (not_le.mpr he), mul_zero, add_zero, mul_comm (w i)]
      exact mul_le_mul_of_nonneg_right he.le (hw i hi)
  linarith only [h, hm]

theorem expand :
    (∑ i ∈ s, w i * x i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, w i * x i * (w j * x j) := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

include hw hτ hm in
theorem pair :
    τ ^ 2 * (∑ i ∈ s, w i) ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, w i * x i * (w j * x j) := by
  rw [← expand, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hτ (sum_nonneg hw)) hm 2

include hx in
theorem remove [DecidableEq I] :
    (∑ i ∈ s, w i * x i) ^ 2 - K ^ 2 * (∑ i ∈ s, w i ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, w i * x i * (w j * x j) := by
  rw [expand, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [sum_erase_eq_sub hi]
  apply sub_le_sub le_rfl
  have h := pow_le_pow_left₀ (abs_nonneg _) (hx i hi) 2
  rw [sq_abs] at h
  rw [← sq, mul_pow, mul_comm (K ^ 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

include hw hτ hx hm in
/-- Pay an explicit diagonal penalty when two readings must be distinct. -/
theorem distinct [DecidableEq I] :
    τ ^ 2 * (∑ i ∈ s, w i) ^ 2 - K ^ 2 * (∑ i ∈ s, w i ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, w i * x i * (w j * x j) := by
  refine le_trans (sub_le_sub ?_ le_rfl) (remove s w x hx)
  rw [expand]
  exact pair s w x hw hτ hm

/-- The mean hypothesis may hold only after averaging over rows. -/
theorem rows [DecidableEq J] (t : Finset J) (v : J → ℝ) (b : I → J → ℝ)
    (hW : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (ht : 0 ≤ τ) (hb : ∀ i ∈ s, ∀ j ∈ t, |b i j| ≤ K)
    (h : τ * (∑ i ∈ s, w i) * (∑ j ∈ t, v j) ≤
      ∑ i ∈ s, w i * ∑ j ∈ t, v j * b i j) :
    (∑ i ∈ s, w i) * (τ ^ 2 * (∑ j ∈ t, v j) ^ 2 - K ^ 2 * (∑ j ∈ t, v j ^ 2)) ≤
      ∑ i ∈ s, w i * ∑ j ∈ t, ∑ k ∈ t.erase j, v j * b i j * (v k * b i k) := by
  let m := τ * (∑ j ∈ t, v j)
  let X := fun i => ∑ j ∈ t, v j * b i j
  have h0 : 0 ≤ m := mul_nonneg ht (sum_nonneg hv)
  have h1 : (∑ i ∈ s, w i) * m ≤ ∑ i ∈ s, w i * X i := by
    unfold m X
    rwa [← mul_assoc, mul_comm _ τ]
  have h2 : (∑ i ∈ s, w i) * m ^ 2 ≤ ∑ i ∈ s, w i * X i ^ 2 := by
    have h3 : 0 ≤ ∑ i ∈ s, w i * (X i - m) ^ 2 :=
      sum_nonneg fun i hi => mul_nonneg (hW i hi) (sq_nonneg _)
    have h4 : (∑ i ∈ s, w i * (X i - m) ^ 2) =
        (∑ i ∈ s, w i * X i ^ 2) - 2 * m * (∑ i ∈ s, w i * X i) +
        (∑ i ∈ s, w i) * m ^ 2 := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith only [h3, h4, mul_le_mul_of_nonneg_left h1 h0]
  rw [← mul_pow, mul_sub]
  refine le_trans (sub_le_sub h2 le_rfl) ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (remove t v (b i) (hb i hi)) (hW i hi)

end Coherence

/-! Deterministic block recombination for arbitrary finite partitions. -/
namespace Blocks
open Finset
variable {ι κ : Type*} {J : Finset ι} {F : Finset κ} {S : ι → Finset κ} {D L : ℕ}

/-- Multiplicity costs only one factor of L after blockwise Cauchy. -/
theorem overlap [DecidableEq κ] (b : κ → ℝ) (hF : ∀ j ∈ J, S j ⊆ F)
    (hD : ∀ j ∈ J, (S j).card ≤ D)
    (hL : ∀ k ∈ F, (J.filter fun j => k ∈ S j).card ≤ L) :
    (∑ j ∈ J, (∑ k ∈ S j, b k) ^ 2) ≤ (D : ℝ) * L * ∑ k ∈ F, b k ^ 2 := by
  have count : (∑ j ∈ J, ∑ k ∈ S j, b k ^ 2) ≤ (L : ℝ) * ∑ k ∈ F, b k ^ 2 := by
    calc
      _ = ∑ j ∈ J, ∑ k ∈ F, if k ∈ S j then b k ^ 2 else 0 := by
        refine sum_congr rfl fun j hj => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hF j hj)]
      _ ≤ _ := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun k hk => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL k hk)) (sq_nonneg _)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left count (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact (sq_sum_le_card_mul_sum_sq (s := S j) (f := b)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD j hj)) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Pairwise disjointness can be checked separately for each chosen partition. -/
theorem disjoint_blocks (b : κ → ℝ) (hF : ∀ j ∈ J, S j ⊆ F)
    (hD : ∀ j ∈ J, (S j).card ≤ D) (hd : (J : Set ι).PairwiseDisjoint S) :
    (∑ j ∈ J, (∑ k ∈ S j, b k) ^ 2) ≤ (D : ℝ) * ∑ k ∈ F, b k ^ 2 := by
  classical
  have hone (k : κ) (_hk : k ∈ F) : (J.filter fun j => k ∈ S j).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hiJ, hiS⟩ := mem_filter.mp hi
    obtain ⟨hjJ, hjS⟩ := mem_filter.mp hj
    exact Classical.byContradiction fun h => disjoint_left.mp (hd hiJ hjJ h) hiS hjS
  simpa only [Nat.cast_one, mul_one] using overlap b hF hD hone

end Blocks

end GoldbachCircleToolkit.GramComparison
