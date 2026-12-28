/-
Copyright (c) 2026 hongwei-2026. Released under Apache-2.0.

Linear-prefix Abel transfer for complex weights and Mellin/additive phases.
Uses the existing AbelSummationKit identity, with its attribution retained
in that imported module. The weighted estimate and phase bounds below are
proved using Mathlib; no GRH or problem-specific analytic input is imported.
-/
import GoldbachCircleToolkit.AbelSummationKit

/-! If all positive prefixes of a complex sequence have norm at most C*y/D,
a weight with endpoint norm at most one and k times its forward difference
at most B costs only 1+B. For n^(I*t)*exp(I*theta*n), the explicit cost is
1+abs(t)+abs(theta)*X. All sums exclude zero, and X=0 is allowed. -/

open Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace GoldbachCircleToolkit.LinearPrefixAbelTwist

theorem log_lipschitz_above (m x y : ℝ) (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y|/m := by
  have hx0 : 0 < x := hm.trans_le hx
  have hy0 : 0 < y := hm.trans_le hy
  have hstep (u v : ℝ) (hu : m ≤ u) (hv : m ≤ v) (huv : u ≤ v) :
      Real.log v-Real.log u ≤ (v-u)/m := by
    have hu0 : 0 < u := hm.trans_le hu
    have hv0 : 0 < v := hm.trans_le hv
    calc
      _ = Real.log (v/u) := (Real.log_div hv0.ne' hu0.ne').symm
      _ ≤ v/u-1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      _ = (v-u)/u := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hm hu
  rcases le_total x y with hxy | hyx
  · have hlog := Real.log_le_log hx0 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hlog),abs_of_nonpos (sub_nonpos.mpr hxy)]
    simp only [neg_sub]
    exact hstep x y hx hy hxy
  · have hlog := Real.log_le_log hy0 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hlog),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep y x hy hx hyx
theorem linear_prefix_weighted (a f : ℕ → ℂ) (X : ℕ) (C D B : ℝ)
    (hC : 0 ≤ C) (hD : 0 < D)
    (hp : ∀ y : ℕ, y ≤ X → ‖∑ m ∈ Ioc 0 y, a m‖ ≤ C*(y : ℝ)/D)
    (hf : ‖f X‖ ≤ 1)
    (hd : ∀ k : ℕ, k < X → (k : ℝ)*‖f (k+1)-f k‖ ≤ B) :
    ‖∑ m ∈ Ioc 0 X, a m*f m‖ ≤ C*(X : ℝ)*(1+B)/D := by
  rw [GoldbachCircleToolkit.AbelSummation.abel_discrete_Ioc_from a f (Nat.zero_le X)]
  apply (norm_sub_le _ _).trans
  have hend : ‖(∑ m ∈ Ioc 0 X, a m)*f X‖ ≤ C*(X : ℝ)/D := by
    rw [norm_mul]
    exact (mul_le_mul (hp X le_rfl) hf (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm (k : ℕ) (hk : k ∈ Ico 0 X) :
      ‖(∑ m ∈ Ioc 0 k, a m)*(f (k+1)-f k)‖ ≤ (C/D)*B := by
    rw [norm_mul]
    calc
      _ ≤ (C*(k : ℝ)/D)*‖f (k+1)-f k‖ :=
        mul_le_mul_of_nonneg_right (hp k (mem_Ico.mp hk).2.le) (norm_nonneg _)
      _ = (C/D)*((k : ℝ)*‖f (k+1)-f k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd k (mem_Ico.mp hk).2) (by positivity)
  have hsum : ‖∑ k ∈ Ico 0 X, (∑ m ∈ Ioc 0 k, a m)*(f (k+1)-f k)‖ ≤
      (X : ℝ)*((C/D)*B) := by
    exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq (by simp))
  exact (add_le_add hend hsum).trans_eq (by ring)

noncomputable def unitPhase (u : ℝ) : ℂ := Complex.exp (Complex.I*(u : ℂ))

theorem unitPhase_norm (u : ℝ) : ‖unitPhase u‖ = 1 := by
  simp [unitPhase,Complex.norm_exp]

theorem unitPhase_sub_le (u v : ℝ) : ‖unitPhase u-unitPhase v‖ ≤ |u-v| := by
  have he : unitPhase u-unitPhase v = (unitPhase (u-v)-1)*unitPhase v := by
    rw [sub_mul,one_mul]
    unfold unitPhase
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,unitPhase_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

noncomputable def twist (t θ : ℝ) (m : ℕ) : ℂ :=
  unitPhase (t*Real.log (m : ℝ)+θ*(m : ℝ))

theorem twist_norm (t θ : ℝ) (m : ℕ) : ‖twist t θ m‖ = 1 := unitPhase_norm _

theorem twist_mul (t θ : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    twist t θ (m*n) = twist t (θ*(n : ℝ)) m*twist t 0 n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [twist,unitPhase,Nat.cast_mul,Real.log_mul hm0.ne' hn0.ne',zero_mul,add_zero]
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twist_step (t θ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖twist t θ (k+1)-twist t θ k‖ ≤ |t|/(k : ℝ)+|θ| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog : |Real.log ((k+1 : ℕ) : ℝ)-Real.log (k : ℝ)| ≤ 1/(k : ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one] using
      log_lipschitz_above (k : ℝ) (k+1) k hk0 (by linarith) le_rfl
  apply (unitPhase_sub_le _ _).trans
  have he : (t*Real.log ((k+1 : ℕ) : ℝ)+θ*((k+1 : ℕ) : ℝ))-
      (t*Real.log (k : ℝ)+θ*(k : ℝ)) =
      t*(Real.log ((k+1 : ℕ) : ℝ)-Real.log (k : ℝ))+θ := by push_cast; ring
  rw [he]
  calc
    _ ≤ |t*(Real.log ((k+1 : ℕ) : ℝ)-Real.log (k : ℝ))|+|θ| := abs_add_le _ _
    _ ≤ |t| * (1/(k : ℝ))+|θ| := by rw [abs_mul]; gcongr
    _ = _ := by ring

theorem twist_weighted_step (t θ : ℝ) (X k : ℕ) (hk : k < X) :
    (k : ℝ)*‖twist t θ (k+1)-twist t θ k‖ ≤ |t|+|θ| * (X : ℝ) := by
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.cast_zero,zero_mul]
    positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc
    _ ≤ (k : ℝ)*(|t|/(k : ℝ)+|θ|) :=
      mul_le_mul_of_nonneg_left (twist_step t θ k (by omega)) hk0.le
    _ = |t|+|θ| * (k : ℝ) := by field_simp [hk0.ne']
    _ ≤ _ := by gcongr

theorem linear_prefix_twist (a : ℕ → ℂ) (X : ℕ) (C D t θ : ℝ)
    (hC : 0 ≤ C) (hD : 0 < D)
    (hp : ∀ y : ℕ, y ≤ X → ‖∑ m ∈ Ioc 0 y, a m‖ ≤ C*(y : ℝ)/D) :
    ‖∑ m ∈ Ioc 0 X, a m*twist t θ m‖ ≤
      C*(X : ℝ)*(1+|t|+|θ| * (X : ℝ))/D := by
  simpa only [add_assoc] using linear_prefix_weighted a (twist t θ) X C D
    (|t|+|θ| * (X : ℝ)) hC hD hp
    (twist_norm t θ X).le (fun k hk => twist_weighted_step t θ X k hk)

theorem twist_eq_cpow (t θ : ℝ) (m : ℕ) (hm : 0 < m) :
    twist t θ m = (m : ℂ)^(Complex.I*(t : ℂ))*
      Complex.exp (Complex.I*((θ*(m : ℝ) : ℝ) : ℂ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Complex.cpow_def_of_ne_zero hmC]
  have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) :=
    (Complex.ofReal_log hm0.le).symm
  rw [hlog]
  unfold twist unitPhase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  congr 2
  push_cast
  ring

end GoldbachCircleToolkit.LinearPrefixAbelTwist
