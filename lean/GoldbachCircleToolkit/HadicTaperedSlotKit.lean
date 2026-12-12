/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# H-Adic Tapered Dummy-Slot Optimization & Prime-Band Threshold Kit

Pure-Mathlib Lean 4.36.0 formalization of the exact optimization laws, impossibility walls,
and unequal / AM-GM tapered dummy-prime slot theorems for a multi-band `H`-adic fiber
contraction parameter model (inspired by determinant/prime-predecessor methods for binary
Chowla and shifted-prime sums):

1. **Part I — Unconditional `k = 1` Contraction Impossibility**:
   - `exp_ge_e_mul_self`: `e · u ≤ exp u` for all `u : ℝ`.
   - `k1_contraction_sq_lower_bound` & `k1_contraction_impossibility`:
     for every `R > 0`, `J : ℕ`, and `λ ≥ log 2`,
     `exp((J + 1) λ / (2 R)) · √(2 R / (J + 1)) ≥ √(2 e λ) > 1`,
     proving `k = 1` (and any single-active-dummy-band allocation) can never contract for `Y ≥ 2`.

2. **Part II — Exact Equal-Allocation Fixed-`k` Ceiling Law**:
   - `rpow_exp_upper_bound`: sharp global maximum `x^a exp(-b x) ≤ (a / (b e))^a`.
   - `equal_allocation_fixed_k_ceiling`: for every `k ≥ 2`, equal dummy allocation `(J, …, J)`
     under budget `A = c_D (J + 1) Λ`, CRT ceiling `2 R A ≤ c_crt L`, and spectral-root
     contraction `C L^{2 E₀} (2 R) exp(A / R) ≤ (J + 1)^k` forces
     `Λ ≤ C_{k} · L^{(k - 1 - 4 E₀) / (2 k)}` (strictly below `L^{1/2}` for every fixed `k`).

3. **Part III — Unequal Multi-Band Cofactor Algebra & Weighted AM-GM Slot Optimality**:
   - `unequal_band_cofactor_card`: exact bijection showing `|cofactors(c)| = ∏_r (J_r + 1)`
     for arbitrary unequal band multiplicities `(J_r)` (including `J_k = 0`).
   - `unequal_band_gcd_eq_dummy`: `gcd(d b, d a) = d` for coprime active products `a, b`.
   - `weighted_amgm_slot_product_le`: weighted AM-GM bound
     `(∏_r (J_r + 1)) (∏_r λ_r) ≤ (A / k)^k` subject to `∑_r (J_r + 1) λ_r ≤ A`.

4. **Part IV — Supercritical `√(L log L)` Witness (`k > 2 + 4 E₀`, `J_k = 0`) & Boundary-Strip Boost**:
   - `supercritical_tapered_sqrt_L_log_L_witness`: explicit feasible construction with `J_k = 0`
     achieving exact CRT equality `2 R A = c_crt L`, exact contraction `L^{-E₀}`, and
     `Λ ≥ (1/2) √(c_crt α L log L / 2)` for every `k = s + 1 > 2 + 4 E₀ + 2 α` (starting at `k = 3`!).
   - `boundary_strip_tapered_boost`: explicit Regime II (`J_k ≥ 1`) construction for
     `1 + 4 E₀ < k ≤ 2 + 4 E₀` achieving exact `k`-fold exponent boost
     `Λ = C · L^{(k - 1)/2 - 2 E₀} / (log L)^{k - 1}` (e.g., `k = 2, E₀ = 0`: `L^{1/4} → L^{1/2} / log L`).

5. **Part V — Exponent-Gap Identity & Two-Sided Cross-Allocation Obstruction**:
   - `tapered_vs_equal_exponent_gap`: exact factor-`k` exponent ratio `((k-1)/2 - 2 E₀) = k · ((k-1-4 E₀)/(2 k))`.
   - `twosided_cross_allocation_raw_coord_dvd_failure`: explicit arithmetic witness showing an
     opposite-side prime `p ∣ b_L` fails `det(w, w') ≡ -c (mod p)` in `b_R a_L m n - a_R b_L r s = (b_R - a_R) H`.
-/

open scoped BigOperators
open Real Finset

namespace GoldbachCircleToolkit.HadicTaperedSlot

/-! ## Part I: Unconditional `k = 1` Contraction Impossibility -/

/-- Elementary sharp lower bound `e · u ≤ exp(u)` for all real `u` (equality at `u = 1`). -/
theorem exp_ge_e_mul_self (u : ℝ) : Real.exp 1 * u ≤ Real.exp u := by
  have h1 : (u - 1) + 1 ≤ Real.exp (u - 1) := Real.add_one_le_exp (u - 1)
  have h2 : Real.exp 1 * u ≤ Real.exp 1 * Real.exp (u - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  rw [← Real.exp_add, show (1 : ℝ) + (u - 1) = u by ring] at h2
  exact h2

/-- **Theorem 2.1a (Squared `k = 1` Contraction Lower Bound)**:
For any `R > 0`, `λ > 0`, and `J : ℕ`,
`2 e λ ≤ exp((J + 1) λ / R) · (2 R / (J + 1))`. -/
theorem k1_contraction_sq_lower_bound {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) (J : ℕ) :
    2 * Real.exp 1 * lam ≤
      Real.exp (((J : ℝ) + 1) * lam / R) * (2 * R / ((J : ℝ) + 1)) := by
  have hJp : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  set u : ℝ := ((J : ℝ) + 1) * lam / R
  have hu : 0 < u := div_pos (mul_pos hJp hlam) hR
  have hexp : Real.exp 1 * u ≤ Real.exp u := exp_ge_e_mul_self u
  have hmul := mul_le_mul_of_nonneg_right hexp (div_pos (mul_pos two_pos hR) hJp).le
  have hsimp : Real.exp 1 * u * (2 * R / ((J : ℝ) + 1)) = 2 * Real.exp 1 * lam := by
    dsimp only [u]
    field_simp [hR.ne', hJp.ne']
  linarith

/-- **Theorem 2.1b (Unconditional `k = 1` Contraction Impossibility)**:
For every `R > 0`, `J : ℕ`, and `λ > 0`, the single-band spectral-root contraction factor
satisfies `√(2 e λ) ≤ exp((J + 1) λ / (2 R)) · √(2 R / (J + 1))`. In particular, whenever
`log 2 ≤ λ` (every prime scale `Y ≥ 2`), the contraction factor is strictly greater than `1`,
proving `k = 1` (and any single-active-dummy-band allocation) can never contract. -/
theorem k1_contraction_impossibility {R lam : ℝ} (hR : 0 < R) (hlam : Real.log 2 ≤ lam) (J : ℕ) :
    Real.sqrt (2 * Real.exp 1 * lam) ≤
      Real.exp (((J : ℝ) + 1) * lam / (2 * R)) * Real.sqrt (2 * R / ((J : ℝ) + 1)) ∧
    1 < Real.exp (((J : ℝ) + 1) * lam / (2 * R)) * Real.sqrt (2 * R / ((J : ℝ) + 1)) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlam_pos : 0 < lam := by linarith
  have hJp : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hsq := k1_contraction_sq_lower_bound hR hlam_pos J
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hrhs_eq : Real.sqrt (Real.exp (((J : ℝ) + 1) * lam / R) * (2 * R / ((J : ℝ) + 1))) =
      Real.exp (((J : ℝ) + 1) * lam / (2 * R)) * Real.sqrt (2 * R / ((J : ℝ) + 1)) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  rw [hrhs_eq] at hsqrt
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt1 : (1 : ℝ) < 2 * Real.exp 1 * lam := by nlinarith
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (2 * Real.exp 1 * lam) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * Real.exp 1 * lam) := Real.sqrt_lt_sqrt zero_le_one hgt1
  exact ⟨hsqrt, lt_of_lt_of_le hsqrt_gt1 hsqrt⟩

/-! ## Part II: Exact Equal-Allocation Fixed-`k` Ceiling Law -/

/-- Sharp global upper bound `x^a · exp(-b x) ≤ (a / (b e))^a` for all `x, a, b > 0`. -/
theorem rpow_exp_upper_bound {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    x ^ a * Real.exp (-b * x) ≤ (a / (b * Real.exp 1)) ^ a := by
  have he : Real.exp 1 * (b * x / a) ≤ Real.exp (b * x / a) := exp_ge_e_mul_self (b * x / a)
  have hpos_lhs : 0 ≤ Real.exp 1 * (b * x / a) := by positivity
  have hpow := Real.rpow_le_rpow hpos_lhs he ha.le
  rw [← Real.exp_mul, show (b * x / a) * a = b * x by field_simp [ha.ne']] at hpow
  have hmul : (Real.exp 1 * (b * x / a)) ^ a = (b * Real.exp 1 / a) ^ a * x ^ a := by
    rw [show Real.exp 1 * (b * x / a) = (b * Real.exp 1 / a) * x by ring,
      Real.mul_rpow (by positivity) hx.le]
  rw [hmul] at hpow
  have hinv_pos : 0 < (b * Real.exp 1 / a) ^ a := Real.rpow_pos_of_pos (by positivity) a
  have hexp_pos : 0 < Real.exp (b * x) := Real.exp_pos _
  have hstep : x ^ a * Real.exp (-b * x) ≤ ((b * Real.exp 1 / a) ^ a)⁻¹ := by
    rw [show -b * x = -(b * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hexp_pos]
    calc x ^ a = ((b * Real.exp 1 / a) ^ a)⁻¹ * ((b * Real.exp 1 / a) ^ a * x ^ a) := by
          field_simp [hinv_pos.ne']
      _ ≤ ((b * Real.exp 1 / a) ^ a)⁻¹ * Real.exp (b * x) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hinv_pos.le)
  have hrecip : ((b * Real.exp 1 / a) ^ a)⁻¹ = (a / (b * Real.exp 1)) ^ a := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rwa [hrecip] at hstep

private lemma equal_alloc_lam_pow_bound {k : ℕ} (hk : 2 ≤ k)
    {L E₀ c_D C A R Lam Jp1 : ℝ}
    (hL : 0 < L) (hcD : 0 < c_D) (hC : 0 < C)
    (hA : 0 < A) (hR : 0 < R) (hLam : 0 < Lam)
    (hbudget : A = c_D * Jp1 * Lam)
    (hcontr : C * L ^ (2 * E₀) * (2 * R) * Real.exp (A / R) ≤ Jp1 ^ k) :
    Lam ^ k ≤
      A ^ (k - 1) * (A / R) * Real.exp (-(A / R)) / (c_D ^ k * (2 * C) * L ^ (2 * E₀)) := by
  set x : ℝ := A / R
  have hx : 0 < x := div_pos hA hR
  have h2R : 2 * R = 2 * A / x := by
    dsimp only [x]; field_simp [hR.ne', hA.ne']
  have hJp1_eq : Jp1 = A / (c_D * Lam) := by
    field_simp [hcD.ne', hLam.ne']; linarith
  have hcontr' : 2 * C * L ^ (2 * E₀) * A * Real.exp x / x ≤ Jp1 ^ k := by
    rw [h2R] at hcontr
    have : C * L ^ (2 * E₀) * (2 * A / x) * Real.exp x =
        2 * C * L ^ (2 * E₀) * A * Real.exp x / x := by ring
    linarith
  rw [hJp1_eq, div_pow, mul_pow] at hcontr'
  have hL2_pos : 0 < L ^ (2 * E₀) := Real.rpow_pos_of_pos hL (2 * E₀)
  have hcDk_pos : 0 < c_D ^ k := pow_pos hcD k
  have hLamk_pos : 0 < Lam ^ k := pow_pos hLam k
  have hdenom_pos : 0 < c_D ^ k * (2 * C) * L ^ (2 * E₀) :=
    mul_pos (mul_pos hcDk_pos (mul_pos two_pos hC)) hL2_pos
  have hAk : A ^ k = A ^ (k - 1) * A := by
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
    conv_lhs => arg 2; rw [← hk1]
    rw [pow_succ]
  rw [le_div_iff₀ (mul_pos hcDk_pos hLamk_pos)] at hcontr'
  rw [le_div_iff₀ hdenom_pos]
  have hstep1 : 2 * C * L ^ (2 * E₀) * A * Real.exp x * (c_D ^ k * Lam ^ k) ≤ A ^ k * x := by
    have h2 := mul_le_mul_of_nonneg_right hcontr' hx.le
    have h3 : (2 * C * L ^ (2 * E₀) * A * Real.exp x / x) * (c_D ^ k * Lam ^ k) * x =
        2 * C * L ^ (2 * E₀) * A * Real.exp x * (c_D ^ k * Lam ^ k) := by
      field_simp [hx.ne']
    linarith
  rw [hAk] at hstep1
  have hstep2 : 2 * C * L ^ (2 * E₀) * Real.exp x * (c_D ^ k * Lam ^ k) ≤ A ^ (k - 1) * x := by
    have h3 : A * (2 * C * L ^ (2 * E₀) * Real.exp x * (c_D ^ k * Lam ^ k)) ≤
        A * (A ^ (k - 1) * x) := by linarith
    exact le_of_mul_le_mul_left h3 hA
  have hstep3 := mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos (-x)).le
  have hcan : 2 * C * L ^ (2 * E₀) * Real.exp x * (c_D ^ k * Lam ^ k) * Real.exp (-x) =
      Lam ^ k * (c_D ^ k * (2 * C) * L ^ (2 * E₀)) := by
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 2 * C * L ^ (2 * E₀) * Real.exp x * (c_D ^ k * Lam ^ k) * Real.exp (-x)
        = Lam ^ k * (c_D ^ k * (2 * C) * L ^ (2 * E₀)) * (Real.exp x * Real.exp (-x)) := by ring
      _ = Lam ^ k * (c_D ^ k * (2 * C) * L ^ (2 * E₀)) := by rw [this, mul_one]
  linarith

/-- **Theorem 2.2 (Exact Equal-Allocation Fixed-`k` Ceiling Law)**:
For any `k ≥ 2`, `E₀ : ℝ`, and positive parameters satisfying:
- Budget `A = c_D * Jp1 * Lam`,
- CRT equidistribution ceiling `2 * R * A ≤ c_crt * L`,
- Spectral-root contraction `C * L ^ (2 * E₀) * (2 * R) * exp (A / R) ≤ Jp1 ^ k`,
the maximal prime scale `Lam = log Y` obeys the exact fixed-`k` ceiling
`Lam ≤ K_{k, c_crt, c_D, C} * L ^ ((k - 1 - 4 * E₀) / (2 * k))`. -/
theorem equal_allocation_fixed_k_ceiling {k : ℕ} (hk : 2 ≤ k)
    {L E₀ c_crt c_D C A R Lam Jp1 : ℝ}
    (hL : 0 < L) (hcrt : 0 < c_crt) (hcD : 0 < c_D) (hC : 0 < C)
    (hA : 0 < A) (hR : 0 < R) (hLam : 0 < Lam) (_hJp1 : 0 < Jp1)
    (hbudget : A = c_D * Jp1 * Lam)
    (hCRT : 2 * R * A ≤ c_crt * L)
    (hcontr : C * L ^ (2 * E₀) * (2 * R) * Real.exp (A / R) ≤ Jp1 ^ k) :
    Lam ≤
      ((c_crt / 2) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
        (c_D * (2 * C) ^ ((1 : ℝ) / (k : ℝ)))) *
      (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) *
      L ^ (((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hinvk_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := div_nonneg zero_le_one hk_pos.le
  have hcrt2_nn : (0 : ℝ) ≤ c_crt / 2 := div_nonneg hcrt.le zero_le_two
  set x : ℝ := A / R
  have hx : 0 < x := div_pos hA hR
  have h2R : 2 * R = 2 * A / x := by
    dsimp only [x]; field_simp [hR.ne', hA.ne']
  have hA_sq : A ^ 2 ≤ (c_crt / 2) * x * L := by
    have h1 : 2 * A ^ 2 / x ≤ c_crt * L := by
      have : 2 * R * A = 2 * A ^ 2 / x := by rw [h2R]; ring
      linarith
    have := (div_le_iff₀ hx).mp h1
    linarith
  have hA_le : A ≤ ((c_crt / 2) * x * L) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg A) hA_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le] at h1
    norm_num at h1
    exact h1
  have hLam_pow : Lam ^ k ≤
      A ^ (k - 1) * x * Real.exp (-x) / (c_D ^ k * (2 * C) * L ^ (2 * E₀)) :=
    equal_alloc_lam_pow_bound hk hL hcD hC hA hR hLam hbudget hcontr
  have hLam_rpow : Lam ≤
      (A ^ (k - 1) * x * Real.exp (-x) / (c_D ^ k * (2 * C) * L ^ (2 * E₀))) ^ ((1 : ℝ) / (k : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hLam.le k) hLam_pow hinvk_nn
    rw [← Real.rpow_natCast Lam k, ← Real.rpow_mul hLam.le, mul_one_div_cancel hk_pos.ne',
      Real.rpow_one] at h1
    exact h1
  have hA_pow_le : A ^ (k - 1) ≤ ((c_crt / 2) * x * L) ^ (((k : ℝ) - 1) / 2) := by
    have h1 := Real.rpow_le_rpow hA.le hA_le hk1_pos.le
    have hcxl_nn : 0 ≤ (c_crt / 2) * x * L := mul_nonneg (mul_nonneg hcrt2_nn hx.le) hL.le
    rw [← Real.rpow_mul hcxl_nn, show (1 : ℝ) / 2 * ((k : ℝ) - 1) = ((k : ℝ) - 1) / 2 by ring] at h1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ k)
    have hAeq : A ^ ((k : ℝ) - 1) = A ^ (k - 1) := by rw [← hcast, Real.rpow_natCast]
    rwa [hAeq] at h1
  have hnum_le : A ^ (k - 1) * x * Real.exp (-x) ≤
      (c_crt / 2) ^ (((k : ℝ) - 1) / 2) * L ^ (((k : ℝ) - 1) / 2) *
        (x ^ (((k : ℝ) + 1) / 2) * Real.exp (-x)) := by
    have h1 : A ^ (k - 1) * x * Real.exp (-x) ≤
        ((c_crt / 2) * x * L) ^ (((k : ℝ) - 1) / 2) * x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_pow_le hx.le) (Real.exp_pos (-x)).le
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hcrt2_nn hx.le) hL.le, Real.mul_rpow hcrt2_nn hx.le]
    have hx_add : x ^ (((k : ℝ) - 1) / 2) * x = x ^ (((k : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add_one hx.ne']
      congr 1; ring
    calc (c_crt / 2) ^ (((k : ℝ) - 1) / 2) * x ^ (((k : ℝ) - 1) / 2) *
            L ^ (((k : ℝ) - 1) / 2) * x * Real.exp (-x)
        = (c_crt / 2) ^ (((k : ℝ) - 1) / 2) * L ^ (((k : ℝ) - 1) / 2) *
            ((x ^ (((k : ℝ) - 1) / 2) * x) * Real.exp (-x)) := by ring
      _ = _ := by rw [hx_add]
  have hx_opt : x ^ (((k : ℝ) + 1) / 2) * Real.exp (-x) ≤
      (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / 2) := by
    have ha_pos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := div_pos (by linarith) two_pos
    have h := rpow_exp_upper_bound (a := ((k : ℝ) + 1) / 2) (b := 1) hx ha_pos zero_lt_one
    simpa only [neg_one_mul, one_mul, div_div] using h
  have hc_nn : 0 ≤ (c_crt / 2) ^ (((k : ℝ) - 1) / 2) := Real.rpow_nonneg hcrt2_nn _
  have hL1_nn : 0 ≤ L ^ (((k : ℝ) - 1) / 2) := Real.rpow_nonneg hL.le _
  have hnum_le2 : A ^ (k - 1) * x * Real.exp (-x) ≤
      (c_crt / 2) ^ (((k : ℝ) - 1) / 2) * L ^ (((k : ℝ) - 1) / 2) *
        (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / 2) :=
    hnum_le.trans (mul_le_mul_of_nonneg_left hx_opt (mul_nonneg hc_nn hL1_nn))
  have hD_nn : 0 ≤ c_D ^ k * (2 * C) := mul_nonneg (pow_nonneg hcD.le k) (mul_nonneg zero_le_two hC.le)
  have hden_nn : 0 ≤ c_D ^ k * (2 * C) * L ^ (2 * E₀) :=
    mul_nonneg hD_nn (Real.rpow_nonneg hL.le _)
  have hfrac_le :
      A ^ (k - 1) * x * Real.exp (-x) / (c_D ^ k * (2 * C) * L ^ (2 * E₀)) ≤
      ((c_crt / 2) ^ (((k : ℝ) - 1) / 2) / (c_D ^ k * (2 * C))) *
      (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / 2) *
      L ^ (((k : ℝ) - 1) / 2 - 2 * E₀) := by
    have hdiv := div_le_div_of_nonneg_right hnum_le2 hden_nn
    refine hdiv.trans_eq ?_
    rw [Real.rpow_sub hL]
    ring
  have hnum_nn : 0 ≤ A ^ (k - 1) * x * Real.exp (-x) :=
    mul_nonneg (mul_nonneg (pow_nonneg hA.le _) hx.le) (Real.exp_pos (-x)).le
  have hrpow_le := Real.rpow_le_rpow (div_nonneg hnum_nn hden_nn) hfrac_le hinvk_nn
  refine hLam_rpow.trans (hrpow_le.trans_eq ?_)
  have hXbase_nn : 0 ≤ ((k : ℝ) + 1) / (2 * Real.exp 1) :=
    div_nonneg (by linarith) (mul_nonneg zero_le_two (Real.exp_pos 1).le)
  have hX_nn : 0 ≤ (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / 2) :=
    Real.rpow_nonneg hXbase_nn _
  have he1 : (((k : ℝ) - 1) / 2) * (1 / (k : ℝ)) = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by ring
  have he2 : (((k : ℝ) + 1) / 2) * (1 / (k : ℝ)) = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by ring
  have he3 : (((k : ℝ) - 1) / 2 - 2 * E₀) * (1 / (k : ℝ)) = ((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ)) := by
    field_simp [hk_pos.ne']; ring
  rw [Real.mul_rpow (mul_nonneg (div_nonneg hc_nn hD_nn) hX_nn) (Real.rpow_nonneg hL.le _),
    Real.mul_rpow (div_nonneg hc_nn hD_nn) hX_nn,
    Real.div_rpow hc_nn hD_nn,
    Real.mul_rpow (pow_nonneg hcD.le k) (mul_nonneg zero_le_two hC.le),
    ← Real.rpow_mul hcrt2_nn, ← Real.rpow_mul hXbase_nn, ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast c_D k, ← Real.rpow_mul hcD.le,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one, he1, he2, he3]

/-! ## Part III: Unequal Multi-Band Cofactor Algebra & Weighted AM-GM Slot Optimality -/

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ}
    (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h (Nat.Prime.not_dvd_one hp)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hprod
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- **Theorem 2.3a (Exact Unequal-Band Cofactor Bijection `|cofactors(c)| = ∏_r (J_r + 1)`)**:
Given `k` pairwise-disjoint finite sets of primes `S : Fin k → Finset ℕ` (with arbitrary unequal
sizes `(S r).card = J_r + 1`, explicitly permitting `J_k = 0`, i.e., `(S k).card = 1`),
let `c := ∏ r, ∏ p ∈ S r, p` and `B := (Fintype.piFinset S).image (fun f => ∏ r, f r)`.
Then every `b ∈ B` divides `c`, `B.card = ∏ r, (S r).card`, and the cofactor set
`{c / b | b ∈ B}` has exact cardinality `∏ r, (S r).card`. -/
theorem unequal_band_cofactor_card {k : ℕ} (S : Fin k → Finset ℕ)
    (hprime : ∀ r : Fin k, ∀ p ∈ S r, Nat.Prime p)
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂)) :
    let c : ℕ := ∏ r : Fin k, ∏ p ∈ S r, p
    let B : Finset ℕ := (Fintype.piFinset S).image (fun f => ∏ r : Fin k, f r)
    (∀ b ∈ B, b ∣ c) ∧
    B.card = ∏ r : Fin k, (S r).card ∧
    (B.image (fun b => c / b)).card = ∏ r : Fin k, (S r).card := by
  classical
  intro c B
  have hpi_inj : Set.InjOn (fun f : Fin k → ℕ => ∏ r : Fin k, f r) (Fintype.piFinset S : Set (Fin k → ℕ)) := by
    intro f hf g hg heq
    dsimp only at heq
    have hfS : ∀ r, f r ∈ S r := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf)
    have hgS : ∀ r, g r ∈ S r := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg)
    funext r
    have hpr : Nat.Prime (f r) := hprime r (f r) (hfS r)
    have hdvd : f r ∣ ∏ j : Fin k, g j := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem f (Finset.mem_univ r)
    obtain ⟨j, _, hj⟩ := prime_dvd_finset_prod hpr Finset.univ g hdvd
    have hfeq : f r = g j := (Nat.prime_dvd_prime_iff_eq hpr (hprime j (g j) (hgS j))).mp hj
    have hrj : r = j := by
      by_contra hne
      have hdis := hdisj r j hne
      exact Finset.disjoint_left.mp hdis (hfS r) (hfeq ▸ hgS j)
    subst hrj
    exact hfeq
  have hdvd_c : ∀ b ∈ B, b ∣ c := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ =>
      Finset.dvd_prod_of_mem id (Fintype.mem_piFinset.mp hf r)
  have hB_card : B.card = ∏ r : Fin k, (S r).card := by
    rw [Finset.card_image_of_injOn hpi_inj, Fintype.card_piFinset]
  have hc_pos : 0 < c := Finset.prod_pos fun r _ =>
    Finset.prod_pos fun p hp => (hprime r p hp).pos
  have hdiv_inj : Set.InjOn (fun b => c / b) (B : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    have h1 := Nat.mul_div_cancel' (hdvd_c b₁ (Finset.mem_coe.mp hb₁))
    have h2 := Nat.mul_div_cancel' (hdvd_c b₂ (Finset.mem_coe.mp hb₂))
    have hq_pos : 0 < c / b₁ := Nat.div_pos (Nat.le_of_dvd hc_pos (hdvd_c b₁ hb₁))
      (Nat.pos_of_dvd_of_pos (hdvd_c b₁ hb₁) hc_pos)
    have hmul : b₁ * (c / b₁) = b₂ * (c / b₁) := by rw [h1, heq, h2]
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  have hD_card : (B.image (fun b => c / b)).card = ∏ r : Fin k, (S r).card := by
    rw [Finset.card_image_of_injOn hdiv_inj, hB_card]
  exact ⟨hdvd_c, hB_card, hD_card⟩

/-- **Theorem 2.3b (GCD Recovery for Unequal Dummy Insertion)**:
Whenever `Nat.Coprime a b` and `0 < d`, `Nat.gcd (d * b) (d * a) = d`, `(d * b) / d = b`, and
`(d * a) / d = a` — independent of which bands `d` carries dummy primes in (including `J_k = 0`). -/
theorem unequal_band_gcd_eq_dummy {d a b : ℕ} (hd : 0 < d) (hcop : Nat.Coprime a b) :
    Nat.gcd (d * b) (d * a) = d ∧ (d * b) / d = b ∧ (d * a) / d = a := by
  refine ⟨?_, Nat.mul_div_cancel_left b hd, Nat.mul_div_cancel_left a hd⟩
  rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]

/-- **Theorem 2.3c (Weighted AM–GM Slot Optimality)**:
For any `k ≥ 1`, positive slot counts `Jp1 r > 0` and positive band log-scales `lam r > 0`
satisfying total log-budget `∑ r, Jp1 r * lam r ≤ A`:
`(∏ r, Jp1 r) * (∏ r, lam r) ≤ (A / k) ^ k`. -/
theorem weighted_amgm_slot_product_le {k : ℕ} (hk : 1 ≤ k)
    (Jp1 lam : Fin k → ℝ) (hJp1 : ∀ r, 0 < Jp1 r) (hlam : ∀ r, 0 < lam r)
    {A : ℝ} (hbudget : (∑ r : Fin k, Jp1 r * lam r) ≤ A) :
    (∏ r : Fin k, Jp1 r) * (∏ r : Fin k, lam r) ≤ (A / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin k))
    (fun _ => (1 : ℝ) / (k : ℝ)) (fun r => Jp1 r * lam r)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_pos.ne'])
    (fun r _ => mul_nonneg (hJp1 r).le (hlam r).le)
  have hprod_rpow : ∀ (t : Finset (Fin k)) (g : Fin k → ℝ), (∀ r ∈ t, 0 ≤ g r) → ∀ p : ℝ,
      (∏ r ∈ t, g r ^ p) = (∏ r ∈ t, g r) ^ p := by
    intro t g hg p
    classical
    induction t using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun r hr => hg r (Finset.mem_insert_of_mem hr)),
        Real.mul_rpow (hg a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun r hr => hg r (Finset.mem_insert_of_mem hr))]
  have hprod_eq : (∏ r : Fin k, (Jp1 r * lam r) ^ ((1 : ℝ) / (k : ℝ))) =
      ((∏ r : Fin k, Jp1 r) * (∏ r : Fin k, lam r)) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [hprod_rpow Finset.univ _ (fun r _ => mul_nonneg (hJp1 r).le (hlam r).le),
      Finset.prod_mul_distrib]
  have hsum_eq : (∑ r : Fin k, (1 : ℝ) / (k : ℝ) * (Jp1 r * lam r)) =
      (∑ r : Fin k, Jp1 r * lam r) / (k : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [hprod_eq, hsum_eq] at hamgm
  have hle_A : ((∏ r : Fin k, Jp1 r) * (∏ r : Fin k, lam r)) ^ ((1 : ℝ) / (k : ℝ)) ≤ A / (k : ℝ) :=
    hamgm.trans (div_le_div_of_nonneg_right hbudget hk_pos.le)
  have hprod_pos : 0 < (∏ r : Fin k, Jp1 r) * (∏ r : Fin k, lam r) :=
    mul_pos (Finset.prod_pos fun r _ => hJp1 r) (Finset.prod_pos fun r _ => hlam r)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod_pos.le _) hle_A hk_pos.le
  rw [← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-! ## Part IV: Supercritical `√(L log L)` Witness (`J_k = 0`) & Boundary-Strip Boost -/

/-- **Theorem 2.3d (Supercritical Regime I `√(L log L)` Existence at Finite Fixed `k > 2 + 4 E₀`)**:
Let `s ≥ 2` (`k = s + 1` bands, with `J_k = 0` dummy primes in the top band!), `E₀ ≥ 0`,
`c_crt > 0`, `α > 0`, and `C_small > 0`. Whenever `L ≥ e` satisfies the asymptotic small-band
dominance condition `C_small · log L · (2 R L^{2 E₀ + α})^{1/s} ≤ (1/2) A`
(which holds for all sufficiently large `L` whenever `(2 E₀ + 1/2 + α) / s < 1/2`, i.e.,
`k = s + 1 > 2 + 4 E₀ + 2 α`, starting at **`k = 3`** for `E₀ = 0`!), the unequal choice
`A = √(c_crt α L log L / 2)`, `R = A / (α log L)`, `S_slots = L^{2 E₀} (2 R) L^α`,
`Λ = A - S_small` simultaneously achieves:
1. Exact CRT saturation `2 R A = c_crt L`,
2. Exact spectral-root contraction `exp(A / (2 R)) · √(2 R / S_slots) = L^{-E₀}`,
3. Full `√(L log L)` prime scale `(1 / 2) √(c_crt α L log L / 2) ≤ Λ`. -/
theorem supercritical_tapered_sqrt_L_log_L_witness {s : ℕ}
    {E₀ c_crt α C_small L : ℝ}
    (hcrt : 0 < c_crt) (hα : 0 < α) (hL : Real.exp 1 ≤ L)
    (hdom : C_small * Real.log L *
        (L ^ (2 * E₀) * (2 * (Real.sqrt (c_crt * α * L * Real.log L / 2) / (α * Real.log L))) *
          L ^ α) ^ ((1 : ℝ) / (s : ℝ)) ≤
      (1 / 2) * Real.sqrt (c_crt * α * L * Real.log L / 2)) :
    let A : ℝ := Real.sqrt (c_crt * α * L * Real.log L / 2)
    let R : ℝ := A / (α * Real.log L)
    let S_slots : ℝ := L ^ (2 * E₀) * (2 * R) * L ^ α
    let S_small : ℝ := C_small * Real.log L * S_slots ^ ((1 : ℝ) / (s : ℝ))
    let Lam : ℝ := A - S_small
    2 * R * A = c_crt * L ∧
    Real.exp (A / (2 * R)) * Real.sqrt (2 * R / S_slots) = L ^ (-E₀) ∧
    (1 / 2) * Real.sqrt (c_crt * α * L * Real.log L / 2) ≤ Lam := by
  intro A R S_slots S_small Lam
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlogL_ge1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hlogL_pos : 0 < Real.log L := by linarith
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = c_crt * α * L * Real.log L / 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := div_pos hA_pos (mul_pos hα hlogL_pos)
  have hS_pos : 0 < S_slots := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact CRT equality: 2 * R * A = c_crt * L
    calc 2 * R * A = 2 * A ^ 2 / (α * Real.log L) := by dsimp only [R]; ring
      _ = 2 * (c_crt * α * L * Real.log L / 2) / (α * Real.log L) := by rw [hA_sq]
      _ = c_crt * L := by field_simp [hα.ne', hlogL_pos.ne']
  · -- (2) Exact spectral-root contraction = L^{-E₀}
    have hAR : A / (2 * R) = (α / 2) * Real.log L := by
      dsimp only [R]; field_simp [hA_pos.ne', hα.ne', hlogL_pos.ne']
    have hexp : Real.exp (A / (2 * R)) = L ^ (α / 2) := by
      rw [hAR, Real.rpow_def_of_pos hL_pos, mul_comm]
    have hdiv : 2 * R / S_slots = L ^ (-2 * E₀ - α) := by
      dsimp only [S_slots]
      have h1 : 2 * R / (L ^ (2 * E₀) * (2 * R) * L ^ α) = (L ^ (2 * E₀) * L ^ α)⁻¹ := by
        field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
      rw [h1, ← Real.rpow_add hL_pos, ← Real.rpow_neg hL_pos.le]
      congr 1; ring
    have hsqrt : Real.sqrt (2 * R / S_slots) = L ^ (-E₀ - α / 2) := by
      rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
      congr 1; ring
    rw [hexp, hsqrt, ← Real.rpow_add hL_pos]
    congr 1; ring
  · -- (3) Lower bound on Lam = A - S_small
    dsimp only [Lam, S_small, S_slots, R, A]
    linarith [hdom]

/-- **Theorem 2.3e (Boundary-Strip Regime II `k`-Fold Exponent Boost for `1 + 4 E₀ < k ≤ 2 + 4 E₀`)**:
For any `k ≥ 2`, `E₀ : ℝ`, and `c_crt, c_lam > 0`, `L > e`, setting `A = √(c_crt L / 2)`,
`R = A` (`x = 1`), tiny-band slot count `J_tiny = A / (k c_lam log L)`, and top-band slot count
`J_k_p1 = L^{2 E₀} (2 A) e / J_tiny^{k - 1}`, `Λ = (A / k) / J_k_p1`:
1. `2 R A = c_crt L` (exact CRT saturation),
2. `exp(A / (2 R)) · √(2 R / (J_tiny^{k-1} J_k_p1)) = L^{-E₀}` (exact contraction),
3. `Λ = (c_crt / 2)^{(k - 1)/2} / (2 e k^k c_lam^{k - 1}) · L^{(k - 1)/2 - 2 E₀} / (log L)^{k - 1}`
   (strictly `k` times the equal-allocation exponent `(k - 1 - 4 E₀) / (2 k)`!). -/
theorem boundary_strip_tapered_boost {k : ℕ} (hk : 2 ≤ k)
    {E₀ c_crt c_lam L : ℝ} (hcrt : 0 < c_crt) (hclam : 0 < c_lam) (hL : Real.exp 1 ≤ L) :
    let A : ℝ := Real.sqrt (c_crt * L / 2)
    let R : ℝ := A
    let J_tiny : ℝ := A / ((k : ℝ) * c_lam * Real.log L)
    let J_k_p1 : ℝ := L ^ (2 * E₀) * (2 * A) * Real.exp 1 / J_tiny ^ (k - 1)
    let Lam : ℝ := (A / (k : ℝ)) / J_k_p1
    2 * R * A = c_crt * L ∧
    Real.exp (A / (2 * R)) * Real.sqrt (2 * R / (J_tiny ^ (k - 1) * J_k_p1)) = L ^ (-E₀) ∧
    Lam = ((c_crt / 2) ^ (((k : ℝ) - 1) / 2) /
            (2 * Real.exp 1 * (k : ℝ) ^ k * c_lam ^ (k - 1))) *
          (L ^ (((k : ℝ) - 1) / 2 - 2 * E₀) / (Real.log L) ^ (k - 1)) := by
  intro A R J_tiny J_k_p1 Lam
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlogL_pos : 0 < Real.log L := by
    have : 1 ≤ Real.log L := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL
    linarith
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = c_crt * L / 2 := Real.sq_sqrt (by positivity)
  have hJt_pos : 0 < J_tiny := div_pos hA_pos (by positivity)
  have hJkp1_pos : 0 < J_k_p1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- (1) CRT
    dsimp only [R]; rw [show 2 * A * A = 2 * A ^ 2 by ring, hA_sq]; ring
  · -- (2) Exact contraction
    have hAR : A / (2 * R) = 1 / 2 := by dsimp only [R]; field_simp [hA_pos.ne']
    have hprod : J_tiny ^ (k - 1) * J_k_p1 = L ^ (2 * E₀) * (2 * A) * Real.exp 1 := by
      dsimp only [J_k_p1]; field_simp [(pow_pos hJt_pos (k - 1)).ne']
    have hdiv : 2 * R / (J_tiny ^ (k - 1) * J_k_p1) = L ^ (-2 * E₀) * Real.exp (-1) := by
      rw [hprod]; dsimp only [R]
      rw [show -2 * E₀ = -(2 * E₀) by ring, Real.rpow_neg hL_pos.le, Real.exp_neg]
      field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne', (Real.exp_pos 1).ne']
    rw [hAR, hdiv, Real.sqrt_mul (Real.rpow_nonneg hL_pos.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hL_pos.le, show -2 * E₀ * (1 / 2 : ℝ) = -E₀ by ring]
    have hexp_can : Real.exp (1 / 2) * Real.sqrt (Real.exp (-1)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (1 / 2) * (L ^ (-E₀) * Real.sqrt (Real.exp (-1)))
        = (Real.exp (1 / 2) * Real.sqrt (Real.exp (-1))) * L ^ (-E₀) := by ring
      _ = L ^ (-E₀) := by rw [hexp_can, one_mul]
  · -- (3) Exact algebraic closed form of Lam
    have hk_pow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
      conv_lhs => arg 2; rw [← hk1]
      rw [pow_succ']
    have hA_pow : A ^ (k - 1) = (c_crt / 2) ^ (((k : ℝ) - 1) / 2) * L ^ (((k : ℝ) - 1) / 2) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ k)
      rw [← Real.rpow_natCast A (k - 1), hcast]
      dsimp only [A]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * ((k : ℝ) - 1) = ((k : ℝ) - 1) / 2 by ring,
        show c_crt * L / 2 = (c_crt / 2) * L by ring,
        Real.mul_rpow (by positivity) hL_pos.le]
    have hL_sub : L ^ (((k : ℝ) - 1) / 2) / L ^ (2 * E₀) = L ^ (((k : ℝ) - 1) / 2 - 2 * E₀) :=
      (Real.rpow_sub hL_pos _ _).symm
    dsimp only [Lam, J_k_p1, J_tiny]
    rw [div_pow, mul_pow, mul_pow, hA_pow, hk_pow]
    rw [← hL_sub]
    field_simp [hA_pos.ne', hk_pos.ne', hclam.ne', hlogL_pos.ne',
      (Real.exp_pos 1).ne', (Real.rpow_pos_of_pos hL_pos _).ne']

/-! ## Part V: Exponent-Gap Identity & Two-Sided Cross-Allocation Obstruction -/

/-- **Theorem 2.4a (Exact `k`-Fold Exponent Boost over Equal Allocation)**:
For every `k ≥ 2` and `E₀` with `1 + 4 * E₀ < k`, the boundary-strip AM-GM tapered exponent
`(k - 1) / 2 - 2 E₀` equals **exactly `k` times** the equal-allocation exponent
`(k - 1 - 4 E₀) / (2 k)`, hence is strictly larger. -/
theorem tapered_vs_equal_exponent_gap {k : ℕ} (hk : 2 ≤ k) {E₀ : ℝ}
    (hfeas : 1 + 4 * E₀ < (k : ℝ)) :
    ((k : ℝ) - 1) / 2 - 2 * E₀ = (k : ℝ) * (((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ))) ∧
    ((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ)) < ((k : ℝ) - 1) / 2 - 2 * E₀ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hmul : ((k : ℝ) - 1) / 2 - 2 * E₀ = (k : ℝ) * (((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ))) := by
    field_simp [hk_pos.ne']; ring
  refine ⟨hmul, ?_⟩
  rw [hmul]
  have hpos : 0 < ((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ)) := div_pos (by linarith) (by positivity)
  nlinarith

/-- **Theorem 2.4b (Two-Sided Cross-Allocation `raw_coord_dvd` Failure Counterexample)**:
In the two-sided cross-allocation equation `b_R a_L m n - a_R b_L r s = (b_R - a_R) H`
with determinant `det(w, w') = d (a_R - b_R)` and state product `c = d b_R a_L`,
a returning opposite-side prime `p ∣ b_L` coprime to `c` does NOT satisfy the one-sided
congruence `det(w, w') ≡ -c (mod p)` required by `raw_coord_dvd` / `raw_unique_product`. -/
theorem twosided_cross_allocation_raw_coord_dvd_failure :
    ∃ (p d a_L b_R a_R : ℕ),
      Nat.Prime p ∧ ¬ p ∣ (d * b_R * a_L) ∧
      ((d * ((a_R : ℤ) - (b_R : ℤ)) : ℤ) : ZMod p) ≠ -((d * b_R * a_L : ℕ) : ZMod p) := by
  refine ⟨11, 3 * 5 * 13 * 17, 7, 101, 103, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end GoldbachCircleToolkit.HadicTaperedSlot
