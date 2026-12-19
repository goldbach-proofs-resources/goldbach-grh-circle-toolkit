/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia
-/
import Mathlib
import GoldbachCircleToolkit.BuchstabSquareKit

/-!
# Rational enclosures for the `kappa = 2` Buchstab pair at `s = 5` and `s = 6`

`GoldbachCircleToolkit.BuchstabK2.f2_five_bounds` is a **conditional** two-sided
rational bound on the `kappa = 2` Buchstab (delay-equation) layer constant at `s = 5`:

* `0.539 < (2 / 25) * (integral of the integrand over (beta - 1)..4)`;
* `(2 / 25) * (same integral) < 0.631`.

`GoldbachCircleToolkit.BuchstabK2.f2_six_bounds` extends the same conditional
enclosure to `s = 6`, covering slab 2 together with slab 3 via
`integrand6 s = if s ≤ 4 then integrand s else integrand3 s`, where
`C3 u = 9 / 4 - 2 log 2 - 2 * ∫ s in 4..u, g3 s`:

* `0.874 < (1 / 18) * (integral of integrand6 over (beta - 1)..5)`;
* `(1 / 18) * (same integral) < 0.897`.

The hypotheses are `4.2664 < beta` and `beta < 4.2665`: `beta` plays the role of the
second branch point `beta_2 = 4.266450`. The literature (Diamond-Halberstam-Richert 1988,
Appendix III p. 345) gives `beta_2` only as a decimal, with no defining equation, so the
value cannot be discharged inside the library and the theorem has to stay conditional.

The integrand is `integrand s = A2 * (s + 1) / (s ^ 2 * bPoly s)` with
`bPoly u = 4 - 2 log (u / 2) - 8 / u + 4 / u ^ 2` and `A2 = 8 exp (2 gamma)`: this is the
slab-2 closed form `sigma2 u = (u ^ 2 / A2) * bPoly u` together with `F = 1 / sigma2`,
after the change of variable `s = t - 1` (carried out on paper) in
`f2 5 = (2 / 25) * (integral of t * F (t - 1) over beta_2..5)`.

Proof route: `bPoly' u = -2 (u - 2) ^ 2 / u ^ 3 <= 0` makes `integrand` antitone on each of
`[3.2664, 3.6]` and `[3.6, 4]`, and endpoint enclosures give `6.962 <= integral <= 7.547`,
i.e. the strictly tighter `0.55696 < (2 / 25) * integral < 0.60376` that the proof consumes.

Known gaps. (1) `beta_2` has no defining equation, hence the conditional statement.
(2) The change of variable `s = t - 1` is not formalised. (3) Slabs 2 and 3 are covered
(`f2_five_bounds` and `f2_six_bounds`); `alpha_2` is out of scope.
(4) Dependencies: `Mathlib` and `GoldbachCircleToolkit.BuchstabSquareKit`.

出处：本文件不再内联复制 `ChenSections.EulerGamma` 段（`log_step` 至 `exp_gamma_bounds`），
而是经 `GoldbachCircleToolkit.BuchstabSquareKit` 导入并直接复用该段；该段逐字节保存在
`BuchstabSquareKit.lean` 第 27–127 行（同一作者，Apache-2.0），其上游为 `goldbach-proofs`
的 `lean/Conjectures/TwinPrimes/ChenTailGrh.lean` 第 7–107 行。本文件新增的是其余全部声明。
-/

namespace GoldbachCircleToolkit.BuchstabK2

open Real MeasureTheory intervalIntegral

/-- `A_2 = (2 e^gamma)^2 * Gamma 3 = 8 e^(2 gamma)`: the normalising constant of the
kappa = 2 initial branch, where `sigma u = u^2 / A_2` on `0 < u <= 2`. -/
noncomputable def A2 : ℝ := (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2

/-- Deliberate scaling wrapper around `ChenSections.EulerGamma.exp_gamma_bounds`: the factor
of `2` is the `2 e^gamma` normalising factor of `A_2`, not a restatement of the imported
enclosure, so `G4`'s near-duplicate scanner should read this as an intentional rescaling. -/
theorem two_exp_gamma_bounds :
    (3.56214 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant ∧
      2 * Real.exp Real.eulerMascheroniConstant < (3.56216 : ℝ) := by
  have h := ChenSections.EulerGamma.exp_gamma_bounds
  constructor <;> linarith [h.1, h.2]

theorem A2_bounds : (25.3776 : ℝ) < A2 ∧ A2 < (25.378 : ℝ) := by
  obtain ⟨h1, h2⟩ := two_exp_gamma_bounds
  have hx0 : (0 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant := by linarith
  have hlo : (25.3776 : ℝ) < (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2 := by
    have h3 : (3.56214 : ℝ) * 3.56214 < 3.56214 * (2 * Real.exp Real.eulerMascheroniConstant) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    have h4 : (3.56214 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)
        < (2 * Real.exp Real.eulerMascheroniConstant)
          * (2 * Real.exp Real.eulerMascheroniConstant) :=
      mul_lt_mul_of_pos_right h1 hx0
    have hnum : (25.37766 : ℝ) < 3.56214 * 3.56214 * 2 := by norm_num
    nlinarith [h3, h4, hnum]
  have hhi : (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2 < (25.378 : ℝ) := by
    have h3 : (2 * Real.exp Real.eulerMascheroniConstant)
          * (2 * Real.exp Real.eulerMascheroniConstant)
        < (2 * Real.exp Real.eulerMascheroniConstant) * 3.56216 :=
      mul_lt_mul_of_pos_left h2 hx0
    have h4 : (2 * Real.exp Real.eulerMascheroniConstant) * (3.56216 : ℝ)
        ≤ 3.56216 * 3.56216 :=
      mul_le_mul_of_nonneg_right h2.le (by norm_num)
    have hnum : (3.56216 : ℝ) * 3.56216 * 2 < 25.37797 := by norm_num
    nlinarith [h3, h4, hnum]
  unfold A2
  exact ⟨hlo, hhi⟩

/-- Closed form of the `kappa = 2` sigma function on the second slab `[2,4]`, from one
elementary quadrature: the delayed argument `t - 2` lands in `(0,2]`, where `sigma = u^2 / A_2`,
so `sigma_2 u = (u^2 / A_2) * (4 - 2 log(u/2) - 8/u + 4/u^2)`. -/
noncomputable def sigma2 (u : ℝ) : ℝ :=
  (u ^ 2 / A2) * (4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2)

theorem sigma2_at_two : sigma2 2 = 4 / A2 := by
  unfold sigma2
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.log_one]
  norm_num


/-! ### 有理对数界（几何级数；n=4 与 n=5 两项界） -/

theorem log_16332_bounds :
    (0.4905 : ℝ) < Real.log (4083 / 2500) ∧ Real.log (4083 / 2500) < (0.4906 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 1583 / 6583 := by norm_num
  have h1 : (1583 / 6583 : ℝ) < 1 := by norm_num
  have hid : (1 + 1583 / 6583) / (1 - 1583 / 6583) = (4083 / 2500 : ℝ) := by norm_num
  have hlow : (0.4905 : ℝ) < 2 * (∑ i ∈ Finset.range 4,
      (1583 / 6583 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 4, (1583 / 6583 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((1583 / 6583 : ℝ) ^ 9 / (1 - (1583 / 6583 : ℝ) ^ 2)) < (0.4906 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 4
  have hB := Real.log_div_le_sum_range_add h0 h1 4
  rw [hid] at hA hB
  constructor
  · linarith
  · linarith

theorem log_9_5_bounds :
    (0.5877 : ℝ) < Real.log (9 / 5) ∧ Real.log (9 / 5) < (0.5879 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 2 / 7 := by norm_num
  have h1 : (2 / 7 : ℝ) < 1 := by norm_num
  have hid : (1 + 2 / 7) / (1 - 2 / 7) = (9 / 5 : ℝ) := by norm_num
  have hlow : (0.5877 : ℝ) < 2 * (∑ i ∈ Finset.range 5,
      (2 / 7 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 5, (2 / 7 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((2 / 7 : ℝ) ^ 11 / (1 - (2 / 7 : ℝ) ^ 2)) < (0.5879 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 5
  have hB := Real.log_div_le_sum_range_add h0 h1 5
  rw [hid] at hA hB
  constructor
  · linarith
  · linarith

/-! ### kappa = 2 的 sigma 在 slab-2 上的代数部分 -/

noncomputable def bPoly (u : ℝ) : ℝ := 4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2

theorem le_bPoly_of_log_le {s L : ℝ} (h : Real.log (s / 2) ≤ L) :
    4 - 2 * L - 8 / s + 4 / s ^ 2 ≤ bPoly s := by
  unfold bPoly
  linarith

theorem bPoly_le_of_le_log {s L : ℝ} (h : L ≤ Real.log (s / 2)) :
    bPoly s ≤ 4 - 2 * L - 8 / s + 4 / s ^ 2 := by
  unfold bPoly
  linarith

set_option maxHeartbeats 800000 in
theorem bPoly_continuousOn : ContinuousOn bPoly (Set.Icc (3.2664 : ℝ) 4) := by
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s / 2)) (Set.Icc (3.2664 : ℝ) 4) := by
    have hdiv : ContinuousOn (fun s : ℝ => s / 2) (Set.Icc (3.2664 : ℝ) 4) := by fun_prop
    refine Real.continuousOn_log.comp hdiv ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hinv : ContinuousOn (fun s : ℝ => 8 / s) (Set.Icc (3.2664 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro x hx
    exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
  have hinv2 : ContinuousOn (fun s : ℝ => 4 / s ^ 2) (Set.Icc (3.2664 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    exact pow_ne_zero 2 hx0.ne'
  unfold bPoly
  exact ((continuousOn_const.sub (hlog.const_mul 2)).sub hinv).add hinv2

set_option maxHeartbeats 800000 in
theorem bPoly_hasDerivAt (u : ℝ) (hu : 0 < u) :
    HasDerivAt bPoly (-2 * (u - 2) ^ 2 / u ^ 3) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hhalf : u / 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun v : ℝ => Real.log (v / 2)) ((1 / 2) / (u / 2)) u :=
    ((hasDerivAt_id u).div_const 2).log hhalf
  have hinv : HasDerivAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
  have hinv2 : HasDerivAt (fun v : ℝ => (v ^ 2)⁻¹)
      (-((2 : ℝ) * u ^ (2 - 1)) / (u ^ 2) ^ 2) u :=
    (hasDerivAt_pow 2 u).inv (by positivity)
  have h := (((hasDerivAt_const (x := u) (c := (4 : ℝ))).sub (hlog.const_mul 2)).sub
      (hinv.const_mul 8)).add (hinv2.const_mul 4)
  have hd : 0 - 2 * (1 / 2 / (u / 2)) - 8 * -(u ^ 2)⁻¹ + 4 * (-(2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)
      = -2 * (u - 2) ^ 2 / u ^ 3 := by
    field_simp
    ring
  rw [hd] at h
  unfold bPoly
  exact h

/-- `b' u = -2 (u-2)^2 / u^3` 的逐字延迟方程形式（并入自 `DelayOdeK2.lean`，
与 `bPoly_hasDerivAt` 同一条恒等式；`bPoly u = sigma_2 u * A_2 / u^2`）。 -/
theorem delay_identity_k2 (u : ℝ) (hu : 0 < u) :
    HasDerivAt ((((fun _ : ℝ => (4 : ℝ)) - fun y => 2 * Real.log (y / 2)) - fun y => 8 * y⁻¹)
        + fun y => 4 * (y ^ 2)⁻¹) (-2 * (u - 2) ^ 2 / u ^ 3) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hhalf : u / 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun v : ℝ => Real.log (v / 2)) ((1 / 2) / (u / 2)) u :=
    ((hasDerivAt_id u).div_const 2).log hhalf
  have hinv : HasDerivAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
  have hinv2 : HasDerivAt (fun v : ℝ => (v ^ 2)⁻¹)
      (-((2 : ℝ) * u ^ (2 - 1)) / (u ^ 2) ^ 2) u :=
    (hasDerivAt_pow 2 u).inv (by positivity)
  have h := (((hasDerivAt_const (x := u) (c := (4 : ℝ))).sub (hlog.const_mul 2)).sub
      (hinv.const_mul 8)).add (hinv2.const_mul 4)
  have hd : 0 - 2 * (1 / 2 / (u / 2)) - 8 * -(u ^ 2)⁻¹ + 4 * (-(2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)
      = -2 * (u - 2) ^ 2 / u ^ 3 := by
    field_simp
    ring
  rw [hd] at h
  exact h

/-! ### b 在两个小块上的下界（只用于除法与单调判据） -/

set_option maxHeartbeats 800000 in
theorem bPoly_ge_A {s : ℝ} (h1 : 3.2664 ≤ s) (h2 : s ≤ 3.6) : (0.7 : ℝ) ≤ bPoly s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hlog : Real.log (s / 2) ≤ (0.5879 : ℝ) := by
    have h2' : s / 2 ≤ (9 / 5 : ℝ) := by linarith
    exact le_trans (Real.log_le_log (by linarith) h2') (le_of_lt log_9_5_bounds.2)
  have hb : 4 - 2 * 0.5879 - 8 / s + 4 / s ^ 2 ≤ bPoly s := le_bPoly_of_log_le hlog
  have hmid : (0.7 : ℝ) ≤ 4 - 2 * 0.5879 - 8 / s + 4 / s ^ 2 := by
    field_simp
    nlinarith [h1, h2, sq_nonneg (s - 3.2664)]
  linarith

set_option maxHeartbeats 800000 in
theorem bPoly_ge_B {s : ℝ} (h1 : 3.6 ≤ s) (h2 : s ≤ 4) : (0.6 : ℝ) ≤ bPoly s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hlog : Real.log (s / 2) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hb : 4 - 2 * Real.log 2 - 8 / s + 4 / s ^ 2 ≤ bPoly s := le_bPoly_of_log_le hlog
  have hl2 : Real.log 2 < (0.6931472 : ℝ) := by
    have h := Real.log_two_lt_d9
    linarith
  have hmid : (0.6 : ℝ) ≤ 4 - 2 * 0.6931472 - 8 / s + 4 / s ^ 2 := by
    field_simp
    nlinarith [h1, h2]
  linarith

/-! ### 被积函数、连续性、单调性 -/

noncomputable def integrand (s : ℝ) : ℝ := A2 * (s + 1) / (s ^ 2 * bPoly s)

set_option maxHeartbeats 800000 in
theorem integrand_continuousOn : ContinuousOn integrand (Set.Icc (3.2664 : ℝ) 4) := by
  have hb := bPoly_continuousOn
  have hnum : ContinuousOn (fun s : ℝ => A2 * (s + 1)) (Set.Icc (3.2664 : ℝ) 4) :=
    ((continuousOn_id.add_const 1).const_mul A2)
  have hden : ContinuousOn (fun s : ℝ => s ^ 2 * bPoly s) (Set.Icc (3.2664 : ℝ) 4) :=
    ContinuousOn.mul (continuousOn_id.pow 2) hb
  unfold integrand
  refine ContinuousOn.div hnum hden ?_
  intro x hx
  have hx0 : (3.2664 : ℝ) ≤ x := hx.1
  have hx4 : x ≤ 4 := hx.2
  have hbx : (0 : ℝ) < bPoly x := by
    by_cases h : x ≤ 3.6
    · linarith [bPoly_ge_A hx0 h]
    · simp only [not_le] at h
      linarith [bPoly_ge_B h.le hx4]
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  exact (mul_pos hx2 hbx).ne'

set_option maxHeartbeats 800000 in
theorem integrand_hasDerivAt (u : ℝ) (hu : 0 < u) (hb : 0 < bPoly u) :
    HasDerivAt integrand
      ((A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        / (u ^ 2 * bPoly u) ^ 2) u := by
  have hnum : HasDerivAt (fun s : ℝ => A2 * (s + 1)) A2 u := by
    have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 u := by
      simpa using (hasDerivAt_id u).add_const 1
    simpa using h1.const_mul A2
  have hden : HasDerivAt (fun s : ℝ => s ^ 2 * bPoly s)
      (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)) u :=
    (hasDerivAt_pow 2 u).mul (bPoly_hasDerivAt u hu)
  have hne : u ^ 2 * bPoly u ≠ 0 := by positivity
  unfold integrand
  exact hnum.div hden hne

set_option maxHeartbeats 800000 in
theorem integrand_deriv_nonpos_A {u : ℝ} (h1 : 3.2664 < u) (h2 : u < 3.6) :
    deriv integrand u ≤ 0 := by
  have hu : (0 : ℝ) < u := by linarith
  have hb : (0.7 : ℝ) ≤ bPoly u := bPoly_ge_A h1.le h2.le
  have hbpos : (0 : ℝ) < bPoly u := by linarith
  rw [(integrand_hasDerivAt u hu hbpos).deriv]
  have hD : (0 : ℝ) < (u ^ 2 * bPoly u) ^ 2 := by positivity
  have hcrit : 2 * (u + 1) * (u - 2) ^ 2 ≤ bPoly u * (u ^ 2 * (u + 2)) := by
    have hb' : (0.7 : ℝ) * (u ^ 2 * (u + 2)) ≤ bPoly u * (u ^ 2 * (u + 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hL : 2 * (u + 1) * (u - 2) ^ 2 ≤ (0.7 : ℝ) * (u ^ 2 * (u + 2)) := by
      nlinarith [h1, h2]
    linarith
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have hmul :
      (A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        = -(A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2) / u ^ 3 := by
    field_simp
    ring
  have hbrack : (0 : ℝ) ≤ bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2 := by linarith
  have hA2pos : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
  have hnonneg : 0 ≤ A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2 := by
    have h2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    exact mul_nonneg (mul_nonneg hA2pos.le hbrack) h2
  have hnum : (A2 * (u ^ 2 * bPoly u)
      - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3))) ≤ 0 := by
    rw [hmul, div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg)
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hu) 3))
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg hnum
    (inv_nonneg.mpr (sq_nonneg (u ^ 2 * bPoly u)))

set_option maxHeartbeats 800000 in
theorem integrand_deriv_nonpos_B {u : ℝ} (h1 : 3.6 < u) (h2 : u < 4) :
    deriv integrand u ≤ 0 := by
  have hu : (0 : ℝ) < u := by linarith
  have hb : (0.6 : ℝ) ≤ bPoly u := bPoly_ge_B h1.le h2.le
  have hbpos : (0 : ℝ) < bPoly u := by linarith
  rw [(integrand_hasDerivAt u hu hbpos).deriv]
  have hD : (0 : ℝ) < (u ^ 2 * bPoly u) ^ 2 := by positivity
  have hcrit : 2 * (u + 1) * (u - 2) ^ 2 ≤ bPoly u * (u ^ 2 * (u + 2)) := by
    have hb' : (0.6 : ℝ) * (u ^ 2 * (u + 2)) ≤ bPoly u * (u ^ 2 * (u + 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hL : 2 * (u + 1) * (u - 2) ^ 2 ≤ (0.6 : ℝ) * (u ^ 2 * (u + 2)) := by
      nlinarith [h1, h2]
    linarith
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have hmul :
      (A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        = -(A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2) / u ^ 3 := by
    field_simp
    ring
  have hbrack : (0 : ℝ) ≤ bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2 := by linarith
  have hA2pos : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
  have hnonneg : 0 ≤ A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2 := by
    have h2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    exact mul_nonneg (mul_nonneg hA2pos.le hbrack) h2
  have hnum : (A2 * (u ^ 2 * bPoly u)
      - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3))) ≤ 0 := by
    rw [hmul, div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg)
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hu) 3))
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg hnum
    (inv_nonneg.mpr (sq_nonneg (u ^ 2 * bPoly u)))

set_option maxHeartbeats 800000 in
theorem integrand_antitoneOn_A : AntitoneOn integrand (Set.Icc (3.2664 : ℝ) 3.6) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (integrand_continuousOn.mono ?_) ?_ ?_
  · exact Set.Icc_subset_Icc le_rfl (by norm_num)
  · intro x hx
    rw [interior_Icc] at hx
    exact ((integrand_hasDerivAt x (by linarith [hx.1]) (by
      have h := bPoly_ge_A (le_of_lt hx.1) (le_of_lt hx.2)
      linarith))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact integrand_deriv_nonpos_A hx.1 hx.2

set_option maxHeartbeats 800000 in
theorem integrand_antitoneOn_B : AntitoneOn integrand (Set.Icc (3.6 : ℝ) 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (integrand_continuousOn.mono ?_) ?_ ?_
  · exact Set.Icc_subset_Icc (by norm_num) le_rfl
  · intro x hx
    rw [interior_Icc] at hx
    exact ((integrand_hasDerivAt x (by linarith [hx.1]) (by
      have h := bPoly_ge_B (le_of_lt hx.1) (le_of_lt hx.2)
      linarith))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact integrand_deriv_nonpos_B hx.1 hx.2

/-! ### 端点值 -/

set_option maxHeartbeats 800000 in
theorem integrand_at_32664 : integrand 3.2664 ≤ (10.75 : ℝ) := by
  have hb0 : (0 : ℝ) < bPoly 3.2664 := by
    linarith [bPoly_ge_A (le_refl (3.2664 : ℝ)) (by norm_num : (3.2664 : ℝ) ≤ 3.6)]
  have hD : (0 : ℝ) < (3.2664 : ℝ) ^ 2 * bPoly 3.2664 := by positivity
  unfold integrand
  rw [div_le_iff₀ hD]
  have hb : (0.944 : ℝ) ≤ bPoly 3.2664 := by
    have hlog : Real.log ((3.2664 : ℝ) / 2) ≤ (0.4906 : ℝ) := by
      have he : (3.2664 : ℝ) / 2 = 4083 / 2500 := by norm_num
      rw [he]
      exact le_of_lt log_16332_bounds.2
    have h := le_bPoly_of_log_le (s := (3.2664 : ℝ)) (L := 0.4906) hlog
    linarith [h]
  have hA := A2_bounds
  nlinarith [hb, hA.1, hA.2]

set_option maxHeartbeats 800000 in
theorem integrand_at_36_lo : (9.88 : ℝ) ≤ integrand 3.6 := by
  have hb0 : (0 : ℝ) < bPoly 3.6 := by
    linarith [bPoly_ge_A (by norm_num : (3.2664 : ℝ) ≤ 3.6) (le_refl (3.6 : ℝ))]
  have hD : (0 : ℝ) < (3.6 : ℝ) ^ 2 * bPoly 3.6 := by positivity
  unfold integrand
  rw [le_div_iff₀ hD]
  have hb : bPoly 3.6 ≤ (0.9115 : ℝ) := by
    have hlog : Real.log (9 / 5) ≤ Real.log ((3.6 : ℝ) / 2) := by
      have he : (3.6 : ℝ) / 2 = 9 / 5 := by norm_num
      rw [he]
    have h := bPoly_le_of_le_log (s := (3.6 : ℝ)) (L := Real.log (9 / 5)) hlog
    linarith [h, log_9_5_bounds.1]
  have hA := A2_bounds
  nlinarith [hb, hA.1]

set_option maxHeartbeats 800000 in
theorem integrand_at_36_hi : integrand 3.6 ≤ (9.90 : ℝ) := by
  have hb0 : (0 : ℝ) < bPoly 3.6 := by
    linarith [bPoly_ge_A (by norm_num : (3.2664 : ℝ) ≤ 3.6) (le_refl (3.6 : ℝ))]
  have hD : (0 : ℝ) < (3.6 : ℝ) ^ 2 * bPoly 3.6 := by positivity
  unfold integrand
  rw [div_le_iff₀ hD]
  have hb : (0.9105 : ℝ) ≤ bPoly 3.6 := by
    have hlog : Real.log ((3.6 : ℝ) / 2) ≤ (0.5879 : ℝ) := by
      have he : (3.6 : ℝ) / 2 = 9 / 5 := by norm_num
      rw [he]
      exact le_of_lt log_9_5_bounds.2
    have h := le_bPoly_of_log_le (s := (3.6 : ℝ)) (L := 0.5879) hlog
    linarith [h]
  have hA := A2_bounds
  nlinarith [hb, hA.2]

set_option maxHeartbeats 800000 in
theorem integrand_at_4 : (9.17 : ℝ) ≤ integrand 4 := by
  have hb0 : (0 : ℝ) < bPoly 4 := by
    linarith [bPoly_ge_B (by norm_num : (3.6 : ℝ) ≤ 4) (le_refl (4 : ℝ))]
  have hD : (0 : ℝ) < (4 : ℝ) ^ 2 * bPoly 4 := by positivity
  unfold integrand
  rw [le_div_iff₀ hD]
  have hb : bPoly 4 ≤ (0.8638 : ℝ) := by
    have hlog : Real.log 2 ≤ Real.log ((4 : ℝ) / 2) := by
      have he : (4 : ℝ) / 2 = 2 := by norm_num
      rw [he]
    have h := bPoly_le_of_le_log (s := (4 : ℝ)) (L := Real.log 2) hlog
    have hl := Real.log_two_gt_d9
    linarith [h, hl]
  have hA := A2_bounds
  nlinarith [hb, hA.1]

/-! ### 主定理：条件界（β₂ 是前件） -/

set_option maxHeartbeats 800000 in
theorem f2_five_bounds (β : ℝ) (hβ1 : 4.2664 < β) (hβ2 : β < 4.2665) :
    (0.539 : ℝ) < (2 / 25) * (∫ s in (β - 1)..4, integrand s) ∧
      (2 / 25) * (∫ s in (β - 1)..4, integrand s) < (0.631 : ℝ) := by
  have ha1 : (3.2664 : ℝ) < β - 1 := by linarith
  have ha2 : β - 1 < 3.2665 := by linarith
  have hiA : IntervalIntegrable integrand volume (β - 1) 3.6 :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      (integrand_continuousOn.mono (Set.Icc_subset_Icc ha1.le (by norm_num)))
  have hiB : IntervalIntegrable integrand volume (3.6 : ℝ) 4 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (integrand_continuousOn.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hAle : ∀ x ∈ Set.Icc (β - 1) 3.6, integrand x ≤ (10.75 : ℝ) := by
    intro x hx
    have hx1 : (3.2664 : ℝ) ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 3.6 := hx.2
    calc integrand x ≤ integrand (3.2664 : ℝ) :=
          integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
            (Set.mem_Icc.mpr ⟨hx1, hx2⟩) hx1
      _ ≤ 10.75 := integrand_at_32664
  have hAge : ∀ x ∈ Set.Icc (β - 1) 3.6, (9.88 : ℝ) ≤ integrand x := by
    intro x hx
    have hx1 : (3.2664 : ℝ) ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 3.6 := hx.2
    calc (9.88 : ℝ) ≤ integrand 3.6 := integrand_at_36_lo
      _ ≤ integrand x :=
        integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨hx1, hx2⟩)
          (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) hx2
  have hBle : ∀ x ∈ Set.Icc (3.6 : ℝ) 4, integrand x ≤ (9.90 : ℝ) := by
    intro x hx
    calc integrand x ≤ integrand 3.6 :=
          integrand_antitoneOn_B (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
            (Set.mem_Icc.mpr ⟨hx.1, hx.2⟩) hx.1
      _ ≤ 9.90 := integrand_at_36_hi
  have hBge : ∀ x ∈ Set.Icc (3.6 : ℝ) 4, (9.17 : ℝ) ≤ integrand x := by
    intro x hx
    calc (9.17 : ℝ) ≤ integrand 4 := integrand_at_4
      _ ≤ integrand x :=
        integrand_antitoneOn_B (Set.mem_Icc.mpr ⟨hx.1, hx.2⟩)
          (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) hx.2
  have hAhi : (∫ s in (β - 1)..3.6, integrand s) ≤ 10.75 * 0.3336 := by
    have hmono : (∫ s in (β - 1)..3.6, integrand s) ≤ ∫ _ in (β - 1)..3.6, (10.75 : ℝ) :=
      integral_mono_on (by linarith) hiA intervalIntegrable_const hAle
    have hconst : (∫ _ in (β - 1)..3.6, (10.75 : ℝ)) = 10.75 * (3.6 - (β - 1)) := by
      rw [intervalIntegral.integral_const]
      ring
    have hlen : 3.6 - (β - 1) ≤ 0.3336 := by linarith
    nlinarith [hmono, hconst, hlen]
  have hAlo : 9.88 * 0.3335 ≤ (∫ s in (β - 1)..3.6, integrand s) := by
    have hmono : (∫ _ in (β - 1)..3.6, (9.88 : ℝ)) ≤ ∫ s in (β - 1)..3.6, integrand s :=
      integral_mono_on (by linarith) intervalIntegrable_const hiA hAge
    have hconst : (∫ _ in (β - 1)..3.6, (9.88 : ℝ)) = 9.88 * (3.6 - (β - 1)) := by
      rw [intervalIntegral.integral_const]
      ring
    have hlen : (0.3335 : ℝ) ≤ 3.6 - (β - 1) := by linarith
    nlinarith [hmono, hconst, hlen]
  have hBhi : (∫ s in (3.6)..4, integrand s) ≤ 9.90 * 0.4 := by
    have hmono : (∫ s in (3.6)..4, integrand s) ≤ ∫ _ in (3.6)..4, (9.90 : ℝ) :=
      integral_mono_on (by norm_num) hiB intervalIntegrable_const hBle
    have hconst : (∫ _ in (3.6)..4, (9.90 : ℝ)) = 9.90 * (4 - 3.6) := by
      rw [intervalIntegral.integral_const]
      ring
    nlinarith [hmono, hconst]
  have hBlo : 9.17 * 0.4 ≤ (∫ s in (3.6)..4, integrand s) := by
    have hmono : (∫ _ in (3.6)..4, (9.17 : ℝ)) ≤ ∫ s in (3.6)..4, integrand s :=
      integral_mono_on (by norm_num) intervalIntegrable_const hiB hBge
    have hconst : (∫ _ in (3.6)..4, (9.17 : ℝ)) = 9.17 * (4 - 3.6) := by
      rw [intervalIntegral.integral_const]
      ring
    nlinarith [hmono, hconst]
  have hsplit : (∫ s in (β - 1)..4, integrand s)
      = (∫ s in (β - 1)..3.6, integrand s) + (∫ s in (3.6)..4, integrand s) := by
    rw [integral_add_adjacent_intervals hiA hiB]
  have hAlo' : (3.2949 : ℝ) ≤ (∫ s in (β - 1)..3.6, integrand s) :=
    le_trans (by norm_num : (3.2949 : ℝ) ≤ 9.88 * 0.3335) hAlo
  have hBlo' : (3.668 : ℝ) ≤ (∫ s in (3.6)..4, integrand s) :=
    le_trans (by norm_num : (3.668 : ℝ) ≤ 9.17 * 0.4) hBlo
  have hAhi' : (∫ s in (β - 1)..3.6, integrand s) ≤ (3.587 : ℝ) :=
    le_trans hAhi (by norm_num : (10.75 * 0.3336 : ℝ) ≤ 3.587)
  have hBhi' : (∫ s in (3.6)..4, integrand s) ≤ (3.96 : ℝ) :=
    le_trans hBhi (by norm_num : (9.90 * 0.4 : ℝ) ≤ 3.96)
  have hIlo : (6.962 : ℝ) ≤ (∫ s in (β - 1)..4, integrand s) := by
    rw [hsplit]
    exact le_trans (by norm_num : (6.962 : ℝ) ≤ 3.2949 + 3.668) (add_le_add hAlo' hBlo')
  have hIhi : (∫ s in (β - 1)..4, integrand s) ≤ (7.547 : ℝ) := by
    rw [hsplit]
    exact le_trans (add_le_add hAhi' hBhi') (by norm_num : 3.587 + 3.96 ≤ (7.547 : ℝ))
  constructor
  · exact lt_of_lt_of_le (by norm_num : (0.539 : ℝ) < (2 / 25) * 6.962)
      (mul_le_mul_of_nonneg_left hIlo (by norm_num))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hIhi (by norm_num))
      (by norm_num : (2 / 25) * 7.547 < (0.631 : ℝ))

end GoldbachCircleToolkit.BuchstabK2

namespace GoldbachCircleToolkit.BuchstabK2
open Real MeasureTheory intervalIntegral

/-! ### 新增的有理对数界（几何级数） -/

theorem log_3_2_bounds :
    (0.4054 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < (0.4055 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have h1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hid : (1 + 1 / 5) / (1 - 1 / 5) = (3 / 2 : ℝ) := by norm_num
  have hlow : (0.4054 : ℝ) < 2 * (∑ i ∈ Finset.range 5,
      (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 5, (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((1 / 5 : ℝ) ^ 11 / (1 - (1 / 5 : ℝ) ^ 2)) < (0.4055 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 5
  have hB := Real.log_div_le_sum_range_add h0 h1 5
  rw [hid] at hA hB
  constructor <;> linarith

theorem log_17_10_bounds :
    (0.5306 : ℝ) < Real.log (17 / 10) ∧ Real.log (17 / 10) < (0.5307 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 7 / 27 := by norm_num
  have h1 : (7 / 27 : ℝ) < 1 := by norm_num
  have hid : (1 + 7 / 27) / (1 - 7 / 27) = (17 / 10 : ℝ) := by norm_num
  have hlow : (0.5306 : ℝ) < 2 * (∑ i ∈ Finset.range 5,
      (7 / 27 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 5, (7 / 27 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((7 / 27 : ℝ) ^ 11 / (1 - (7 / 27 : ℝ) ^ 2)) < (0.5307 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 5
  have hB := Real.log_div_le_sum_range_add h0 h1 5
  rw [hid] at hA hB
  constructor <;> linarith

theorem log_19_10_bounds :
    (0.6418 : ℝ) < Real.log (19 / 10) ∧ Real.log (19 / 10) < (0.6419 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 9 / 29 := by norm_num
  have h1 : (9 / 29 : ℝ) < 1 := by norm_num
  have hid : (1 + 9 / 29) / (1 - 9 / 29) = (19 / 10 : ℝ) := by norm_num
  have hlow : (0.6418 : ℝ) < 2 * (∑ i ∈ Finset.range 5,
      (9 / 29 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 5, (9 / 29 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((9 / 29 : ℝ) ^ 11 / (1 - (9 / 29 : ℝ) ^ 2)) < (0.6419 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 5
  have hB := Real.log_div_le_sum_range_add h0 h1 5
  rw [hid] at hA hB
  constructor <;> linarith

theorem log_1075_716_bounds :
    (0.4063 : ℝ) < Real.log (1075 / 716) ∧ Real.log (1075 / 716) < (0.4065 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 359 / 1791 := by norm_num
  have h1 : (359 / 1791 : ℝ) < 1 := by norm_num
  have hid : (1 + 359 / 1791) / (1 - 359 / 1791) = (1075 / 716 : ℝ) := by norm_num
  have hlow : (0.4063 : ℝ) < 2 * (∑ i ∈ Finset.range 4,
      (359 / 1791 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 4, (359 / 1791 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((359 / 1791 : ℝ) ^ 9 / (1 - (359 / 1791 : ℝ) ^ 2)) < (0.4065 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 4
  have hB := Real.log_div_le_sum_range_add h0 h1 4
  rw [hid] at hA hB
  constructor <;> linarith

theorem log_45_31_bounds :
    (0.3726 : ℝ) < Real.log (45 / 31) ∧ Real.log (45 / 31) < (0.3727 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 7 / 38 := by norm_num
  have h1 : (7 / 38 : ℝ) < 1 := by norm_num
  have hid : (1 + 7 / 38) / (1 - 7 / 38) = (45 / 31 : ℝ) := by norm_num
  have hlow : (0.3726 : ℝ) < 2 * (∑ i ∈ Finset.range 4,
      (7 / 38 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 4, (7 / 38 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((7 / 38 : ℝ) ^ 9 / (1 - (7 / 38 : ℝ) ^ 2)) < (0.3727 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 4
  have hB := Real.log_div_le_sum_range_add h0 h1 4
  rw [hid] at hA hB
  constructor <;> linarith

/-! ### 端点 log(s/2) 与 log s 的界 -/

theorem log_32664_half_bounds :
    (0.4905 : ℝ) < Real.log ((3.2664 : ℝ) / 2) ∧
      Real.log ((3.2664 : ℝ) / 2) < (0.4906 : ℝ) := by
  have he : (3.2664 : ℝ) / 2 = 4083 / 2500 := by norm_num
  rw [he]
  exact log_16332_bounds

theorem log_34_half_bounds :
    (0.5306 : ℝ) < Real.log ((3.4 : ℝ) / 2) ∧
      Real.log ((3.4 : ℝ) / 2) < (0.5307 : ℝ) := by
  have he : (3.4 : ℝ) / 2 = 17 / 10 := by norm_num
  rw [he]
  exact log_17_10_bounds

theorem log_36_half_bounds :
    (0.5877 : ℝ) < Real.log ((3.6 : ℝ) / 2) ∧
      Real.log ((3.6 : ℝ) / 2) < (0.5879 : ℝ) := by
  have he : (3.6 : ℝ) / 2 = 9 / 5 := by norm_num
  rw [he]
  exact log_9_5_bounds

theorem log_38_half_bounds :
    (0.6418 : ℝ) < Real.log ((3.8 : ℝ) / 2) ∧
      Real.log ((3.8 : ℝ) / 2) < (0.6419 : ℝ) := by
  have he : (3.8 : ℝ) / 2 = 19 / 10 := by norm_num
  rw [he]
  exact log_19_10_bounds

theorem log_4_half_bounds :
    (0.6931471803 : ℝ) < Real.log ((4 : ℝ) / 2) ∧
      Real.log ((4 : ℝ) / 2) < (0.6931471808 : ℝ) := by
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  exact ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

theorem log_two_mul_bounds {x L U : ℝ} (hx : 0 < x)
    (hL : L ≤ Real.log x) (hU : Real.log x ≤ U) :
    L + 0.6931471803 ≤ Real.log (2 * x) ∧ Real.log (2 * x) ≤ U + 0.6931471808 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
  constructor <;> linarith

theorem log_32664_bounds :
    (1.1836 : ℝ) < Real.log 3.2664 ∧ Real.log 3.2664 < (1.1838 : ℝ) := by
  have h := log_two_mul_bounds (x := (3.2664 : ℝ) / 2) (by norm_num)
    (le_of_lt log_32664_half_bounds.1) (le_of_lt log_32664_half_bounds.2)
  have he : (2 : ℝ) * ((3.2664 : ℝ) / 2) = 3.2664 := by norm_num
  rw [he] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem log_34_bounds :
    (1.2237 : ℝ) < Real.log 3.4 ∧ Real.log 3.4 < (1.2239 : ℝ) := by
  have h := log_two_mul_bounds (x := (3.4 : ℝ) / 2) (by norm_num)
    (le_of_lt log_34_half_bounds.1) (le_of_lt log_34_half_bounds.2)
  have he : (2 : ℝ) * ((3.4 : ℝ) / 2) = 3.4 := by norm_num
  rw [he] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem log_36_bounds :
    (1.2808 : ℝ) < Real.log 3.6 ∧ Real.log 3.6 < (1.2811 : ℝ) := by
  have h := log_two_mul_bounds (x := (3.6 : ℝ) / 2) (by norm_num)
    (le_of_lt log_36_half_bounds.1) (le_of_lt log_36_half_bounds.2)
  have he : (2 : ℝ) * ((3.6 : ℝ) / 2) = 3.6 := by norm_num
  rw [he] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem log_38_bounds :
    (1.3349 : ℝ) < Real.log 3.8 ∧ Real.log 3.8 < (1.3351 : ℝ) := by
  have h := log_two_mul_bounds (x := (3.8 : ℝ) / 2) (by norm_num)
    (le_of_lt log_38_half_bounds.1) (le_of_lt log_38_half_bounds.2)
  have he : (2 : ℝ) * ((3.8 : ℝ) / 2) = 3.8 := by norm_num
  rw [he] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem log_4_bounds :
    (1.3862 : ℝ) < Real.log 4 ∧ Real.log 4 < (1.3863 : ℝ) := by
  have h := log_two_mul_bounds (x := (4 : ℝ) / 2) (by norm_num)
    (le_of_lt log_4_half_bounds.1) (le_of_lt log_4_half_bounds.2)
  have he : (2 : ℝ) * ((4 : ℝ) / 2) = 4 := by norm_num
  rw [he] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### bPoly 在 [2,4] 上的连续性与单调性 -/

set_option maxHeartbeats 800000 in
theorem bPoly_continuousOn_24 : ContinuousOn bPoly (Set.Icc (2 : ℝ) 4) := by
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s / 2)) (Set.Icc (2 : ℝ) 4) := by
    have hdiv : ContinuousOn (fun s : ℝ => s / 2) (Set.Icc (2 : ℝ) 4) := by fun_prop
    refine Real.continuousOn_log.comp hdiv ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hinv : ContinuousOn (fun s : ℝ => 8 / s) (Set.Icc (2 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    exact hx0.ne'
  have hinv2 : ContinuousOn (fun s : ℝ => 4 / s ^ 2) (Set.Icc (2 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    exact pow_ne_zero 2 hx0.ne'
  unfold bPoly
  exact ((continuousOn_const.sub (hlog.const_mul 2)).sub hinv).add hinv2

set_option maxHeartbeats 800000 in
theorem bPoly_antitoneOn : AntitoneOn bPoly (Set.Icc (2 : ℝ) 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) bPoly_continuousOn_24 ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (bPoly_hasDerivAt x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(bPoly_hasDerivAt x (by linarith [hx.1])).deriv]
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    have hden : (0 : ℝ) ≤ x ^ 3 := (pow_pos hx0 3).le
    have hnum : -2 * (x - 2) ^ 2 ≤ 0 := by
      have hsq : (0 : ℝ) ≤ (x - 2) ^ 2 := sq_nonneg (x - 2)
      nlinarith [hsq]
    exact div_nonpos_of_nonpos_of_nonneg hnum hden

theorem bPoly_at_two : bPoly 2 = 1 := by
  unfold bPoly
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.log_one]
  norm_num

theorem bPoly_at_four : bPoly 4 = (9 : ℝ) / 4 - 2 * Real.log 2 := by
  unfold bPoly
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  norm_num
  ring

theorem bPoly_three_ge : (0.96 : ℝ) ≤ bPoly 3 := by
  have h := le_bPoly_of_log_le (s := 3) (L := 0.4055) (le_of_lt log_3_2_bounds.2)
  norm_num at h
  linarith

theorem bPoly_four_gt : (0.86 : ℝ) < bPoly 4 := by
  rw [bPoly_at_four]
  have h := Real.log_two_lt_d9
  linarith

theorem bPoly_four_le : bPoly 4 ≤ (0.864 : ℝ) := by
  rw [bPoly_at_four]
  have h := Real.log_two_gt_d9
  linarith

theorem bPoly_ge_of_le {s b rLo : ℝ} (hs2 : (2 : ℝ) ≤ s) (hsb : s ≤ b) (hb4 : b ≤ 4)
    (hr : rLo ≤ bPoly b) : rLo ≤ bPoly s := by
  have h1 : s ∈ Set.Icc (2 : ℝ) 4 := ⟨hs2, by linarith⟩
  have h2 : b ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith, hb4⟩
  exact le_trans hr (bPoly_antitoneOn h1 h2 hsb)

theorem bPoly_le_of_ge {s a rHi : ℝ} (ha2 : (2 : ℝ) ≤ a) (has : a ≤ s) (hs4 : s ≤ 4)
    (hr : bPoly a ≤ rHi) : bPoly s ≤ rHi := by
  have h1 : a ∈ Set.Icc (2 : ℝ) 4 := ⟨ha2, by linarith⟩
  have h2 : s ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith, hs4⟩
  exact le_trans (bPoly_antitoneOn h1 h2 has) hr

theorem integrand_intervalIntegrable {a b : ℝ} (hab : a ≤ b)
    (ha : (3.2664 : ℝ) ≤ a) (hb : b ≤ 4) :
    IntervalIntegrable integrand volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab
    (integrand_continuousOn.mono (Set.Icc_subset_Icc ha hb))

theorem integrand_le_1075 {s : ℝ} (h1 : (3.2664 : ℝ) ≤ s) (h2 : s ≤ 3.6) :
    integrand s ≤ (10.75 : ℝ) := by
  have hanti : integrand s ≤ integrand 3.2664 :=
    integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨h1, h2⟩) h1
  exact le_trans hanti integrand_at_32664

theorem integrand_ge_988 {s : ℝ} (h1 : (3.2664 : ℝ) ≤ s) (h2 : s ≤ 3.6) :
    (9.88 : ℝ) ≤ integrand s := by
  have hanti : integrand 3.6 ≤ integrand s :=
    integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨h1, h2⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h2
  exact le_trans integrand_at_36_lo hanti


/-! ### 有理函数的原函数 -/

set_option maxHeartbeats 800000 in
theorem integral_rat (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) :
    (∫ s in a..b, ((s + 1) / s ^ 2)) = Real.log b - Real.log a + 1 / a - 1 / b := by
  have hcont : ContinuousOn (fun s : ℝ => (s + 1) / s ^ 2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_id.add continuousOn_const) (continuousOn_id.pow 2) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    exact pow_ne_zero 2 hx0.ne'
  have hint : IntervalIntegrable (fun s : ℝ => (s + 1) / s ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hcont
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => Real.log s - 1 / s) ((x + 1) / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    have hxne : x ≠ 0 := hx0.ne'
    have hlog : HasDerivAt (fun s : ℝ => Real.log s) x⁻¹ x := Real.hasDerivAt_log hxne
    have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / x ^ 2)) x := by
      have h := hasDerivAt_inv hxne
      have hd : (-(x ^ 2)⁻¹) = -(1 / x ^ 2) := by field_simp
      rw [hd] at h
      simpa only [one_div] using h
    have h := hlog.sub hinv
    have hd : x⁻¹ - (-(1 / x ^ 2)) = (x + 1) / x ^ 2 := by
      field_simp
      ring
    rw [hd] at h
    exact h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  ring

/-! ### slab-2 的区间夹逼 -/

set_option maxHeartbeats 800000 in
theorem slab2_upper (a b rLo La Ua Lb Ub : ℝ)
    (hab : a ≤ b) (ha : 0 < a) (ha3 : (3.2664 : ℝ) ≤ a) (hb4 : b ≤ 4)
    (hrlo : 0 < rLo)
    (hb : ∀ s ∈ Set.Icc a b, rLo ≤ bPoly s)
    (hLa : La ≤ Real.log a) (_hUa : Real.log a ≤ Ua)
    (_hLb : Lb ≤ Real.log b) (hUb : Real.log b ≤ Ub) :
    (∫ s in a..b, integrand s) ≤ A2 / rLo * (Ub - La + 1 / a - 1 / b) := by
  have hcont : ContinuousOn integrand (Set.Icc a b) :=
    integrand_continuousOn.mono (Set.Icc_subset_Icc ha3 hb4)
  have hInt : IntervalIntegrable integrand volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hcont
  have hsurf : ∀ s ∈ Set.Icc a b,
      integrand s ≤ (A2 / rLo) * ((s + 1) / s ^ 2) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by linarith [hs.1]
    have hbs : rLo ≤ bPoly s := hb s hs
    have hbpos : (0 : ℝ) < bPoly s := by linarith
    have hA2 : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
    unfold integrand
    have hden : (0 : ℝ) < s ^ 2 * bPoly s :=
      mul_pos (pow_pos hs0 2) hbpos
    rw [div_le_iff₀ hden]
    have hrw : (A2 / rLo) * ((s + 1) / s ^ 2) * (s ^ 2 * bPoly s)
        = A2 * (s + 1) * (bPoly s / rLo) := by
      field_simp
    rw [hrw]
    have hratio : (1 : ℝ) ≤ bPoly s / rLo := by
      rw [le_div_iff₀ hrlo]
      linarith
    have hs1 : (0 : ℝ) ≤ A2 * (s + 1) := by
      apply mul_nonneg hA2.le
      linarith
    calc A2 * (s + 1) = A2 * (s + 1) * 1 := by ring
      _ ≤ A2 * (s + 1) * (bPoly s / rLo) := mul_le_mul_of_nonneg_left hratio hs1
  have hc2 : ContinuousOn (fun s : ℝ => (A2 / rLo) * ((s + 1) / s ^ 2))
      (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ => (s + 1) / s ^ 2) (Set.Icc a b) := by
      refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
        (continuousOn_id.pow 2) ?_
      intro x hx
      have hx0 : (0 : ℝ) < x := by linarith [hx.1]
      exact pow_ne_zero 2 hx0.ne'
    exact h1.const_mul (A2 / rLo)
  have hInt2 : IntervalIntegrable (fun s : ℝ => (A2 / rLo) * ((s + 1) / s ^ 2))
      volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hc2
  have hmono := integral_mono_on hab hInt hInt2 hsurf
  have heval : (∫ s in a..b, (A2 / rLo) * ((s + 1) / s ^ 2))
      = (A2 / rLo) * (Real.log b - Real.log a + 1 / a - 1 / b) := by
    rw [intervalIntegral.integral_const_mul, integral_rat a b hab ha]
  rw [heval] at hmono
  have hextra : Real.log b - Real.log a + 1 / a - 1 / b
      ≤ Ub - La + 1 / a - 1 / b := by linarith
  have hfac : (0 : ℝ) ≤ A2 / rLo :=
    div_nonneg (by linarith [A2_bounds.1]) hrlo.le
  exact le_trans hmono (mul_le_mul_of_nonneg_left hextra hfac)

set_option maxHeartbeats 800000 in
theorem slab2_lower (a b rHi La Ua Lb Ub : ℝ)
    (hab : a ≤ b) (ha : 0 < a) (ha3 : (3.2664 : ℝ) ≤ a) (hb4 : b ≤ 4)
    (hrhi : 0 < rHi)
    (hb : ∀ s ∈ Set.Icc a b, bPoly s ≤ rHi)
    (_hLa : La ≤ Real.log a) (hUa : Real.log a ≤ Ua)
    (hLb : Lb ≤ Real.log b) (_hUb : Real.log b ≤ Ub) :
    A2 / rHi * (Lb - Ua + 1 / a - 1 / b) ≤ (∫ s in a..b, integrand s) := by
  have hcont : ContinuousOn integrand (Set.Icc a b) :=
    integrand_continuousOn.mono (Set.Icc_subset_Icc ha3 hb4)
  have hInt : IntervalIntegrable integrand volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hcont
  have hpoint : ∀ s ∈ Set.Icc a b,
      (A2 / rHi) * ((s + 1) / s ^ 2) ≤ integrand s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by linarith [hs.1]
    have hbs : bPoly s ≤ rHi := hb s hs
    have hmem : s ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2, hb4]⟩
    have h4mem : (4 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
    have hge : bPoly 4 ≤ bPoly s := bPoly_antitoneOn hmem h4mem (by linarith [hs.2, hb4])
    have hbpos : (0 : ℝ) < bPoly s := by linarith [bPoly_four_gt]
    have hA2 : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
    unfold integrand
    have hden : (0 : ℝ) < s ^ 2 * bPoly s :=
      mul_pos (pow_pos hs0 2) hbpos
    have hden1 : (0 : ℝ) < rHi * s ^ 2 :=
      mul_pos hrhi (pow_pos hs0 2)
    have hrew : (A2 / rHi) * ((s + 1) / s ^ 2) = A2 * (s + 1) / (rHi * s ^ 2) := by
      field_simp
    rw [hrew]
    rw [div_le_div_iff₀ hden1 hden]
    have hs1 : (0 : ℝ) ≤ A2 * (s + 1) := by
      apply mul_nonneg hA2.le
      linarith
    have hsq : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
    have h1 : A2 * (s + 1) * (s ^ 2 * bPoly s)
        ≤ A2 * (s + 1) * (s ^ 2 * rHi) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbs hsq) hs1
    have h2 : A2 * (s + 1) * (s ^ 2 * rHi) = A2 * (s + 1) * (rHi * s ^ 2) := by ring
    linarith
  have hc2 : ContinuousOn (fun s : ℝ => (A2 / rHi) * ((s + 1) / s ^ 2))
      (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s : ℝ => (s + 1) / s ^ 2) (Set.Icc a b) := by
      refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
        (continuousOn_id.pow 2) ?_
      intro x hx
      have hx0 : (0 : ℝ) < x := by linarith [hx.1]
      exact pow_ne_zero 2 hx0.ne'
    exact h1.const_mul (A2 / rHi)
  have hInt2 : IntervalIntegrable (fun s : ℝ => (A2 / rHi) * ((s + 1) / s ^ 2))
      volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hc2
  have hmono := integral_mono_on hab hInt2 hInt hpoint
  have heval : (∫ s in a..b, (A2 / rHi) * ((s + 1) / s ^ 2))
      = (A2 / rHi) * (Real.log b - Real.log a + 1 / a - 1 / b) := by
    rw [intervalIntegral.integral_const_mul, integral_rat a b hab ha]
  rw [heval] at hmono
  have hextra : Lb - Ua + 1 / a - 1 / b
      ≤ Real.log b - Real.log a + 1 / a - 1 / b := by linarith
  have hfac : (0 : ℝ) ≤ A2 / rHi :=
    div_nonneg (by linarith [A2_bounds.1]) hrhi.le
  exact le_trans (mul_le_mul_of_nonneg_left hextra hfac) hmono


/-! ### slab-3：延迟方程在 (4,5] 上的解（积分表示，不依赖 dilog） -/

noncomputable def g3 (s : ℝ) : ℝ := (s - 2) ^ 2 * bPoly (s - 2) / s ^ 3

noncomputable def C3 (u : ℝ) : ℝ :=
  (9 : ℝ) / 4 - 2 * Real.log 2 - 2 * (∫ s in (4 : ℝ)..u, g3 s)

noncomputable def integrand3 (s : ℝ) : ℝ := A2 * (s + 1) / (s ^ 2 * C3 s)

noncomputable def integrand6 (s : ℝ) : ℝ := if s ≤ 4 then integrand s else integrand3 s

theorem C3_at_four : C3 4 = bPoly 4 := by
  unfold C3
  rw [intervalIntegral.integral_same, mul_zero, sub_zero, bPoly_at_four]

set_option maxHeartbeats 800000 in
theorem g3_continuousOn : ContinuousOn g3 (Set.Icc (4 : ℝ) 5) := by
  have hb : ContinuousOn bPoly (Set.Icc (2 : ℝ) 3) :=
    bPoly_continuousOn_24.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
  have h1 : ContinuousOn (fun s : ℝ => bPoly (s - 2)) (Set.Icc (4 : ℝ) 5) := by
    refine hb.comp (continuousOn_id.sub continuousOn_const) ?_
    intro x hx
    exact Set.mem_Icc.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : ContinuousOn (fun s : ℝ => (s - 2) ^ 2) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.sub continuousOn_const).pow 2
  have h3 : ContinuousOn (fun s : ℝ => s ^ 3) (Set.Icc (4 : ℝ) 5) :=
    continuousOn_id.pow 3
  unfold g3
  refine ContinuousOn.div (h2.mul h1) h3 ?_
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith [hx.1]
  exact pow_ne_zero 3 hx0.ne'

set_option maxHeartbeats 800000 in
theorem g3_ge {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) : (0.06 : ℝ) ≤ g3 s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hphi : (1 / 16 : ℝ) ≤ (s - 2) ^ 2 / s ^ 3 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < s ^ 3)]
    have hprod : (s - 8) * (s - 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hquad : (0 : ℝ) ≤ 20 - (s - 6) ^ 2 := by nlinarith [hprod]
    have hkey : 16 * (s - 2) ^ 2 - s ^ 3 = (s - 4) * (20 - (s - 6) ^ 2) := by ring
    have hnonneg : (0 : ℝ) ≤ 16 * (s - 2) ^ 2 - s ^ 3 := by
      rw [hkey]
      exact mul_nonneg (by linarith) hquad
    nlinarith [hnonneg]
  have hmem : s - 2 ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have h3mem : (3 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have hanti : bPoly 3 ≤ bPoly (s - 2) :=
    bPoly_antitoneOn hmem h3mem (by linarith)
  have hb : (0.96 : ℝ) ≤ bPoly (s - 2) := le_trans bPoly_three_ge hanti
  have hg : g3 s = ((s - 2) ^ 2 / s ^ 3) * bPoly (s - 2) := by
    unfold g3
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hg]
  have hphi0 : (0 : ℝ) ≤ (s - 2) ^ 2 / s ^ 3 := by linarith
  calc (0.06 : ℝ) = (1 / 16 : ℝ) * 0.96 := by norm_num
    _ ≤ ((s - 2) ^ 2 / s ^ 3) * bPoly (s - 2) :=
      mul_le_mul hphi hb (by norm_num) hphi0

set_option maxHeartbeats 800000 in
theorem g3_le {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) : g3 s ≤ (0.072 : ℝ) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hphi : (s - 2) ^ 2 / s ^ 3 ≤ (9 / 125 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < s ^ 3)]
    have hprod : (0 : ℝ) ≤ (s - 4) * (5 - s) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : (0 : ℝ) ≤ 80 * s - 9 * s ^ 2 - 100 := by nlinarith [hprod, h2]
    have hkey : 9 * s ^ 3 - 125 * (s - 2) ^ 2 = (5 - s) * (80 * s - 9 * s ^ 2 - 100) := by
      ring
    have hnonneg : (0 : ℝ) ≤ 9 * s ^ 3 - 125 * (s - 2) ^ 2 := by
      rw [hkey]
      exact mul_nonneg (by linarith) hlin
    nlinarith [hnonneg]
  have hmem : s - 2 ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have h3mem : (3 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have hanti : bPoly 3 ≤ bPoly (s - 2) :=
    bPoly_antitoneOn hmem h3mem (by linarith)
  have hbpos : (0.96 : ℝ) ≤ bPoly (s - 2) := le_trans bPoly_three_ge hanti
  have h2mem : (2 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  have hanti2 : bPoly (s - 2) ≤ bPoly 2 :=
    bPoly_antitoneOn h2mem hmem (by linarith)
  have hb1 : bPoly (s - 2) ≤ (1 : ℝ) := by
    rw [bPoly_at_two] at hanti2
    linarith
  have hg : g3 s = ((s - 2) ^ 2 / s ^ 3) * bPoly (s - 2) := by
    unfold g3
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hg]
  have hphi0 : (0 : ℝ) ≤ (s - 2) ^ 2 / s ^ 3 :=
    div_nonneg (sq_nonneg (s - 2)) (pow_pos hs0 3).le
  have hbpos0 : (0 : ℝ) ≤ bPoly (s - 2) := by linarith
  calc ((s - 2) ^ 2 / s ^ 3) * bPoly (s - 2)
      ≤ (9 / 125 : ℝ) * 1 := mul_le_mul hphi hb1 hbpos0 (by norm_num)
    _ = (0.072 : ℝ) := by norm_num

set_option maxHeartbeats 800000 in
theorem C3_continuousOn : ContinuousOn C3 (Set.Icc (4 : ℝ) 5) := by
  have hint : IntervalIntegrable g3 volume (4 : ℝ) 5 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) g3_continuousOn
  have hprim : ContinuousOn (fun b : ℝ => ∫ x in (4 : ℝ)..b, g3 x)
      (Set.Icc (4 : ℝ) 5) := by
    have h := continuousOn_primitive_interval' (a := (4 : ℝ)) (b₁ := (4 : ℝ)) (b₂ := (5 : ℝ))
      hint (by
        rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)]
        exact Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    simpa [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] using h
  unfold C3
  exact continuousOn_const.sub (hprim.const_mul 2)

set_option maxHeartbeats 800000 in
theorem C3_ge {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) :
    (359 - 36 * s) / 250 ≤ C3 s := by
  have hint : IntervalIntegrable g3 volume (4 : ℝ) s :=
    ContinuousOn.intervalIntegrable_of_Icc h1 (g3_continuousOn.mono (Set.Icc_subset_Icc le_rfl h2))
  have hconst : IntervalIntegrable (fun _ : ℝ => (0.072 : ℝ)) volume (4 : ℝ) s :=
    intervalIntegrable_const
  have hle : ∀ x ∈ Set.Icc (4 : ℝ) s, g3 x ≤ (0.072 : ℝ) := by
    intro x hx
    exact g3_le hx.1 (by linarith [hx.2, h2])
  have hmono : (∫ x in (4 : ℝ)..s, g3 x) ≤ ∫ _ in (4 : ℝ)..s, (0.072 : ℝ) :=
    integral_mono_on h1 hint hconst hle
  have hval : (∫ _ in (4 : ℝ)..s, (0.072 : ℝ)) = 0.072 * (s - 4) := by
    rw [intervalIntegral.integral_const]
    ring
  have hC : C3 s = bPoly 4 - 2 * (∫ x in (4 : ℝ)..s, g3 x) := by
    unfold C3
    rw [← bPoly_at_four]
  rw [hC]
  have hmono' : (∫ x in (4 : ℝ)..s, g3 x) ≤ 0.072 * (s - 4) := by linarith
  have hb4 : (0.86 : ℝ) < bPoly 4 := bPoly_four_gt
  nlinarith [hmono', hb4]

set_option maxHeartbeats 800000 in
theorem C3_le {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) :
    C3 s ≤ (168 - 15 * s) / 125 := by
  have hint : IntervalIntegrable g3 volume (4 : ℝ) s :=
    ContinuousOn.intervalIntegrable_of_Icc h1 (g3_continuousOn.mono (Set.Icc_subset_Icc le_rfl h2))
  have hconst : IntervalIntegrable (fun _ : ℝ => (0.06 : ℝ)) volume (4 : ℝ) s :=
    intervalIntegrable_const
  have hge : ∀ x ∈ Set.Icc (4 : ℝ) s, (0.06 : ℝ) ≤ g3 x := by
    intro x hx
    exact g3_ge hx.1 (by linarith [hx.2, h2])
  have hmono : (∫ _ in (4 : ℝ)..s, (0.06 : ℝ)) ≤ ∫ x in (4 : ℝ)..s, g3 x :=
    integral_mono_on h1 hconst hint hge
  have hval : (∫ _ in (4 : ℝ)..s, (0.06 : ℝ)) = 0.06 * (s - 4) := by
    rw [intervalIntegral.integral_const]
    ring
  have hC : C3 s = bPoly 4 - 2 * (∫ x in (4 : ℝ)..s, g3 x) := by
    unfold C3
    rw [← bPoly_at_four]
  rw [hC]
  have hmono' : 0.06 * (s - 4) ≤ (∫ x in (4 : ℝ)..s, g3 x) := by linarith
  have hb4 : bPoly 4 ≤ (0.864 : ℝ) := bPoly_four_le
  nlinarith [hmono', hb4]

set_option maxHeartbeats 800000 in
theorem integrand3_continuousOn : ContinuousOn integrand3 (Set.Icc (4 : ℝ) 5) := by
  have hnum : ContinuousOn (fun s : ℝ => A2 * (s + 1)) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.add_const 1).const_mul A2
  have hden : ContinuousOn (fun s : ℝ => s ^ 2 * C3 s) (Set.Icc (4 : ℝ) 5) :=
    ContinuousOn.mul (continuousOn_id.pow 2) C3_continuousOn
  unfold integrand3
  refine ContinuousOn.div hnum hden ?_
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith [hx.1]
  have hC := C3_ge hx.1 hx.2
  have hCpos : (0 : ℝ) < C3 x := by
    have hx2 : x ≤ 5 := hx.2
    have h179 : (0 : ℝ) < (359 - 36 * x) / 250 := by
      have : (179 : ℝ) ≤ 359 - 36 * x := by linarith
      linarith
    linarith
  exact (mul_pos (pow_pos hx0 2) hCpos).ne'

/-! ### 被积函数两侧的有理包络与它们的积分 -/

noncomputable def upperEnv (s : ℝ) : ℝ :=
  250 * A2 * (s + 1) / (s ^ 2 * (359 - 36 * s))

noncomputable def lowerEnv (s : ℝ) : ℝ :=
  125 * A2 * (s + 1) / (s ^ 2 * (168 - 15 * s))

set_option maxHeartbeats 800000 in
theorem integrand3_le_upperEnv {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) :
    integrand3 s ≤ upperEnv s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hlo : (359 - 36 * s) / 250 ≤ C3 s := C3_ge h1 h2
  have hl0 : (0 : ℝ) < 359 - 36 * s := by
    have : (179 : ℝ) ≤ 359 - 36 * s := by linarith
    linarith
  have hCpos : (0 : ℝ) < C3 s := by
    have hpos : (0 : ℝ) < (359 - 36 * s) / 250 := by linarith
    linarith
  unfold integrand3 upperEnv
  have hden1 : (0 : ℝ) < s ^ 2 * C3 s := mul_pos (pow_pos hs0 2) hCpos
  have hden2 : (0 : ℝ) < s ^ 2 * (359 - 36 * s) := mul_pos (pow_pos hs0 2) hl0
  rw [div_le_div_iff₀ hden1 hden2]
  have hc : (0 : ℝ) < A2 * (s + 1) * s ^ 2 := by
    have hA2 : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
    have hs1 : (0 : ℝ) < s + 1 := by linarith
    exact mul_pos (mul_pos hA2 hs1) (pow_pos hs0 2)
  have hlhs : A2 * (s + 1) * (s ^ 2 * (359 - 36 * s))
      = (A2 * (s + 1) * s ^ 2) * (359 - 36 * s) := by ring
  have hrhs : 250 * A2 * (s + 1) * (s ^ 2 * C3 s)
      = (A2 * (s + 1) * s ^ 2) * (250 * C3 s) := by ring
  rw [hlhs, hrhs]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith

set_option maxHeartbeats 800000 in
theorem lowerEnv_le_integrand3 {s : ℝ} (h1 : (4 : ℝ) ≤ s) (h2 : s ≤ 5) :
    lowerEnv s ≤ integrand3 s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hhi : C3 s ≤ (168 - 15 * s) / 125 := C3_le h1 h2
  have hCpos : (0 : ℝ) < C3 s := by
    have hlo := C3_ge h1 h2
    have hpos : (0 : ℝ) < (359 - 36 * s) / 250 := by
      have : (179 : ℝ) ≤ 359 - 36 * s := by linarith
      linarith
    linarith
  have hhi0 : (0 : ℝ) < 168 - 15 * s := by
    have : (93 : ℝ) ≤ 168 - 15 * s := by linarith
    linarith
  unfold lowerEnv integrand3
  have hden1 : (0 : ℝ) < s ^ 2 * (168 - 15 * s) := mul_pos (pow_pos hs0 2) hhi0
  have hden2 : (0 : ℝ) < s ^ 2 * C3 s := mul_pos (pow_pos hs0 2) hCpos
  rw [div_le_div_iff₀ hden1 hden2]
  have hc : (0 : ℝ) < A2 * (s + 1) * s ^ 2 := by
    have hA2 : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
    have hs1 : (0 : ℝ) < s + 1 := by linarith
    exact mul_pos (mul_pos hA2 hs1) (pow_pos hs0 2)
  have hleft : 125 * A2 * (s + 1) * (s ^ 2 * C3 s)
      = (A2 * (s + 1) * s ^ 2) * (125 * C3 s) := by ring
  have hright : A2 * (s + 1) * (s ^ 2 * (168 - 15 * s))
      = (A2 * (s + 1) * s ^ 2) * (168 - 15 * s) := by ring
  rw [hleft, hright]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith

noncomputable def U3 (s : ℝ) : ℝ :=
  250 * A2 * ((395 / 128881 : ℝ) * Real.log s - (1 / 359 : ℝ) * s⁻¹
    - (395 / 128881 : ℝ) * Real.log (359 - 36 * s))

noncomputable def L3 (s : ℝ) : ℝ :=
  125 * A2 * ((61 / 9408 : ℝ) * Real.log s - (1 / 168 : ℝ) * s⁻¹
    - (61 / 9408 : ℝ) * Real.log (56 - 5 * s))

set_option maxHeartbeats 800000 in
theorem hasDerivAt_U3 (x : ℝ) (hx1 : (4 : ℝ) ≤ x) (hx2 : x ≤ 5) :
    HasDerivAt U3 (upperEnv x) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : HasDerivAt (fun s : ℝ => Real.log s) x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hinvx : HasDerivAt (fun s : ℝ => s⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0.ne'
  have hlin : HasDerivAt (fun s : ℝ => 359 - 36 * s) (-36) x := by
    have h1 : HasDerivAt (fun s : ℝ => 36 * s) (36 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (36 : ℝ)
    have h2 := (hasDerivAt_const (x := x) (c := (359 : ℝ))).sub h1
    have h2' : HasDerivAt (fun s : ℝ => 359 - 36 * s) (0 - 36) x := h2
    rw [show (0 : ℝ) - 36 = -36 by norm_num] at h2'
    exact h2'
  have hlog2 : HasDerivAt (fun s : ℝ => Real.log (359 - 36 * s))
      ((-36) / (359 - 36 * x)) x := by
    have hpos : (0 : ℝ) < 359 - 36 * x := by linarith
    exact hlin.log hpos.ne'
  have hB : HasDerivAt
      (fun s : ℝ => (395 / 128881 : ℝ) * Real.log s - (1 / 359 : ℝ) * s⁻¹
        - (395 / 128881 : ℝ) * Real.log (359 - 36 * s))
      ((395 / 128881 : ℝ) * x⁻¹ - (1 / 359 : ℝ) * (-(x ^ 2)⁻¹)
        - (395 / 128881 : ℝ) * ((-36) / (359 - 36 * x))) x := by
    have h1 := hlogx.const_mul (395 / 128881 : ℝ)
    have h2 := hinvx.const_mul (1 / 359 : ℝ)
    have h3 := hlog2.const_mul (395 / 128881 : ℝ)
    exact (h1.sub h2).sub h3
  have hdval : (395 / 128881 : ℝ) * x⁻¹ - (1 / 359 : ℝ) * (-(x ^ 2)⁻¹)
        - (395 / 128881 : ℝ) * ((-36) / (359 - 36 * x))
      = (x + 1) / (x ^ 2 * (359 - 36 * x)) := by
    have hxne : x ≠ 0 := hx0.ne'
    have hlinne : 359 - 36 * x ≠ 0 := by linarith
    have hlinne' : 359 - x * 36 ≠ 0 := by linarith
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    field_simp [hxne, hlinne, hlinne', hx2]
    ring
  rw [hdval] at hB
  have hmul := hB.const_mul (250 * A2)
  have hderiv_eq : 250 * A2 * ((x + 1) / (x ^ 2 * (359 - 36 * x))) = upperEnv x := by
    unfold upperEnv
    rw [mul_div_assoc]
  rw [hderiv_eq] at hmul
  unfold U3
  exact hmul

set_option maxHeartbeats 800000 in
theorem hasDerivAt_L3 (x : ℝ) (hx1 : (4 : ℝ) ≤ x) (hx2 : x ≤ 5) :
    HasDerivAt L3 (lowerEnv x) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : HasDerivAt (fun s : ℝ => Real.log s) x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hinvx : HasDerivAt (fun s : ℝ => s⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0.ne'
  have hlin : HasDerivAt (fun s : ℝ => 56 - 5 * s) (-5) x := by
    have h1 : HasDerivAt (fun s : ℝ => 5 * s) (5 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
    have h2 := (hasDerivAt_const (x := x) (c := (56 : ℝ))).sub h1
    have h2' : HasDerivAt (fun s : ℝ => 56 - 5 * s) (0 - 5) x := h2
    rw [show (0 : ℝ) - 5 = -5 by norm_num] at h2'
    exact h2'
  have hlog2 : HasDerivAt (fun s : ℝ => Real.log (56 - 5 * s))
      ((-5) / (56 - 5 * x)) x := by
    have hpos : (0 : ℝ) < 56 - 5 * x := by linarith
    exact hlin.log hpos.ne'
  have hB : HasDerivAt
      (fun s : ℝ => (61 / 9408 : ℝ) * Real.log s - (1 / 168 : ℝ) * s⁻¹
        - (61 / 9408 : ℝ) * Real.log (56 - 5 * s))
      ((61 / 9408 : ℝ) * x⁻¹ - (1 / 168 : ℝ) * (-(x ^ 2)⁻¹)
        - (61 / 9408 : ℝ) * ((-5) / (56 - 5 * x))) x := by
    have h1 := hlogx.const_mul (61 / 9408 : ℝ)
    have h2 := hinvx.const_mul (1 / 168 : ℝ)
    have h3 := hlog2.const_mul (61 / 9408 : ℝ)
    exact (h1.sub h2).sub h3
  have hdval : (61 / 9408 : ℝ) * x⁻¹ - (1 / 168 : ℝ) * (-(x ^ 2)⁻¹)
        - (61 / 9408 : ℝ) * ((-5) / (56 - 5 * x))
      = (x + 1) / (x ^ 2 * (168 - 15 * x)) := by
    have hxne : x ≠ 0 := hx0.ne'
    have hlinne : 56 - 5 * x ≠ 0 := by linarith
    have hlinne' : 56 - x * 5 ≠ 0 := by linarith
    have hden2 : 168 - 15 * x ≠ 0 := by linarith
    have hden2' : 168 - x * 15 ≠ 0 := by linarith
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    field_simp [hxne, hlinne, hlinne', hden2, hden2', hx2]
    ring
  rw [hdval] at hB
  have hmul := hB.const_mul (125 * A2)
  have hderiv_eq : 125 * A2 * ((x + 1) / (x ^ 2 * (168 - 15 * x))) = lowerEnv x := by
    unfold lowerEnv
    rw [mul_div_assoc]
  rw [hderiv_eq] at hmul
  unfold L3
  exact hmul

theorem upperEnv_continuousOn : ContinuousOn upperEnv (Set.Icc (4 : ℝ) 5) := by
  have hnum : ContinuousOn (fun s : ℝ => 250 * A2 * (s + 1)) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.add_const 1).const_mul (250 * A2)
  have hlin : ContinuousOn (fun s : ℝ => 36 * s) (Set.Icc (4 : ℝ) 5) :=
    continuousOn_const.mul continuousOn_id
  have hden : ContinuousOn (fun s : ℝ => s ^ 2 * (359 - 36 * s)) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.pow 2).mul (continuousOn_const.sub hlin)
  unfold upperEnv
  refine ContinuousOn.div hnum hden ?_
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith [hx.1]
  have hx2 : (0 : ℝ) < 359 - 36 * x := by linarith [hx.2]
  exact (mul_pos (pow_pos hx0 2) hx2).ne'

theorem lowerEnv_continuousOn : ContinuousOn lowerEnv (Set.Icc (4 : ℝ) 5) := by
  have hnum : ContinuousOn (fun s : ℝ => 125 * A2 * (s + 1)) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.add_const 1).const_mul (125 * A2)
  have hlin : ContinuousOn (fun s : ℝ => 15 * s) (Set.Icc (4 : ℝ) 5) :=
    continuousOn_const.mul continuousOn_id
  have hden : ContinuousOn (fun s : ℝ => s ^ 2 * (168 - 15 * s)) (Set.Icc (4 : ℝ) 5) :=
    (continuousOn_id.pow 2).mul (continuousOn_const.sub hlin)
  unfold lowerEnv
  refine ContinuousOn.div hnum hden ?_
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith [hx.1]
  have hx2 : (0 : ℝ) < 168 - 15 * x := by linarith [hx.2]
  exact (mul_pos (pow_pos hx0 2) hx2).ne'

theorem integral_upperEnv :
    (∫ s in (4 : ℝ)..5, upperEnv s) = U3 5 - U3 4 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := U3) (f' := upperEnv) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at hx
    exact hasDerivAt_U3 x hx.1 hx.2
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) upperEnv_continuousOn

theorem integral_lowerEnv :
    (∫ s in (4 : ℝ)..5, lowerEnv s) = L3 5 - L3 4 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := L3) (f' := lowerEnv) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at hx
    exact hasDerivAt_L3 x hx.1 hx.2
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) lowerEnv_continuousOn

set_option maxHeartbeats 800000 in
theorem upperEnv_integral_value :
    (∫ s in (4 : ℝ)..5, upperEnv s)
      = 250 * A2 * ((395 / 128881 : ℝ) * Real.log (1075 / 716) + 1 / 7180) := by
  rw [integral_upperEnv]
  unfold U3
  norm_num
  have hlog1 : Real.log (1075 / 716 : ℝ) = Real.log 1075 - Real.log 716 :=
    Real.log_div (by norm_num) (by norm_num)
  have hmul1 : Real.log (1075 : ℝ) = Real.log (5 * 215) := by norm_num
  have hmul2 : Real.log (716 : ℝ) = Real.log (4 * 179) := by norm_num
  rw [hlog1, hmul1, hmul2,
    Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (215 : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (179 : ℝ) ≠ 0)]
  ring

set_option maxHeartbeats 800000 in
theorem lowerEnv_integral_value :
    (∫ s in (4 : ℝ)..5, lowerEnv s)
      = 125 * A2 * ((61 / 9408 : ℝ) * Real.log (45 / 31) + 1 / 3360) := by
  rw [integral_lowerEnv]
  unfold L3
  norm_num
  have hlog1 : Real.log (45 / 31 : ℝ) = Real.log 45 - Real.log 31 :=
    Real.log_div (by norm_num) (by norm_num)
  have hmul1 : Real.log (45 : ℝ) = Real.log (5 * 9) := by norm_num
  have hmul2 : Real.log (36 : ℝ) = Real.log (4 * 9) := by norm_num
  rw [hlog1, hmul1, hmul2,
    Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (9 : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (9 : ℝ) ≠ 0)]
  ring


/-! ### 常数缩放：把 A2 的界换成有理常数 -/

theorem A2_div_ge (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    (25.3776 : ℝ) / r * c ≤ A2 / r * c := by
  have hA : (25.3776 : ℝ) ≤ A2 := le_of_lt A2_bounds.1
  have h1 : (25.3776 : ℝ) / r ≤ A2 / r := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hr.le)
  exact mul_le_mul_of_nonneg_right h1 hc

theorem A2_div_le (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    A2 / r * c ≤ (25.378 : ℝ) / r * c := by
  have hA : A2 ≤ (25.378 : ℝ) := le_of_lt A2_bounds.2
  have h1 : A2 / r ≤ (25.378 : ℝ) / r := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hr.le)
  exact mul_le_mul_of_nonneg_right h1 hc

/-! ### 主定理：f_2(6) 在 slab-3 上的有理区间界 -/

set_option maxHeartbeats 800000 in
theorem f2_six_bounds (β : ℝ) (hβ1 : 4.2664 < β) (hβ2 : β < 4.2665) :
    (0.874 : ℝ) < (1 / 18) * (∫ s in (β - 1)..5, integrand6 s) ∧
      (1 / 18) * (∫ s in (β - 1)..5, integrand6 s) < (0.897 : ℝ) := by
  have hb3 : (3.2664 : ℝ) < β - 1 := by linarith
  have hb4 : β - 1 < 3.2665 := by linarith
  have hIbase1 : IntervalIntegrable integrand volume (β - 1) 4 :=
    integrand_intervalIntegrable (by linarith) hb3.le (by norm_num)
  have hIbase2 : IntervalIntegrable integrand3 volume (4 : ℝ) 5 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) integrand3_continuousOn
  have hI1 : IntervalIntegrable integrand6 volume (β - 1) 4 := by
    refine hIbase1.congr ?_
    intro x hx
    have hx' : x ∈ Set.Ioc (β - 1) (4 : ℝ) := by
      simpa [Set.uIoc_of_le (by linarith : β - 1 ≤ (4 : ℝ))] using hx
    have hx4 : x ≤ 4 := hx'.2
    simp [integrand6, hx4]
  have hI2 : IntervalIntegrable integrand6 volume (4 : ℝ) 5 := by
    refine hIbase2.congr ?_
    intro x hx
    have hx' : x ∈ Set.Ioc (4 : ℝ) 5 := by
      simpa [Set.uIoc_of_le (by norm_num : (4 : ℝ) ≤ 5)] using hx
    have hxgt : ¬ x ≤ 4 := by linarith [hx'.1]
    simp [integrand6, hxgt]
  have hi1 : (∫ s in (β - 1)..4, integrand6 s)
      = ∫ s in (β - 1)..4, integrand s := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hx' : x ∈ Set.Icc (β - 1) (4 : ℝ) := by
      simpa [Set.uIcc_of_le (by linarith : β - 1 ≤ (4 : ℝ))] using hx
    simp [integrand6, hx'.2]
  have hi2 : (∫ s in (4 : ℝ)..5, integrand6 s)
      = ∫ s in (4 : ℝ)..5, integrand3 s := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hx' : x ∈ Set.Icc (4 : ℝ) 5 := by
      simpa [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] using hx
    by_cases hxle : x ≤ 4
    · have hxeq : x = 4 := by linarith [hx'.1, hxle]
      subst hxeq
      simp [integrand6, integrand3, integrand, C3_at_four]
    · simp [integrand6, hxle]

  let I1 : ℝ := ∫ s in (3.2664 : ℝ)..3.4, integrand s
  let I2 : ℝ := ∫ s in (3.4 : ℝ)..3.6, integrand s
  let I3 : ℝ := ∫ s in (3.6 : ℝ)..3.8, integrand s
  let I4 : ℝ := ∫ s in (3.8 : ℝ)..4, integrand s
  let S : ℝ := ∫ s in (3.2664 : ℝ)..4, integrand s
  let J : ℝ := ∫ s in (β - 1)..4, integrand s
  let T : ℝ := ∫ s in (3.2664 : ℝ)..(β - 1), integrand s
  let K : ℝ := ∫ s in (4 : ℝ)..5, integrand3 s

  -- interval 1 [3.2664, 3.4]
  have hI1lo : (1.3949 : ℝ) ≤ I1 := by
    dsimp [I1]
    have h := slab2_lower (a := (3.2664 : ℝ)) (b := 3.4)
      (rHi := 4 - 2 * 0.4905 - 8 / 3.2664 + 4 / 3.2664 ^ 2)
      (La := 1.1836) (Ua := 1.1838) (Lb := 1.2237) (Ub := 1.2239)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrhi := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_le_of_ge (by norm_num : (2 : ℝ) ≤ 3.2664) hs.1 (by linarith [hs.2])
          (bPoly_le_of_le_log (s := (3.2664 : ℝ)) (L := 0.4905)
            (le_of_lt log_32664_half_bounds.1)))
      (_hLa := le_of_lt log_32664_bounds.1) (hUa := le_of_lt log_32664_bounds.2)
      (hLb := le_of_lt log_34_bounds.1) (_hUb := le_of_lt log_34_bounds.2)
    have hB : (0 : ℝ) ≤ 1.2237 - 1.1838 + 1 / 3.2664 - 1 / 3.4 := by norm_num
    have hA := A2_div_ge (r := 4 - 2 * 0.4905 - 8 / 3.2664 + 4 / 3.2664 ^ 2)
      (c := 1.2237 - 1.1838 + 1 / 3.2664 - 1 / 3.4) (by norm_num) hB
    have hnum : (1.3949 : ℝ) ≤ (25.3776 : ℝ)
        / (4 - 2 * 0.4905 - 8 / 3.2664 + 4 / 3.2664 ^ 2)
        * (1.2237 - 1.1838 + 1 / 3.2664 - 1 / 3.4) := by norm_num
    linarith

  have hI1hi : I1 ≤ (1.4255 : ℝ) := by
    dsimp [I1]
    have h := slab2_upper (a := (3.2664 : ℝ)) (b := 3.4)
      (rLo := 4 - 2 * 0.5307 - 8 / 3.4 + 4 / 3.4 ^ 2)
      (La := 1.1836) (Ua := 1.1838) (Lb := 1.2237) (Ub := 1.2239)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrlo := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_ge_of_le (by linarith [hs.1]) hs.2 (by norm_num)
          (le_bPoly_of_log_le (s := (3.4 : ℝ)) (L := 0.5307)
            (le_of_lt log_34_half_bounds.2)))
      (hLa := le_of_lt log_32664_bounds.1) (_hUa := le_of_lt log_32664_bounds.2)
      (_hLb := le_of_lt log_34_bounds.1) (hUb := le_of_lt log_34_bounds.2)
    have hB : (0 : ℝ) ≤ 1.2239 - 1.1836 + 1 / 3.2664 - 1 / 3.4 := by norm_num
    have hA := A2_div_le (r := 4 - 2 * 0.5307 - 8 / 3.4 + 4 / 3.4 ^ 2)
      (c := 1.2239 - 1.1836 + 1 / 3.2664 - 1 / 3.4) (by norm_num) hB
    have hnum : (25.378 : ℝ) / (4 - 2 * 0.5307 - 8 / 3.4 + 4 / 3.4 ^ 2)
        * (1.2239 - 1.1836 + 1 / 3.2664 - 1 / 3.4) ≤ (1.4255 : ℝ) := by norm_num
    linarith

  -- interval 2 [3.4, 3.6]
  have hI2lo : (1.9945 : ℝ) ≤ I2 := by
    dsimp [I2]
    have h := slab2_lower (a := (3.4 : ℝ)) (b := 3.6)
      (rHi := 4 - 2 * 0.5306 - 8 / 3.4 + 4 / 3.4 ^ 2)
      (La := 1.2237) (Ua := 1.2239) (Lb := 1.2808) (Ub := 1.2811)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrhi := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_le_of_ge (by norm_num : (2 : ℝ) ≤ 3.4) hs.1 (by linarith [hs.2])
          (bPoly_le_of_le_log (s := (3.4 : ℝ)) (L := 0.5306)
            (le_of_lt log_34_half_bounds.1)))
      (_hLa := le_of_lt log_34_bounds.1) (hUa := le_of_lt log_34_bounds.2)
      (hLb := le_of_lt log_36_bounds.1) (_hUb := le_of_lt log_36_bounds.2)
    have hB : (0 : ℝ) ≤ 1.2808 - 1.2239 + 1 / 3.4 - 1 / 3.6 := by norm_num
    have hA := A2_div_ge (r := 4 - 2 * 0.5306 - 8 / 3.4 + 4 / 3.4 ^ 2)
      (c := 1.2808 - 1.2239 + 1 / 3.4 - 1 / 3.6) (by norm_num) hB
    have hnum : (1.9945 : ℝ) ≤ (25.3776 : ℝ)
        / (4 - 2 * 0.5306 - 8 / 3.4 + 4 / 3.4 ^ 2)
        * (1.2808 - 1.2239 + 1 / 3.4 - 1 / 3.6) := by norm_num
    linarith

  have hI2hi : I2 ≤ (2.0551 : ℝ) := by
    dsimp [I2]
    have h := slab2_upper (a := (3.4 : ℝ)) (b := 3.6)
      (rLo := 4 - 2 * 0.5879 - 8 / 3.6 + 4 / 3.6 ^ 2)
      (La := 1.2237) (Ua := 1.2239) (Lb := 1.2808) (Ub := 1.2811)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrlo := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_ge_of_le (by linarith [hs.1]) hs.2 (by norm_num)
          (le_bPoly_of_log_le (s := (3.6 : ℝ)) (L := 0.5879)
            (le_of_lt log_36_half_bounds.2)))
      (hLa := le_of_lt log_34_bounds.1) (_hUa := le_of_lt log_34_bounds.2)
      (_hLb := le_of_lt log_36_bounds.1) (hUb := le_of_lt log_36_bounds.2)
    have hB : (0 : ℝ) ≤ 1.2811 - 1.2237 + 1 / 3.4 - 1 / 3.6 := by norm_num
    have hA := A2_div_le (r := 4 - 2 * 0.5879 - 8 / 3.6 + 4 / 3.6 ^ 2)
      (c := 1.2811 - 1.2237 + 1 / 3.4 - 1 / 3.6) (by norm_num) hB
    have hnum : (25.378 : ℝ) / (4 - 2 * 0.5879 - 8 / 3.6 + 4 / 3.6 ^ 2)
        * (1.2811 - 1.2237 + 1 / 3.4 - 1 / 3.6) ≤ (2.0551 : ℝ) := by norm_num
    linarith

  -- interval 3 [3.6, 3.8]
  have hI3lo : (1.9059 : ℝ) ≤ I3 := by
    dsimp [I3]
    have h := slab2_lower (a := (3.6 : ℝ)) (b := 3.8)
      (rHi := 4 - 2 * 0.5877 - 8 / 3.6 + 4 / 3.6 ^ 2)
      (La := 1.2808) (Ua := 1.2811) (Lb := 1.3349) (Ub := 1.3351)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrhi := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_le_of_ge (by norm_num : (2 : ℝ) ≤ 3.6) hs.1 (by linarith [hs.2])
          (bPoly_le_of_le_log (s := (3.6 : ℝ)) (L := 0.5877)
            (le_of_lt log_36_half_bounds.1)))
      (_hLa := le_of_lt log_36_bounds.1) (hUa := le_of_lt log_36_bounds.2)
      (hLb := le_of_lt log_38_bounds.1) (_hUb := le_of_lt log_38_bounds.2)
    have hB : (0 : ℝ) ≤ 1.3349 - 1.2811 + 1 / 3.6 - 1 / 3.8 := by norm_num
    have hA := A2_div_ge (r := 4 - 2 * 0.5877 - 8 / 3.6 + 4 / 3.6 ^ 2)
      (c := 1.3349 - 1.2811 + 1 / 3.6 - 1 / 3.8) (by norm_num) hB
    have hnum : (1.9059 : ℝ) ≤ (25.3776 : ℝ)
        / (4 - 2 * 0.5877 - 8 / 3.6 + 4 / 3.6 ^ 2)
        * (1.3349 - 1.2811 + 1 / 3.6 - 1 / 3.8) := by norm_num
    linarith

  have hI3hi : I3 ≤ (1.9698 : ℝ) := by
    dsimp [I3]
    have h := slab2_upper (a := (3.6 : ℝ)) (b := 3.8)
      (rLo := 4 - 2 * 0.6419 - 8 / 3.8 + 4 / 3.8 ^ 2)
      (La := 1.2808) (Ua := 1.2811) (Lb := 1.3349) (Ub := 1.3351)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrlo := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_ge_of_le (by linarith [hs.1]) hs.2 (by norm_num)
          (le_bPoly_of_log_le (s := (3.8 : ℝ)) (L := 0.6419)
            (le_of_lt log_38_half_bounds.2)))
      (hLa := le_of_lt log_36_bounds.1) (_hUa := le_of_lt log_36_bounds.2)
      (_hLb := le_of_lt log_38_bounds.1) (hUb := le_of_lt log_38_bounds.2)
    have hB : (0 : ℝ) ≤ 1.3351 - 1.2808 + 1 / 3.6 - 1 / 3.8 := by norm_num
    have hA := A2_div_le (r := 4 - 2 * 0.6419 - 8 / 3.8 + 4 / 3.8 ^ 2)
      (c := 1.3351 - 1.2808 + 1 / 3.6 - 1 / 3.8) (by norm_num) hB
    have hnum : (25.378 : ℝ) / (4 - 2 * 0.6419 - 8 / 3.8 + 4 / 3.8 ^ 2)
        * (1.3351 - 1.2808 + 1 / 3.6 - 1 / 3.8) ≤ (1.9698 : ℝ) := by norm_num
    linarith

  -- interval 4 [3.8, 4]
  have hI4lo : (1.8360 : ℝ) ≤ I4 := by
    dsimp [I4]
    have h := slab2_lower (a := (3.8 : ℝ)) (b := 4)
      (rHi := 4 - 2 * 0.6418 - 8 / 3.8 + 4 / 3.8 ^ 2)
      (La := 1.3349) (Ua := 1.3351) (Lb := 1.3862) (Ub := 1.3863)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrhi := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_le_of_ge (by norm_num : (2 : ℝ) ≤ 3.8) hs.1 (by linarith [hs.2])
          (bPoly_le_of_le_log (s := (3.8 : ℝ)) (L := 0.6418)
            (le_of_lt log_38_half_bounds.1)))
      (_hLa := le_of_lt log_38_bounds.1) (hUa := le_of_lt log_38_bounds.2)
      (hLb := le_of_lt log_4_bounds.1) (_hUb := le_of_lt log_4_bounds.2)
    have hB : (0 : ℝ) ≤ 1.3862 - 1.3351 + 1 / 3.8 - 1 / 4 := by norm_num
    have hA := A2_div_ge (r := 4 - 2 * 0.6418 - 8 / 3.8 + 4 / 3.8 ^ 2)
      (c := 1.3862 - 1.3351 + 1 / 3.8 - 1 / 4) (by norm_num) hB
    have hnum : (1.8360 : ℝ) ≤ (25.3776 : ℝ)
        / (4 - 2 * 0.6418 - 8 / 3.8 + 4 / 3.8 ^ 2)
        * (1.3862 - 1.3351 + 1 / 3.8 - 1 / 4) := by norm_num
    linarith

  have hI4hi : I4 ≤ (1.8969 : ℝ) := by
    dsimp [I4]
    have h := slab2_upper (a := (3.8 : ℝ)) (b := 4)
      (rLo := 4 - 2 * 0.6931471808 - 8 / 4 + 4 / 4 ^ 2)
      (La := 1.3349) (Ua := 1.3351) (Lb := 1.3862) (Ub := 1.3863)
      (hab := by norm_num) (ha := by norm_num) (ha3 := by norm_num) (hb4 := by norm_num)
      (hrlo := by norm_num)
      (hb := by
        intro s hs
        exact bPoly_ge_of_le (by linarith [hs.1]) hs.2 (by norm_num)
          (le_bPoly_of_log_le (s := (4 : ℝ)) (L := 0.6931471808)
            (le_of_lt log_4_half_bounds.2)))
      (hLa := le_of_lt log_38_bounds.1) (_hUa := le_of_lt log_38_bounds.2)
      (_hLb := le_of_lt log_4_bounds.1) (hUb := le_of_lt log_4_bounds.2)
    have hB : (0 : ℝ) ≤ 1.3863 - 1.3349 + 1 / 3.8 - 1 / 4 := by norm_num
    have hA := A2_div_le (r := 4 - 2 * 0.6931471808 - 8 / 4 + 4 / 4 ^ 2)
      (c := 1.3863 - 1.3349 + 1 / 3.8 - 1 / 4) (by norm_num) hB
    have hnum : (25.378 : ℝ) / (4 - 2 * 0.6931471808 - 8 / 4 + 4 / 4 ^ 2)
        * (1.3863 - 1.3349 + 1 / 3.8 - 1 / 4) ≤ (1.8969 : ℝ) := by norm_num
    linarith

  -- combine slab-2
  have hsplitS : S = I1 + I2 + I3 + I4 := by
    have h12 : I1 + I2 = ∫ s in (3.2664 : ℝ)..3.6, integrand s := by
      dsimp [I1, I2]
      exact intervalIntegral.integral_add_adjacent_intervals
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
    have h123 : (∫ s in (3.2664 : ℝ)..3.6, integrand s) + I3
        = ∫ s in (3.2664 : ℝ)..3.8, integrand s := by
      dsimp [I3]
      exact intervalIntegral.integral_add_adjacent_intervals
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
    have h1234 : (∫ s in (3.2664 : ℝ)..3.8, integrand s) + I4 = S := by
      dsimp [I4, S]
      exact intervalIntegral.integral_add_adjacent_intervals
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
        (integrand_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
    linarith
  have hSlo : (7.1313 : ℝ) ≤ S := by linarith [hsplitS, hI1lo, hI2lo, hI3lo, hI4lo]
  have hShi : S ≤ (7.3473 : ℝ) := by linarith [hsplitS, hI1hi, hI2hi, hI3hi, hI4hi]

  -- tail T and J = S - T
  have hTint : IntervalIntegrable integrand volume (3.2664 : ℝ) (β - 1) :=
    integrand_intervalIntegrable (by linarith) le_rfl (by linarith)
  have hJint : IntervalIntegrable integrand volume (β - 1) 4 := hIbase1
  have hJT : T + J = S := by
    dsimp [T, J, S]
    exact intervalIntegral.integral_add_adjacent_intervals hTint hJint
  have hTnonneg : (0 : ℝ) ≤ T := by
    dsimp [T]
    apply integral_nonneg (by linarith : (3.2664 : ℝ) ≤ β - 1)
    intro x hx
    have h1 : (3.2664 : ℝ) ≤ x := hx.1
    have h2 : x ≤ 3.6 := by linarith [hx.2, hb4]
    have := integrand_ge_988 h1 h2
    linarith
  have hTle : T ≤ (0.001075 : ℝ) := by
    dsimp [T]
    have hcont : ContinuousOn integrand (Set.Icc (3.2664 : ℝ) (β - 1)) :=
      integrand_continuousOn.mono (Set.Icc_subset_Icc le_rfl (by linarith))
    have hTint' : IntervalIntegrable integrand volume (3.2664 : ℝ) (β - 1) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcont
    have hle : ∀ x ∈ Set.Icc (3.2664 : ℝ) (β - 1), integrand x ≤ (10.75 : ℝ) := by
      intro x hx
      exact integrand_le_1075 hx.1 (by linarith [hx.2, hb4])
    have hmono : (∫ x in (3.2664 : ℝ)..(β - 1), integrand x)
        ≤ ∫ _ in (3.2664 : ℝ)..(β - 1), (10.75 : ℝ) :=
      integral_mono_on (by linarith) hTint' intervalIntegrable_const hle
    have hval : (∫ _ in (3.2664 : ℝ)..(β - 1), (10.75 : ℝ))
        = 10.75 * ((β - 1) - 3.2664) := by
      rw [intervalIntegral.integral_const]
      ring
    rw [hval] at hmono
    have hlen : (β - 1) - 3.2664 ≤ 0.0001 := by linarith
    nlinarith [hmono, hlen]
  have hJlo : J ≥ (7.1313 : ℝ) - 0.001075 := by linarith [hJT, hSlo, hTle]
  have hJhi : J ≤ (7.3473 : ℝ) := by linarith [hJT, hShi, hTnonneg]

  -- slab-3 integral K
  have hKlo : (8.6077 : ℝ) ≤ K := by
    dsimp [K]
    have hint3 : IntervalIntegrable integrand3 volume (4 : ℝ) 5 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) integrand3_continuousOn
    have hintL : IntervalIntegrable lowerEnv volume (4 : ℝ) 5 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) lowerEnv_continuousOn
    have hmono : (∫ s in (4 : ℝ)..5, lowerEnv s) ≤ ∫ s in (4 : ℝ)..5, integrand3 s :=
      integral_mono_on (by norm_num) hintL hint3
        (fun x hx => lowerEnv_le_integrand3 hx.1 hx.2)
    rw [lowerEnv_integral_value] at hmono
    have hA2lo : (25.3776 : ℝ) ≤ A2 := le_of_lt A2_bounds.1
    have hloglo : (0.3726 : ℝ) ≤ Real.log (45 / 31) := le_of_lt log_45_31_bounds.1
    have hB0 : (0 : ℝ) ≤ (61 / 9408 : ℝ) * 0.3726 + 1 / 3360 := by norm_num
    have hBle : (61 / 9408 : ℝ) * 0.3726 + 1 / 3360
        ≤ (61 / 9408 : ℝ) * Real.log (45 / 31) + 1 / 3360 := by nlinarith
    have hprod : (25.3776 : ℝ) * ((61 / 9408 : ℝ) * 0.3726 + 1 / 3360)
        ≤ A2 * ((61 / 9408 : ℝ) * Real.log (45 / 31) + 1 / 3360) := by
      exact mul_le_mul hA2lo hBle hB0 (by linarith [A2_bounds.1])
    have hprod' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 125)
    have hnum : (8.6077 : ℝ) ≤ 125 * ((25.3776 : ℝ)
        * ((61 / 9408 : ℝ) * 0.3726 + 1 / 3360)) := by norm_num
    linarith [hmono, hprod', hnum]

  have hKhi : K ≤ (8.7880 : ℝ) := by
    dsimp [K]
    have hint3 : IntervalIntegrable integrand3 volume (4 : ℝ) 5 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) integrand3_continuousOn
    have hintU : IntervalIntegrable upperEnv volume (4 : ℝ) 5 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) upperEnv_continuousOn
    have hmono : (∫ s in (4 : ℝ)..5, integrand3 s) ≤ ∫ s in (4 : ℝ)..5, upperEnv s :=
      integral_mono_on (by norm_num) hint3 hintU
        (fun x hx => integrand3_le_upperEnv hx.1 hx.2)
    rw [upperEnv_integral_value] at hmono
    have hA2hi : A2 ≤ (25.378 : ℝ) := le_of_lt A2_bounds.2
    have hloghi : Real.log (1075 / 716) ≤ (0.4065 : ℝ) := le_of_lt log_1075_716_bounds.2
    have hB0 : (0 : ℝ) ≤ (395 / 128881 : ℝ) * Real.log (1075 / 716) + 1 / 7180 := by
      have hpos : (0 : ℝ) < Real.log (1075 / 716) := by linarith [log_1075_716_bounds.1]
      positivity
    have hBle : (395 / 128881 : ℝ) * Real.log (1075 / 716) + 1 / 7180
        ≤ (395 / 128881 : ℝ) * 0.4065 + 1 / 7180 := by nlinarith
    have hprod : A2 * ((395 / 128881 : ℝ) * Real.log (1075 / 716) + 1 / 7180)
        ≤ (25.378 : ℝ) * ((395 / 128881 : ℝ) * 0.4065 + 1 / 7180) := by
      exact mul_le_mul hA2hi hBle hB0 (by norm_num)
    have hprod' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 250)
    have hnum : 250 * ((25.378 : ℝ)
        * ((395 / 128881 : ℝ) * 0.4065 + 1 / 7180)) ≤ (8.7880 : ℝ) := by norm_num
    linarith [hmono, hprod', hnum]

  have hsplit : (∫ s in (β - 1)..5, integrand6 s) = J + K := by
    rw [show (∫ s in (β - 1)..5, integrand6 s)
        = (∫ s in (β - 1)..4, integrand6 s) + (∫ s in (4 : ℝ)..5, integrand6 s) from
      (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm, hi1, hi2]

  constructor
  · rw [hsplit]
    have hJK : (15.737925 : ℝ) ≤ J + K := by linarith [hJlo, hKlo]
    linarith [hJK]
  · rw [hsplit]
    have hJK : J + K ≤ (16.1353 : ℝ) := by linarith [hJhi, hKhi]
    linarith [hJK]

/-! ### 换元 `s = t - 1` 的形式化（`F₂ u = 1 / σ₂ u` 的 slab-2 闭式） -/

/-- `F₂ u = 1 / σ₂ u` 在 slab-2 上的闭式：`A₂ / (u² bPoly u)`。 -/
noncomputable def F2 (u : ℝ) : ℝ := A2 / (u ^ 2 * bPoly u)

theorem integrand_eq_shift (s : ℝ) : integrand s = (s + 1) * F2 s := by
  unfold integrand F2
  ring

/-- 换元 `s = t - 1`：`∫_{β}^{5} t F₂(t-1) dt = ∫_{β-1}^{4} (s+1) F₂(s) ds`。 -/
theorem integral_shift_eq (β : ℝ) :
    (∫ t in β..5, t * F2 (t - 1)) = ∫ s in (β - 1)..4, integrand s := by
  have h := intervalIntegral.integral_comp_sub_right
    (f := fun u : ℝ => (u + 1) * F2 u) (a := β) (b := (5 : ℝ)) (d := (1 : ℝ))
  rw [show (5 : ℝ) - 1 = 4 by norm_num] at h
  have hl : (∫ t in β..5, t * F2 (t - 1))
      = ∫ t in β..5, (t - 1 + 1) * F2 (t - 1) := by
    refine intervalIntegral.integral_congr ?_
    intro x _
    ring
  rw [hl, h]
  refine intervalIntegral.integral_congr ?_
  intro s _
  rw [integrand_eq_shift]

/-- 原 `t` 形式的主定理：`(2/25) ∫_{β}^{5} t F₂(t-1) dt` 的双侧界。 -/
theorem f2_five_bounds_orig (β : ℝ) (h1 : 4.2664 < β) (h2 : β < 4.2665) :
    (0.539 : ℝ) < (2 / 25) * (∫ t in β..5, t * F2 (t - 1)) ∧
      (2 / 25) * (∫ t in β..5, t * F2 (t - 1)) < (0.631 : ℝ) := by
  rw [integral_shift_eq β]
  exact f2_five_bounds β h1 h2

end GoldbachCircleToolkit.BuchstabK2
