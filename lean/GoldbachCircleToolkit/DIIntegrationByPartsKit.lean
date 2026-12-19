import GoldbachCircleToolkit.DIProposition3OscillatoryKit
import Mathlib

/-!
# Discharging the DI repeated integration-by-parts obligation, and the printed range

`DIProposition3OscillatoryKit` states the repeated integration-by-parts step of
printed pages 256--257 as the unproved `Prop` `diIntegrationByPartsObligation`:

  `‖∫ η(t/N) e(ω t + B √t) dt‖ ≤ K · N · (|ω| · N)^{-p}`,

uniformly in `N`, `ω`, `B` and `c`, with `K` depending only on `p`, `θ` and `η`.

This module discharges it, and it also discharges the same integration-by-parts
estimate for every `θ < 2`, the range in which printed p. 229 states (1.27), under
a support refinement that printed p. 256 leaves free.  Both are instances of one
parameterised theorem, so nothing is proved twice.  The module does **not** prove
(1.27) itself.

## Why the support lower bound is a parameter

Printed p. 256 fixes only

  `η(x) = 1` for `x ∈ (1, 2]`,   `η(x) = 0` for `x ∉ (1/2, 3)`.

Nothing is asserted on `[1/2, 1)`.  Upstream reads the support as `[1/2, 3]`, and
on that whole support the pole `s = −μ` of `ρ = 1/Ψ'` can reach the amplitude,
because `|μ| ≤ θ(√2 − 1)` and `√(1/2) = 1/√2 = (√2 − 1) · (2 + √2)/2`.  That is
exactly the threshold `θ < (2 + √2)/2`.

If instead `η` vanishes below some `a` with `θ(√2 − 1) < √a`, then the `s`-interval
is `[√a, √3]`, the pole stays strictly to its left throughout the printed range
`θ < 2`, and the argument below applies verbatim.  Taking `a = 9/10` works for every
`θ < 2`, because `2(√2 − 1) < 6/7 < √(9/10)` (`diIbp_shift_of_paper`).

Note that `a = 1` is **not** available: the support hypothesis would force `η t = 0`
for every `t < 1`, so continuity gives `η 1 = 0`, while `η = 1` on `(1, 2]` gives
`η 1 = 1`.

## The parameterised constants

With `ε(a, θ) = (√a − θ(√2 − 1)) / 2` the widened interval is `[√a − ε, √3 + ε]`,
and the distance from the pole's worst case to the left end is exactly `ε`:

  `(√a − ε) − θ(√2 − 1) = ε`   (`diIbpLo_sub_mu_eq_eps`).

At `a = 1/2` this is `ε = (1 − (2 − √2)θ) / (2 √2)`, the constant of the
`θ < (2 + √2)/2` statement, so the parameterised theorem strictly generalises it
rather than duplicating it; `diIbpEps_supportLo_eq` records the identity.

## The rest of the proof

* **Substitution.**  The change of variables `t = N s²` turns the phase into
  `Ψ(s) = ω N s² + B √N s`, whose derivative `Ψ'(s) = 2 ω N (s + μ)` with
  `μ = B / (2 ω √N)` is **affine** in `s`.  Hence `ρ = 1/Ψ'` has closed-form
  iterated derivatives, and the amplitude becomes `2 N s η(s²)`, which is smooth.
* **Widening.**  On the widened interval the amplitude vanishes on a whole
  neighbourhood of both endpoints, so every integration-by-parts boundary term is
  zero **without** invoking flatness of `η` at the endpoints.
* **Recursion.**  `g_{k+1} = −(g_k ρ)'` stays real-valued; `ℂ` only enters at the
  end.  Because `ρ` has a pole at `s = −μ`, the integration-by-parts step is
  stated in `ContDiffAt` form on the interval, never as global smoothness of `ρ`.
* **Uniform constant.**  The recursion constant `2 A · T^p` is spelled out, with
  `A` depending only on `p`, `θ`, `a` and `η` and
  `T = diIbpTotalConst (diIbpEps a θ) p` depending only on `p`, `θ` and `a`.  This
  is what lets `K` be chosen **before** `N`, `ω`, `B` and `c`.

A note on the smoothness order.  The obligations supply
`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`, that is, `η` is `C^∞`.  The order must not
be a bare `⊤`: in `ContDiff`, `⊤ : WithTop ℕ∞` is `ω`, i.e. analytic, and an
analytic `η` vanishing outside a compact set is identically zero, which would make
the obligation vacuous.

A note on the unused hypotheses: neither `2 ≤ p` nor the bound `|η t| ≤ 1` of the
obligations is used.  Only `0 < N`, `0 < c`, the lower bound on `|ω|`, the bound on
`|B|`, the support hypothesis and `C^∞` smoothness of `η` enter.
-/

public section

namespace GoldbachCircleToolkit

open DIProposition3Oscillatory
open MeasureTheory intervalIntegral Set Filter Topology

/-- The smooth order used throughout: `C^∞`, i.e. the finite top of `ℕ∞`, **not** the
analytic `⊤ : WithTop ℕ∞` (see `diIntegrationByPartsObligation`). -/
abbrev diIbpSmoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Constants -/

/-- The widening `ε(a, θ) = (√a − θ(√2 − 1)) / 2`, half the distance from the pole's
worst case to the left end of the support.  Positive exactly when
`θ(√2 − 1) < √a`. -/
noncomputable def diIbpEps (a θ : ℝ) : ℝ := (Real.sqrt a - θ * (Real.sqrt 2 - 1)) / 2

/-- Lower end of the widened `s`-interval. -/
noncomputable def diIbpLo (a θ : ℝ) : ℝ := Real.sqrt a - diIbpEps a θ

/-- Upper end of the widened `s`-interval. -/
noncomputable def diIbpHi (a θ : ℝ) : ℝ := Real.sqrt diCutoffSupportHi + diIbpEps a θ

/-- The support lower bound used for the printed range `θ < 2`: `9/10` lies above
`θ²(√2 − 1)²` for every `θ < 2` and below `1`, so it is compatible with `η = 1` on
`(1, 2]`. -/
noncomputable def diPaperSupportLo : ℝ := 9 / 10

/-! ### The `s`-variable phase, its inverse derivative, and the amplitude -/

/-- `Ψ(s) = Nω s² + B√N s`, the phase after `t = N s²`. -/
noncomputable def diIbpPhase (N ω B : ℝ) (s : ℝ) : ℝ := ω * N * s ^ 2 + B * Real.sqrt N * s

/-- `μ = B / (2ω√N)`, the location of the pole of `1/Ψ'`. -/
noncomputable def diIbpMu (N ω B : ℝ) : ℝ := B / (2 * ω * Real.sqrt N)

/-- `ρ = 1/Ψ' = (2Nω (s + μ))⁻¹`. -/
noncomputable def diIbpRho (N ω B : ℝ) (s : ℝ) : ℝ := (2 * ω * N * (s + diIbpMu N ω B))⁻¹

/-- The amplitude `2Ns η(s²)` after the substitution. -/
noncomputable def diIbpAmp (N : ℝ) (η : ℝ → ℝ) (s : ℝ) : ℝ := 2 * N * s * η (s ^ 2)

/-- The integration-by-parts recursion `g_{k+1} = −(g_k ρ)'`, `g_0` = amplitude. -/
noncomputable def diIbpSeq (N ω B : ℝ) (η : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => diIbpAmp N η
  | k + 1 => fun s => -deriv (fun s => diIbpSeq N ω B η k s * diIbpRho N ω B s) s

/-! ### Pinning the support constants -/

private lemma sqrt_supportLo : Real.sqrt diCutoffSupportLo = 1 / Real.sqrt 2 := by
  unfold diCutoffSupportLo
  have h : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [h, Real.sqrt_sq (by positivity)]

private lemma sqrt_supportHi : Real.sqrt diCutoffSupportHi = Real.sqrt 3 := by
  unfold diCutoffSupportHi
  rfl

private lemma sqrt_two_mul_sub_one :
    Real.sqrt 2 * (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 * (Real.sqrt 2 - 1)
      = Real.sqrt 2 * Real.sqrt 2 - Real.sqrt 2 := by ring
    _ = 2 - Real.sqrt 2 := by rw [hsq]

private lemma sqrt_two_sub_one_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
  have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  linarith

/-! ### Positivity of the constants -/

private lemma diIbp_support_pos {θ a : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) : 0 < a := by
  have hnn : 0 ≤ θ * (Real.sqrt 2 - 1) := by
    have h1 : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
    positivity
  exact Real.sqrt_pos.mp (lt_of_le_of_lt hnn hθa)

private lemma diIbpEps_pos {a θ : ℝ} (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) :
    0 < diIbpEps a θ := by
  unfold diIbpEps
  linarith

private lemma diIbpLo_pos {a θ : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) : 0 < diIbpLo a θ := by
  unfold diIbpLo diIbpEps
  have hnn : 0 ≤ θ * (Real.sqrt 2 - 1) := by
    have h1 : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
    positivity
  have hsa : 0 < Real.sqrt a := lt_of_le_of_lt hnn hθa
  linarith

private lemma diIbpLo_lt {a θ : ℝ} (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) :
    diIbpLo a θ < Real.sqrt a := by
  unfold diIbpLo
  linarith [diIbpEps_pos hθa]

private lemma diIbpHi_gt {a θ : ℝ} (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) :
    Real.sqrt diCutoffSupportHi < diIbpHi a θ := by
  unfold diIbpHi
  linarith [diIbpEps_pos hθa]

private lemma diIbpLo_le_hi {a θ : ℝ} (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a)
    (ha3 : a ≤ diCutoffSupportHi) : diIbpLo a θ ≤ diIbpHi a θ := by
  unfold diIbpLo diIbpHi
  have hε : 0 < diIbpEps a θ := diIbpEps_pos hθa
  have h1 : Real.sqrt a ≤ Real.sqrt diCutoffSupportHi := Real.sqrt_le_sqrt ha3
  linarith

/-- At `a = diCutoffSupportLo` the parameterised widening is the constant
`(1 − (2 − √2)θ) / (2 √2)` of the `θ < (2 + √2)/2` statement. -/
theorem diIbpEps_supportLo_eq (θ : ℝ) :
    diIbpEps diCutoffSupportLo θ = (1 - (2 - Real.sqrt 2) * θ) / (2 * Real.sqrt 2) := by
  unfold diIbpEps
  rw [sqrt_supportLo]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero two_ne_zero h2)]
  have hinv : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel h2
  calc (1 / Real.sqrt 2 - θ * (Real.sqrt 2 - 1)) * (2 * Real.sqrt 2)
      = (Real.sqrt 2 * (1 / Real.sqrt 2)) * 2 -
          θ * (Real.sqrt 2 * (Real.sqrt 2 - 1)) * 2 := by ring
    _ = 1 * 2 - θ * (2 - Real.sqrt 2) * 2 := by rw [hinv, sqrt_two_mul_sub_one]
    _ = (1 - (2 - Real.sqrt 2) * θ) * 2 := by ring

/-! ### The pole stays away from the widened interval -/

private lemma diIbpMu_abs_le {N ω B c θ : ℝ} (hθ0 : 0 < θ) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) :
    |diIbpMu N ω B| ≤ θ * (Real.sqrt 2 - 1) := by
  unfold diIbpMu
  have hω0 : 0 < |ω| := lt_of_lt_of_le (by positivity) hω
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hnn : 0 ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N := by
    have h1 : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
    positivity
  have hB' : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N * |ω| := by
    have h1 : 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c ≤
        2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N * |ω| := by
      rw [div_le_iff₀ hc]
      have h3 : 1 ≤ |ω| * c := by
        have : 1 / c * c ≤ |ω| * c := mul_le_mul_of_nonneg_right hω hc.le
        have hc0 : 1 / c * c = 1 := one_div_mul_cancel hc.ne'
        linarith
      nlinarith
    linarith
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsN]
  have hden : 0 < 2 * |ω| * Real.sqrt N := by positivity
  rw [div_le_iff₀ hden]
  calc |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N * |ω| := hB'
    _ = θ * (Real.sqrt 2 - 1) * (2 * |ω| * Real.sqrt N) := by ring

/-- The key distance identity: the widened lower end is exactly `ε` away from `−μ`'s
worst case. -/
private lemma diIbpLo_sub_mu_eq_eps (a θ : ℝ) :
    diIbpLo a θ - θ * (Real.sqrt 2 - 1) = diIbpEps a θ := by
  unfold diIbpLo diIbpEps
  ring

private lemma diIbpShift_ge_eps {N ω B c θ a s : ℝ} (hθ0 : 0 < θ) (hN : 0 < N)
    (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    diIbpEps a θ ≤ s + diIbpMu N ω B := by
  have hμ := diIbpMu_abs_le hθ0 hN hc hω hB
  have hkey := diIbpLo_sub_mu_eq_eps a θ
  have h1 : diIbpLo a θ ≤ s := hs.1
  have h2 : -(θ * (Real.sqrt 2 - 1)) ≤ diIbpMu N ω B := by
    have := neg_abs_le (diIbpMu N ω B)
    linarith
  linarith

private lemma diIbpShift_pos {N ω B c θ a s : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    0 < s + diIbpMu N ω B :=
  lt_of_lt_of_le (diIbpEps_pos hθa) (diIbpShift_ge_eps hθ0 hN hc hω hB hs)

/-- The printed range `θ < 2` gives the pole separation at `a = 9/10`. -/
theorem diIbp_shift_of_paper {θ : ℝ} (hθ : θ < 2) :
    θ * (Real.sqrt 2 - 1) < Real.sqrt diPaperSupportLo := by
  unfold diPaperSupportLo
  have hnn : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
  have h1 : θ * (Real.sqrt 2 - 1) ≤ 2 * (Real.sqrt 2 - 1) :=
    mul_le_mul_of_nonneg_right hθ.le hnn
  have h2 : Real.sqrt 2 < 10 / 7 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 10 / 7)).mpr (by norm_num)
  have h3 : 2 * (Real.sqrt 2 - 1) < 6 / 7 := by linarith
  have h4 : (6 / 7 : ℝ) < Real.sqrt (9 / 10 : ℝ) :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 7)).mpr (by norm_num)
  linarith

/-- The existing threshold `θ < (2 + √2)/2` gives the pole separation at
`a = diCutoffSupportLo = 1/2`. -/
theorem diIbp_shift_of_threshold {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) :
    θ * (Real.sqrt 2 - 1) < Real.sqrt diCutoffSupportLo := by
  have hm : 0 < 1 - (2 - Real.sqrt 2) * θ := diFullSupportMargin_pos hθ
  rw [sqrt_supportLo]
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hpos]
  have hid : θ * (Real.sqrt 2 - 1) * Real.sqrt 2 = (2 - Real.sqrt 2) * θ := by
    calc θ * (Real.sqrt 2 - 1) * Real.sqrt 2
        = θ * (Real.sqrt 2 * (Real.sqrt 2 - 1)) := by ring
      _ = θ * (2 - Real.sqrt 2) := by rw [sqrt_two_mul_sub_one]
      _ = (2 - Real.sqrt 2) * θ := by ring
  linarith

/-! ### Smoothness of the phase, `ρ` and the amplitude -/

private lemma contDiff_diIbpPhase (N ω B : ℝ) : ContDiff ℝ diIbpSmoothOrder (diIbpPhase N ω B) := by
  unfold diIbpPhase
  have hp : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
  exact (contDiff_const.mul hp).add (contDiff_const.mul contDiff_id)

private lemma deriv_diIbpPhase (N ω B s : ℝ) :
    deriv (diIbpPhase N ω B) s = 2 * ω * N * s + B * Real.sqrt N := by
  unfold diIbpPhase
  have h1 : HasDerivAt (fun s : ℝ => ω * N * s ^ 2) (ω * N * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (ω * N)
  have h2 : HasDerivAt (fun s : ℝ => B * Real.sqrt N * s) (B * Real.sqrt N) s := by
    simpa using (hasDerivAt_id' s).const_mul (B * Real.sqrt N)
  have h3 : HasDerivAt (fun s : ℝ => ω * N * s ^ 2 + B * Real.sqrt N * s)
      (ω * N * (2 * s) + B * Real.sqrt N) s := h1.add h2
  rw [h3.deriv]
  ring

private lemma diIbpRho_mul_deriv_phase {N ω B c θ a s : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    diIbpRho N ω B s * deriv (diIbpPhase N ω B) s = 1 := by
  have hshift := diIbpShift_pos hθ0 hθa hN hc hω hB hs
  have hω0 : 0 < |ω| := lt_of_lt_of_le (by positivity) hω
  have hωne : ω ≠ 0 := fun h => by simp [h] at hω0
  unfold diIbpRho
  rw [deriv_diIbpPhase]
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have h2 : 2 * ω * N * (s + diIbpMu N ω B) = 2 * ω * N * s + B * Real.sqrt N := by
    unfold diIbpMu
    field_simp [hωne, hN.ne', hsN]
    linear_combination -B * hsqN
  rw [h2]
  have hne : 2 * ω * N * s + B * Real.sqrt N ≠ 0 := by
    rw [← h2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hωne) hN.ne') hshift.ne'
  exact inv_mul_cancel₀ hne

private lemma contDiffAt_diIbpRho {N ω B c θ a s : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    ContDiffAt ℝ diIbpSmoothOrder (diIbpRho N ω B) s := by
  have hshift := diIbpShift_pos hθ0 hθa hN hc hω hB hs
  have hω0 : 0 < |ω| := lt_of_lt_of_le (by positivity) hω
  have hωne : ω ≠ 0 := fun h => by simp [h] at hω0
  unfold diIbpRho
  have h1 : ContDiffAt ℝ diIbpSmoothOrder
      (fun s : ℝ => 2 * ω * N * (s + diIbpMu N ω B)) s :=
    contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)
  have hne : 2 * ω * N * (s + diIbpMu N ω B) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hωne) hN.ne') hshift.ne'
  exact h1.inv hne

private lemma contDiff_diIbpAmp {N : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ diIbpSmoothOrder η) :
    ContDiff ℝ diIbpSmoothOrder (diIbpAmp N η) := by
  unfold diIbpAmp
  have hp : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
  exact (contDiff_const.mul contDiff_id).mul (hη.comp hp)

/-! ### `g_k` is smooth on the widened interval and vanishes off the support -/

private lemma contDiffAt_diIbpSeq {N ω B c θ a : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    ContDiffAt ℝ diIbpSmoothOrder (diIbpSeq N ω B η k) s := by
  induction k generalizing s with
  | zero =>
    exact (contDiff_diIbpAmp hη).contDiffAt
  | succ k ih =>
    have hρ := contDiffAt_diIbpRho hθ0 hθa hN hc hω hB hs
    have hk := ih hs
    have hmul : ContDiffAt ℝ diIbpSmoothOrder
        (fun s => diIbpSeq N ω B η k s * diIbpRho N ω B s) s := hk.mul hρ
    have hd : ContDiffAt ℝ diIbpSmoothOrder
        (fun s => deriv (fun s => diIbpSeq N ω B η k s * diIbpRho N ω B s) s) s :=
      hmul.derivWithin (m := diIbpSmoothOrder) (by simp)
    exact hd.neg

private lemma diIbpSeq_eq_zero_of_outside {N ω B : ℝ} {η : ℝ → ℝ} {a : ℝ}
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (ha0 : 0 ≤ a) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.sqrt a) ∪ Ioi (Real.sqrt diCutoffSupportHi)) :
    diIbpSeq N ω B η k s = 0 := by
  have hopen : IsOpen (Ioo (0 : ℝ) (Real.sqrt a) ∪
      Ioi (Real.sqrt diCutoffSupportHi)) := isOpen_Ioo.union isOpen_Ioi
  induction k generalizing s with
  | zero =>
    unfold diIbpSeq diIbpAmp
    have hη0 : η (s ^ 2) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp (s ^ 2) hne
      rcases hs with ⟨hs0, hs1⟩ | hs1
      · have hsq : s ^ 2 < a := by
          have h5 : s ^ 2 < (Real.sqrt a) ^ 2 := by
            rw [sq_lt_sq, abs_of_nonneg hs0.le, abs_of_nonneg (Real.sqrt_nonneg a)]
            exact hs1
          have h6 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0
          linarith
        linarith
      · have hsq : diCutoffSupportHi < s ^ 2 := by
          have hnn : 0 ≤ Real.sqrt diCutoffSupportHi := Real.sqrt_nonneg _
          have h5 : (Real.sqrt diCutoffSupportHi) ^ 2 < s ^ 2 := by
            rw [sq_lt_sq, abs_of_nonneg hnn, abs_of_nonneg (le_trans hnn hs1.le)]
            exact hs1
          have h6 : (Real.sqrt diCutoffSupportHi) ^ 2 = diCutoffSupportHi :=
            Real.sq_sqrt (by unfold diCutoffSupportHi; norm_num)
          linarith
        linarith
    rw [hη0, mul_zero]
  | succ k ih =>
    unfold diIbpSeq
    have hev : (fun s' => diIbpSeq N ω B η k s' * diIbpRho N ω B s') =ᶠ[nhds s]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hs] with s' hs'
      rw [ih hs', zero_mul]
    have hd : deriv (fun s' => diIbpSeq N ω B η k s' * diIbpRho N ω B s') s = 0 := by
      rw [hev.deriv_eq]
      simp
    rw [hd, neg_zero]

/-! ### Bounds on the iterated derivatives

`diIbpRhoBound ε m` is the supremum bound on `‖ρ^{(m)}‖` on the widened interval, measured
in units of `1/(N|ω|)`.  One integration-by-parts step at derivative order `j` multiplies the
constant by `diIbpStepConst ε j`, and `diIbpTotalConst ε p` bounds all of those at once. -/

/-- The bound on `‖ρ^{(m)}‖` on the widened interval, in units of `1/(N|ω|)`. -/
noncomputable def diIbpRhoBound (ε : ℝ) (m : ℕ) : ℝ := (m.factorial : ℝ) / (2 * ε ^ (m + 1))

/-- The Leibniz constant produced by one integration-by-parts step at derivative order `j`. -/
noncomputable def diIbpStepConst (ε : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ) * diIbpRhoBound ε (j + 1 - i)

/-- The uniform Leibniz constant for all orders `j ≤ p`. -/
noncomputable def diIbpTotalConst (ε : ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (p + 1), diIbpStepConst ε j

private lemma diIbpRhoBound_nonneg {ε : ℝ} (hε : 0 < ε) (m : ℕ) : 0 ≤ diIbpRhoBound ε m := by
  unfold diIbpRhoBound
  have : 0 < ε ^ (m + 1) := pow_pos hε _
  positivity

private lemma diIbpStepConst_nonneg {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 ≤ diIbpStepConst ε j := by
  unfold diIbpStepConst
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (diIbpRhoBound_nonneg hε _)

private lemma diIbpTotalConst_nonneg {ε : ℝ} (hε : 0 < ε) (p : ℕ) : 0 ≤ diIbpTotalConst ε p :=
  Finset.sum_nonneg fun j _ => diIbpStepConst_nonneg hε j

private lemma diIbpStepConst_le_total {ε : ℝ} (hε : 0 < ε) {j p : ℕ} (hj : j ≤ p) :
    diIbpStepConst ε j ≤ diIbpTotalConst ε p := by
  unfold diIbpTotalConst
  exact Finset.single_le_sum (fun i _ => diIbpStepConst_nonneg hε i)
    (Finset.mem_range.mpr (by omega))

/-- Closed form for the iterated derivatives of `s ↦ (s + μ)⁻¹` away from the pole. -/
private lemma diIbp_iteratedDeriv_inv_shift (μ : ℝ) (m : ℕ) (s : ℝ) (hs : s + μ ≠ 0) :
    iteratedDeriv m (fun s : ℝ => (s + μ)⁻¹) s =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((s + μ)⁻¹) ^ (m + 1) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hL : iteratedDeriv m (fun s : ℝ => (s + μ)⁻¹) =ᶠ[nhds s]
        fun s => (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((s + μ)⁻¹) ^ (m + 1) := by
      have hopen : IsOpen {s' : ℝ | s' + μ ≠ 0} := by
        have heq : {s' : ℝ | s' + μ ≠ 0} = (fun s' : ℝ => s' + μ) ⁻¹' {z : ℝ | z ≠ 0} := rfl
        rw [heq]
        exact isOpen_ne.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hs] with s' hs'
      exact ih s' hs'
    rw [hL.deriv_eq]
    have hd0' : HasDerivAt (fun s : ℝ => (s + μ)⁻¹) (-1 / (s + μ) ^ 2) s :=
      ((hasDerivAt_id' s).add_const μ).inv hs
    have hsq : -1 / (s + μ) ^ 2 = -(((s + μ)⁻¹) ^ 2) := by
      rw [div_eq_mul_inv, inv_pow]
      ring
    rw [hsq] at hd0'
    have hd1 : HasDerivAt (fun s : ℝ => ((s + μ)⁻¹) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * ((s + μ)⁻¹) ^ m * (-(((s + μ)⁻¹) ^ 2))) s := hd0'.pow (m + 1)
    have hd2 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ m * (m.factorial : ℝ) * ((s + μ)⁻¹) ^ (m + 1))
        ((-1 : ℝ) ^ m * (m.factorial : ℝ) *
          (((m + 1 : ℕ) : ℝ) * ((s + μ)⁻¹) ^ m * (-(((s + μ)⁻¹) ^ 2)))) s :=
      hd1.const_mul _
    rw [hd2.deriv]
    have hpow : ((s + μ)⁻¹) ^ m * ((s + μ)⁻¹) ^ 2 = ((s + μ)⁻¹) ^ (m + 2) := by
      rw [← pow_add]
    have hfact : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    calc (-1 : ℝ) ^ m * (m.factorial : ℝ) *
          (((m + 1 : ℕ) : ℝ) * ((s + μ)⁻¹) ^ m * (-(((s + μ)⁻¹) ^ 2)))
        = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
          (-(((s + μ)⁻¹) ^ m * ((s + μ)⁻¹) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ m * ((m + 1).factorial : ℝ) * (-(((s + μ)⁻¹) ^ (m + 2))) := by
          rw [hfact, hpow]
      _ = (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * ((s + μ)⁻¹) ^ (m + 1 + 1) := by
          rw [pow_succ]; ring

private lemma diIbpRho_eq (N ω B s : ℝ) :
    diIbpRho N ω B s = (2 * ω * N)⁻¹ * (s + diIbpMu N ω B)⁻¹ := by
  unfold diIbpRho
  rw [mul_inv]

/-- The bound on `‖ρ^{(m)}‖` on the widened interval. -/
private lemma norm_iteratedDeriv_rho_le {N ω B c θ a : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) (m : ℕ)
    {s : ℝ} (hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)) :
    ‖iteratedDeriv m (diIbpRho N ω B) s‖ ≤
      diIbpRhoBound (diIbpEps a θ) m / (N * |ω|) := by
  have hshift := diIbpShift_pos hθ0 hθa hN hc hω hB hs
  have hge := diIbpShift_ge_eps hθ0 hN hc hω hB hs
  have hε := diIbpEps_pos hθa
  have hω0 : 0 < |ω| := lt_of_lt_of_le (by positivity) hω
  have hωne : ω ≠ 0 := fun h => by simp [h] at hω0
  have hfun : diIbpRho N ω B = fun s => (2 * ω * N)⁻¹ * (s + diIbpMu N ω B)⁻¹ := by
    funext s'; exact diIbpRho_eq N ω B s'
  rw [hfun, iteratedDeriv_const_mul_field, diIbp_iteratedDeriv_inv_shift _ m s hshift.ne']
  have hnorm : ‖(2 * ω * N)⁻¹ * ((-1 : ℝ) ^ m * (m.factorial : ℝ) *
      ((s + diIbpMu N ω B)⁻¹) ^ (m + 1))‖ =
      (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((s + diIbpMu N ω B)⁻¹) ^ (m + 1) := by
    have ha : ‖(2 * ω * N)⁻¹‖ = (2 * |ω| * N)⁻¹ := by
      rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hN]
    have hb : ‖(-1 : ℝ) ^ m * (m.factorial : ℝ)‖ = (m.factorial : ℝ) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hc : ‖((s + diIbpMu N ω B)⁻¹) ^ (m + 1)‖ = ((s + diIbpMu N ω B)⁻¹) ^ (m + 1) := by
      rw [Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hshift]
    rw [norm_mul, norm_mul, ha, hb, hc]
    ring
  rw [hnorm]
  have hinv : (s + diIbpMu N ω B)⁻¹ ≤ (diIbpEps a θ)⁻¹ :=
    inv_anti₀ hε hge
  have hpow : ((s + diIbpMu N ω B)⁻¹) ^ (m + 1) ≤ ((diIbpEps a θ)⁻¹) ^ (m + 1) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hshift.le) hinv _
  have h5 : (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((diIbpEps a θ)⁻¹) ^ (m + 1) =
      diIbpRhoBound (diIbpEps a θ) m / (N * |ω|) := by
    unfold diIbpRhoBound
    rw [inv_pow]
    have hN0 : N ≠ 0 := hN.ne'
    have hω0' : |ω| ≠ 0 := hω0.ne'
    field_simp [hN0, hω0', (pow_pos hε _).ne']
  calc (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((s + diIbpMu N ω B)⁻¹) ^ (m + 1)
      ≤ (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((diIbpEps a θ)⁻¹) ^ (m + 1) := by gcongr
    _ = diIbpRhoBound (diIbpEps a θ) m / (N * |ω|) := h5

/-! ### The integration-by-parts step, in `ContDiffAt` form

`ρ(s) = (2Nω(s + μ))⁻¹` has a pole at `s = −μ`, so it is **not** globally smooth and no
`ContDiff ℝ ∞ ρ` hypothesis is available.  The lemma below is the version this module
needs, with smoothness of `g`, `ρ` and `Ψ` only on the integration interval. -/

theorem diIbp_step {a b : ℝ} {g ρ : ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hg : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ diIbpSmoothOrder g s)
    (hρ : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ diIbpSmoothOrder ρ s)
    (hΨ : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ diIbpSmoothOrder Ψ s)
    (hinv : ∀ s ∈ Set.uIcc a b, ρ s * deriv Ψ s = 1)
    (ha : g a = 0) (hb : g b = 0) :
    (∫ s in a..b, ((g s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (Ψ s : ℂ))) =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ s in a..b, (((-deriv (fun s => g s * ρ s) s) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (Ψ s : ℂ)) := by
  set v : ℝ → ℂ := fun s => Complex.exp (2 * Real.pi * Complex.I * (Ψ s : ℂ))
  set u : ℝ → ℂ := fun s => ((g s * ρ s : ℝ) : ℂ)
  set u' : ℝ → ℂ := fun s => ((deriv (fun s => g s * ρ s) s : ℝ) : ℂ)
  set v' : ℝ → ℂ := fun s => v s * ((2 * Real.pi * Complex.I) * ((deriv Ψ s : ℝ) : ℂ))
  have hu : ∀ s ∈ Set.uIcc a b, HasDerivAt u (u' s) s := fun s hs => by
    have hmul : ContDiffAt ℝ diIbpSmoothOrder (fun s => g s * ρ s) s := (hg s hs).mul (hρ s hs)
    have hd : HasDerivAt (fun s => g s * ρ s) (deriv (fun s => g s * ρ s) s) s :=
      (hmul.differentiableAt (by simp)).hasDerivAt
    exact hd.ofReal_comp
  have hv : ∀ s ∈ Set.uIcc a b, HasDerivAt v (v' s) s := fun s hs => by
    have hdΨ : HasDerivAt Ψ (deriv Ψ s) s := ((hΨ s hs).differentiableAt (by simp)).hasDerivAt
    have hd1 : HasDerivAt (fun s : ℝ => (Ψ s : ℂ)) (((deriv Ψ s : ℝ) : ℂ)) s :=
      hdΨ.ofReal_comp
    have hd2 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I) * (Ψ s : ℂ))
        ((2 * Real.pi * Complex.I) * ((deriv Ψ s : ℝ) : ℂ)) s := hd1.const_mul _
    exact hd2.cexp
  have hcont_u' : ContinuousOn u' (Set.uIcc a b) := by
    intro s hs
    have hmul : ContDiffAt ℝ diIbpSmoothOrder (fun s => g s * ρ s) s := (hg s hs).mul (hρ s hs)
    have hcd : ContinuousAt (deriv (fun s => g s * ρ s)) s :=
      (hmul.derivWithin (m := diIbpSmoothOrder) (by simp)).continuousAt
    have hc : ContinuousAt u' s := (Complex.ofRealCLM.continuous.continuousAt).comp hcd
    exact hc.continuousWithinAt
  have hcont_v' : ContinuousOn v' (Set.uIcc a b) := by
    intro s hs
    have hcv : ContinuousAt v s := by
      have hcΨ : ContinuousAt (fun s : ℝ => (Ψ s : ℂ)) s :=
        (Complex.ofRealCLM.continuous.continuousAt).comp (hΨ s hs).continuousAt
      exact (Complex.continuous_exp.continuousAt).comp
        ((continuousAt_const).mul hcΨ)
    have hcdΨ : ContinuousAt (fun s : ℝ => ((deriv Ψ s : ℝ) : ℂ)) s := by
      have hd : ContinuousAt (deriv Ψ) s :=
        ((hΨ s hs).derivWithin (m := diIbpSmoothOrder) (by simp)).continuousAt
      exact (Complex.ofRealCLM.continuous.continuousAt).comp hd
    exact (hcv.mul ((continuousAt_const).mul hcdΨ)).continuousWithinAt
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := u) (u' := u') (v := v) (v' := v') hu hv
    (hcont_u'.intervalIntegrable) (hcont_v'.intervalIntegrable)
  have hlhs : (∫ s in a..b, u s * v' s) =
      (2 * Real.pi * Complex.I) * ∫ s in a..b, ((g s : ℝ) : ℂ) * v s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have h1 := hinv s hs
    calc u s * v' s
        = ((g s : ℝ) : ℂ) * v s * ((ρ s * deriv Ψ s : ℝ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
            dsimp only [u, v', v]; push_cast; ring
      _ = ((g s : ℝ) : ℂ) * v s * (1 : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [h1]; push_cast; ring
      _ = (2 * Real.pi * Complex.I) * (((g s : ℝ) : ℂ) * v s) := by ring
  have hua : u a = 0 := by simp [u, ha]
  have hub : u b = 0 := by simp [u, hb]
  rw [hlhs, hua, hub, zero_mul, zero_mul, sub_zero, zero_sub] at key
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hstep : (∫ s in a..b, ((g s : ℝ) : ℂ) * v s) =
      (1 / (2 * Real.pi * Complex.I)) * -(∫ s in a..b, u' s * v s) := by
    have hk : (2 * Real.pi * Complex.I) * (∫ s in a..b, ((g s : ℝ) : ℂ) * v s) =
        -(∫ s in a..b, u' s * v s) := key
    calc (∫ s in a..b, ((g s : ℝ) : ℂ) * v s)
        = (2 * Real.pi * Complex.I)⁻¹ *
            ((2 * Real.pi * Complex.I) * ∫ s in a..b, ((g s : ℝ) : ℂ) * v s) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (2 * Real.pi * Complex.I)⁻¹ * -(∫ s in a..b, u' s * v s) := by rw [hk]
      _ = (1 / (2 * Real.pi * Complex.I)) * -(∫ s in a..b, u' s * v s) := by rw [one_div]
  rw [hstep]
  congr 1
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_
  intro s _
  dsimp only [u', v]
  push_cast
  ring

/-! ### Iterating the step, and the interval estimate -/

private lemma diIbpLo_mem_outside {a θ : ℝ} (hθ0 : 0 < θ)
    (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) :
    diIbpLo a θ ∈ Ioo 0 (Real.sqrt a) ∪ Ioi (Real.sqrt diCutoffSupportHi) :=
  Or.inl ⟨diIbpLo_pos hθ0 hθa, diIbpLo_lt hθa⟩

private lemma diIbpHi_mem_outside {a θ : ℝ} (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) :
    diIbpHi a θ ∈ Ioo 0 (Real.sqrt a) ∪ Ioi (Real.sqrt diCutoffSupportHi) :=
  Or.inr (diIbpHi_gt hθa)

/-- **The `p`-fold integration by parts.**  Iterating `diIbp_step` on the widened interval,
where every boundary term vanishes because the amplitude is zero on a neighbourhood of both
endpoints. -/
theorem diIbp_iterate {N ω B c a θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a)
    (ha3 : a ≤ diCutoffSupportHi) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (k : ℕ) :
    (∫ s in diIbpLo a θ..diIbpHi a θ,
        ((diIbpSeq N ω B η 0 s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))) =
      (1 / (2 * Real.pi * Complex.I)) ^ k *
        ∫ s in diIbpLo a θ..diIbpHi a θ,
          ((diIbpSeq N ω B η k s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)) := by
  have ha0 : 0 ≤ a := (diIbp_support_pos hθ0 hθa).le
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have hab := diIbpLo_le_hi hθa ha3
    have hmem : ∀ s ∈ Set.uIcc (diIbpLo a θ) (diIbpHi a θ),
        s ∈ Icc (diIbpLo a θ) (diIbpHi a θ) := by
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      exact hs
    have hstep : (∫ s in diIbpLo a θ..diIbpHi a θ,
        ((diIbpSeq N ω B η k s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))) =
        (1 / (2 * Real.pi * Complex.I)) *
          ∫ s in diIbpLo a θ..diIbpHi a θ,
            ((diIbpSeq N ω B η (k + 1) s : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)) :=
      diIbp_step (a := diIbpLo a θ) (b := diIbpHi a θ)
        (g := diIbpSeq N ω B η k) (ρ := diIbpRho N ω B) (Ψ := diIbpPhase N ω B)
        (fun s hs => contDiffAt_diIbpSeq hθ0 hθa hN hc hω hB hη k (hmem s hs))
        (fun s hs => contDiffAt_diIbpRho hθ0 hθa hN hc hω hB (hmem s hs))
        (fun s _ => (contDiff_diIbpPhase N ω B).contDiffAt)
        (fun s hs => diIbpRho_mul_deriv_phase hθ0 hθa hN hc hω hB (hmem s hs))
        (diIbpSeq_eq_zero_of_outside hsupp ha0 k (diIbpLo_mem_outside hθ0 hθa))
        (diIbpSeq_eq_zero_of_outside hsupp ha0 k (diIbpHi_mem_outside hθa))
    rw [ih, hstep, pow_succ]
    ring

/-! ### The constant must be chosen **before** `N`, `ω`, `B` and `c`

An existentially quantified recursion constant can only be produced after `N`, `ω`, `B` and `c`
are fixed, whereas the obligations quantify `∃ K` first.  The two lemmas below make the
constant explicit: `A` depends only on `p` and `η`, and
`T = diIbpTotalConst (diIbpEps a θ) p` depends only on `p`, `θ` and `a`. -/

private lemma exists_uniform_amp_bound {η : ℝ → ℝ}
    (hη : ContDiff ℝ diIbpSmoothOrder η) (p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ p, ∀ s ∈ Icc a b,
      ‖iteratedDeriv j (fun s : ℝ => s * η (s ^ 2)) s‖ ≤ A := by
  have hf : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s * η (s ^ 2)) := by
    have hp : ContDiff ℝ diIbpSmoothOrder (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
    exact contDiff_id.mul (hη.comp hp)
  have hcont : ∀ j : ℕ, Continuous (iteratedDeriv j (fun s : ℝ => s * η (s ^ 2))) :=
    fun j => hf.continuous_iteratedDeriv j (by simp)
  choose C hC using fun j : ℕ =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont j).continuousOn
  have hCnonneg : ∀ j, 0 ≤ C j := fun j =>
    (norm_nonneg _).trans (hC j a (left_mem_Icc.mpr hab))
  refine ⟨∑ j ∈ Finset.range (p + 1), C j, Finset.sum_nonneg fun j _ => hCnonneg j, ?_⟩
  intro j hj s hs
  have hmem : j ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  exact (hC j s hs).trans (Finset.single_le_sum (fun i _ => hCnonneg i) hmem)

/-- The recursion bound with the constant `2A · T^k` spelled out, so that it is visibly
independent of `N`, `ω`, `B` and `c`. -/
lemma norm_iteratedDeriv_seq_le_explicit {N ω B c a θ : ℝ} {η : ℝ → ℝ} {A : ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η) (p : ℕ) (hA0 : 0 ≤ A)
    (hA : ∀ j ≤ p, ∀ s ∈ Icc (diIbpLo a θ) (diIbpHi a θ),
      ‖iteratedDeriv j (fun s : ℝ => s * η (s ^ 2)) s‖ ≤ A)
    (k : ℕ) (hk : k ≤ p) :
    ∀ j ≤ p - k, ∀ s ∈ Icc (diIbpLo a θ) (diIbpHi a θ),
      ‖iteratedDeriv j (diIbpSeq N ω B η k) s‖ ≤
        2 * A * diIbpTotalConst (diIbpEps a θ) p ^ k * N * (N * |ω|)⁻¹ ^ k := by
  have hε := diIbpEps_pos hθa
  have hT0 : 0 ≤ diIbpTotalConst (diIbpEps a θ) p := diIbpTotalConst_nonneg hε p
  induction k with
  | zero =>
    intro j hj s hs
    simp only [pow_zero, mul_one]
    change ‖iteratedDeriv j (diIbpAmp N η) s‖ ≤ 2 * A * N
    have hfun : diIbpAmp N η = fun s => (2 * N) * (s * η (s ^ 2)) := by
      funext s'; unfold diIbpAmp; ring
    rw [hfun, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs]
    have hNabs : |2 * N| = 2 * N := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hN]
    rw [hNabs]
    have h := hA j (by omega) s hs
    calc 2 * N * ‖iteratedDeriv j (fun s : ℝ => s * η (s ^ 2)) s‖
        ≤ 2 * N * A := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * A * N := by ring
  | succ k ih =>
    intro j hj s hs
    have hC := ih (by omega)
    set T := diIbpTotalConst (diIbpEps a θ) p
    set D := 2 * A * T ^ k
    have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) hA0) (pow_nonneg hT0 k)
    have hstep : iteratedDeriv j (diIbpSeq N ω B η (k + 1)) s =
        - iteratedDeriv (j + 1) (diIbpSeq N ω B η k * diIbpRho N ω B) s := by
      have h1 : diIbpSeq N ω B η (k + 1) =
          fun s => -deriv (diIbpSeq N ω B η k * diIbpRho N ω B) s := rfl
      rw [h1, iteratedDeriv_fun_neg, ← iteratedDeriv_succ']
    rw [hstep, norm_neg]
    have hgk : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (diIbpSeq N ω B η k) s :=
      (contDiffAt_diIbpSeq hθ0 hθa hN hc hω hB hη k hs).of_le (by simp)
    have hρk : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (diIbpRho N ω B) s :=
      (contDiffAt_diIbpRho hθ0 hθa hN hc hω hB hs).of_le (by simp)
    rw [iteratedDeriv_mul hgk hρk]
    have hsum : ‖∑ i ∈ Finset.range (j + 2),
        ((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
          iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ ≤
        D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps a θ) j := by
      calc ‖∑ i ∈ Finset.range (j + 2),
              ((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
                iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖
          ≤ ∑ i ∈ Finset.range (j + 2),
              ‖((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
                iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (j + 2),
              ((j + 1).choose i : ℝ) * (D * N * (N * |ω|)⁻¹ ^ k) *
                (diIbpRhoBound (diIbpEps a θ) (j + 1 - i) / (N * |ω|)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ j + 1 := by
              rw [Finset.mem_range] at hi; omega
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 : ‖iteratedDeriv i (diIbpSeq N ω B η k) s‖ ≤
                D * N * (N * |ω|)⁻¹ ^ k := hC i (by omega) s hs
            have h2 : ‖iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ ≤
                diIbpRhoBound (diIbpEps a θ) (j + 1 - i) / (N * |ω|) :=
              norm_iteratedDeriv_rho_le hθ0 hθa hN hc hω hB (j + 1 - i) hs
            have hnn : (0 : ℝ) ≤ ((j + 1).choose i : ℝ) := Nat.cast_nonneg _
            have hNN : 0 ≤ D * N * (N * |ω|)⁻¹ ^ k :=
              mul_nonneg (mul_nonneg hD0 hN.le)
                (pow_nonneg (inv_nonneg.mpr (mul_nonneg hN.le (abs_nonneg ω))) k)
            calc ((j + 1).choose i : ℝ) * ‖iteratedDeriv i (diIbpSeq N ω B η k) s‖ *
                  ‖iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖
                ≤ ((j + 1).choose i : ℝ) * (D * N * (N * |ω|)⁻¹ ^ k) *
                    ‖iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ := by
                  have h3 := mul_le_mul_of_nonneg_left h1 hnn
                  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
              _ ≤ ((j + 1).choose i : ℝ) * (D * N * (N * |ω|)⁻¹ ^ k) *
                    (diIbpRhoBound (diIbpEps a θ) (j + 1 - i) / (N * |ω|)) :=
                  mul_le_mul_of_nonneg_left h2 (mul_nonneg hnn hNN)
        _ = D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps a θ) j := by
            unfold diIbpStepConst
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ]
            ring
    have hT' : diIbpStepConst (diIbpEps a θ) j ≤ T := diIbpStepConst_le_total hε (by omega)
    have hNN' : 0 ≤ D * N * (N * |ω|)⁻¹ ^ (k + 1) :=
      mul_nonneg (mul_nonneg hD0 hN.le)
        (pow_nonneg (inv_nonneg.mpr (mul_nonneg hN.le (abs_nonneg ω))) (k + 1))
    have hDT : D * T = 2 * A * T ^ (k + 1) := by
      dsimp only [D]
      rw [pow_succ]
      ring
    calc ‖∑ i ∈ Finset.range (j + 2),
            ((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
              iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖
        ≤ D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps a θ) j := hsum
      _ ≤ D * N * (N * |ω|)⁻¹ ^ (k + 1) * T :=
          mul_le_mul_of_nonneg_left hT' hNN'
      _ = (D * T) * N * (N * |ω|)⁻¹ ^ (k + 1) := by ring
      _ = 2 * A * T ^ (k + 1) * N * (N * |ω|)⁻¹ ^ (k + 1) := by rw [hDT]

/-- **The interval estimate, with the recursion constant as an explicit parameter.** -/
theorem diIbp_interval_bound_of {N ω B c a θ : ℝ} {η : ℝ → ℝ} {C : ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a)
    (ha3 : a ≤ diCutoffSupportHi) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc (diIbpLo a θ) (diIbpHi a θ),
      ‖diIbpSeq N ω B η p s‖ ≤ C * N * (N * |ω|)⁻¹ ^ p) :
    ‖∫ s in diIbpLo a θ..diIbpHi a θ,
        ((diIbpAmp N η s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
      4 * C * (2 * Real.pi)⁻¹ ^ p * N * (N * |ω|)⁻¹ ^ p := by
  have hab := diIbpLo_le_hi hθa ha3
  have hiter := diIbp_iterate hθ0 hθa ha3 hN hc hω hB hη hsupp p
  have h0 : diIbpSeq N ω B η 0 = diIbpAmp N η := rfl
  rw [h0] at hiter
  rw [hiter, norm_mul, norm_pow]
  have hn1 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ = (2 * Real.pi)⁻¹ := by
    have h : (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_div, norm_one, h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  rw [hn1]
  have hbound : ∀ s ∈ Set.uIcc (diIbpLo a θ) (diIbpHi a θ),
      ‖((diIbpSeq N ω B η p s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
        C * N * (N * |ω|)⁻¹ ^ p := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hexp : (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)) =
        ((2 * Real.pi * diIbpPhase N ω B s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hC s hs
  have hint := norm_integral_le_of_norm_le_const
    (a := diIbpLo a θ) (b := diIbpHi a θ)
    (C := C * N * (N * |ω|)⁻¹ ^ p)
    (f := fun s => ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)))
    (fun s hs => hbound s (Set.uIoc_subset_uIcc hs))
  have hnn : 0 ≤ C * N * (N * |ω|)⁻¹ ^ p :=
    mul_nonneg (mul_nonneg hC0 hN.le)
      (pow_nonneg (inv_nonneg.mpr (mul_nonneg hN.le (abs_nonneg ω))) p)
  have hlen : |diIbpHi a θ - diIbpLo a θ| ≤ 4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hnnθ : 0 ≤ θ * (Real.sqrt 2 - 1) := by
      have h1 : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
      positivity
    have hhi : Real.sqrt diCutoffSupportHi ≤ 2 := by
      rw [sqrt_supportHi]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hident : diIbpHi a θ - diIbpLo a θ =
        Real.sqrt diCutoffSupportHi - θ * (Real.sqrt 2 - 1) := by
      unfold diIbpHi diIbpLo diIbpEps
      ring
    linarith
  have hfinal : ‖∫ s in diIbpLo a θ..diIbpHi a θ,
      ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
      4 * C * N * (N * |ω|)⁻¹ ^ p :=
    le_of_le_of_eq (le_trans hint (mul_le_mul_of_nonneg_left hlen hnn)) (by ring)
  calc ((2 * Real.pi)⁻¹) ^ p * ‖∫ s in diIbpLo a θ..diIbpHi a θ,
          ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖
      ≤ ((2 * Real.pi)⁻¹) ^ p * (4 * C * N * (N * |ω|)⁻¹ ^ p) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 4 * C * ((2 * Real.pi)⁻¹) ^ p * N * (N * |ω|)⁻¹ ^ p := by ring

/-- **The interval estimate, uniform in `N`, `ω`, `B` and `c`.**  This is the shape the
obligations need: the constant is chosen before the parameters. -/
theorem diIbp_interval_bound_uniform {a θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a)
    (ha3 : a ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N ω B c : ℝ), 0 < N → 0 < c → 1 / c ≤ |ω| →
      |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
      ‖∫ s in diIbpLo a θ..diIbpHi a θ,
          ((diIbpAmp N η s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
        K * N * (N * |ω|)⁻¹ ^ p := by
  have hab := diIbpLo_le_hi hθa ha3
  obtain ⟨A, hA0, hA⟩ := exists_uniform_amp_bound hη p hab
  have hT0 : 0 ≤ diIbpTotalConst (diIbpEps a θ) p :=
    diIbpTotalConst_nonneg (diIbpEps_pos hθa) p
  refine ⟨4 * (2 * A * diIbpTotalConst (diIbpEps a θ) p ^ p) * (2 * Real.pi)⁻¹ ^ p,
    by positivity, ?_⟩
  intro N ω B c hN hc hω hB
  have hC : ∀ s ∈ Icc (diIbpLo a θ) (diIbpHi a θ),
      ‖diIbpSeq N ω B η p s‖ ≤
        (2 * A * diIbpTotalConst (diIbpEps a θ) p ^ p) * N * (N * |ω|)⁻¹ ^ p := by
    intro s hs
    have h := norm_iteratedDeriv_seq_le_explicit hθ0 hθa hN hc hω hB hη p hA0 hA p (le_refl p)
      0 (by omega) s hs
    rw [iteratedDeriv_zero] at h
    exact h
  exact diIbp_interval_bound_of hθ0 hθa ha3 hN hc hω hB hη hsupp p
    (mul_nonneg (mul_nonneg (by norm_num) hA0) (pow_nonneg hT0 p)) hC

/-! ### From the widened interval back to the whole line

The obligations integrate over all of `ℝ`.  The support of `t ↦ η(t/N)` sits in `[aN, 3N]`,
the substitution `t = N s²` turns that into `[√a, √3]`, and on the widened interval the
integrand vanishes outside `[√a, √3]`, so the integral may be moved to
`[diIbpLo a θ, diIbpHi a θ]`. -/

/-- Change of variables `t = N u²` on `[aN, 3N]`. -/
theorem diIbp_change_of_variables (N : ℝ) (hN : 0 < N) {a : ℝ} (ha0 : 0 < a)
    (ha3 : a ≤ diCutoffSupportHi) (F : ℝ → ℂ) :
    (∫ t in Icc (a * N) (3 * N), F t) =
      ∫ u in Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * u) • F (N * u ^ 2) := by
  set s0 : ℝ := Real.sqrt a
  set s1 : ℝ := Real.sqrt 3
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr ha0
  have hs01 : s0 ≤ s1 := Real.sqrt_le_sqrt ha3
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => N * u ^ 2) (N * (2 * u)) u := by
    intro u
    simpa using ((hasDerivAt_pow 2 u).const_mul N)
  have hcont : ContinuousOn (fun u : ℝ => N * u ^ 2) (Icc s0 s1) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have hmono : StrictMonoOn (fun u : ℝ => N * u ^ 2) (Icc s0 s1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s0 s1) hcont ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := lt_trans hs0 hu.1
    rw [(hderiv u).deriv]
    positivity
  have hinj : InjOn (fun u : ℝ => N * u ^ 2) (Icc s0 s1) := hmono.injOn
  have hwithin : ∀ u ∈ Icc s0 s1, HasDerivWithinAt (fun u : ℝ => N * u ^ 2) (N * (2 * u))
      (Icc s0 s1) u := fun u _ => (hderiv u).hasDerivWithinAt
  have himg : (fun u : ℝ => N * u ^ 2) '' Icc s0 s1 = Icc (a * N) (3 * N) := by
    rw [hcont.image_Icc_of_monotoneOn hs01 hmono.monotoneOn]
    congr 1
    · dsimp [s0]
      have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0.le
      rw [hsq]
      ring
    · dsimp [s1]
      have hsq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [hsq]
      ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hwithin hinj]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro u hu
  have hu0 : 0 ≤ u := le_trans hs0.le hu.1
  have habs : |N * (2 * u)| = 2 * N * u := by
    rw [abs_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [habs]

/-- **The whole-line estimate, uniform in `N`, `ω`, `B` and `c`.**  This is the
parameterised theorem from which both obligations are read off. -/
theorem diIbp_whole_line_bound {a θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθa : θ * (Real.sqrt 2 - 1) < Real.sqrt a)
    (ha3 : a ≤ diCutoffSupportHi)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → a ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N ω B c : ℝ), 0 < N → 0 < c → 1 / c ≤ |ω| →
      |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
      ‖∫ t : ℝ, (η (t / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B * Real.sqrt t : ℝ) : ℂ))‖ ≤
        K * N * (|ω| * N) ^ (-(p : ℝ)) := by
  have ha0 : 0 < a := diIbp_support_pos hθ0 hθa
  obtain ⟨K, hK0, hK⟩ := diIbp_interval_bound_uniform hθ0 hθa ha3 hη hsupp p
  refine ⟨K, hK0, fun N ω B c hN hc hω hB => ?_⟩
  have hab := diIbpLo_le_hi hθa ha3
  set F : ℝ → ℂ := fun t => (η (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B * Real.sqrt t : ℝ) : ℂ))
  set G : ℝ → ℂ := fun s => ((diIbpAmp N η s : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))
  have hsuppF : Function.support F ⊆ Icc (a * N) (3 * N) := by
    intro t ht
    simp only [Function.mem_support] at ht
    have hηne : η (t / N) ≠ 0 := by
      intro h0
      apply ht
      simp only [F, h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨h1, h2⟩ := hsupp (t / N) hηne
    have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
    rw [hhi] at h2
    have h1' : a * N ≤ t := by
      have := (le_div_iff₀ hN).mp h1
      linarith
    have h2' : t ≤ 3 * N := by
      have := (div_le_iff₀ hN).mp h2
      linarith
    exact ⟨h1', h2'⟩
  have hwhole : (∫ t : ℝ, F t) = ∫ t in Icc (a * N) (3 * N), F t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ t, H t) ?_
    funext t
    by_cases ht : t ∈ Icc (a * N) (3 * N)
    · exact (Set.indicator_of_mem ht F).symm
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsuppF (Function.mem_support.mpr hne))
  have hchg : (∫ t in Icc (a * N) (3 * N), F t) =
      ∫ s in Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2) :=
    diIbp_change_of_variables N hN ha0 ha3 F
  have hfun : ∀ s ∈ Icc (Real.sqrt a) (Real.sqrt 3),
      (2 * N * s) • F (N * s ^ 2) = G s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (Real.sqrt_nonneg a) hs.1
    have hsq : Real.sqrt (N * s ^ 2) = Real.sqrt N * s := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_sq hs0]
    have hdiv : (N * s ^ 2) / N = s ^ 2 := by field_simp [hN.ne']
    have hexp : (ω * (N * s ^ 2) + B * (Real.sqrt N * s) : ℝ) =
        ω * N * s ^ 2 + B * Real.sqrt N * s := by ring
    simp only [F, G, diIbpAmp, diIbpPhase, hdiv, hsq, Complex.real_smul, hexp]
    push_cast
    ring
  have hsub : Icc (Real.sqrt a) (Real.sqrt 3) ⊆
      Icc (diIbpLo a θ) (diIbpHi a θ) := by
    intro s hs
    have h1 : diIbpLo a θ ≤ Real.sqrt a := (diIbpLo_lt hθa).le
    have h2 : Real.sqrt 3 ≤ diIbpHi a θ := by
      have h := diIbpHi_gt hθa
      rw [sqrt_supportHi] at h
      exact h.le
    exact ⟨le_trans h1 hs.1, le_trans hs.2 h2⟩
  have hGzero : ∀ s ∈ Icc (diIbpLo a θ) (diIbpHi a θ),
      s ∉ Icc (Real.sqrt a) (Real.sqrt 3) → G s = 0 := by
    intro s hs hnot
    have hs0 : 0 < s := lt_of_lt_of_le (diIbpLo_pos hθ0 hθa) hs.1
    have hη0 : η (s ^ 2) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp (s ^ 2) hne
      have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
      rw [hhi] at h2
      have hA : Real.sqrt a ≤ s := by
        have h4 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0.le
        have h3 : (Real.sqrt a) ^ 2 ≤ s ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_nonneg (Real.sqrt_nonneg a), abs_of_pos hs0] at h5
        exact h5
      have hB : s ≤ Real.sqrt 3 := by
        have h4 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        have h3 : s ^ 2 ≤ Real.sqrt 3 ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_pos hs0, abs_of_nonneg (Real.sqrt_nonneg 3)] at h5
        exact h5
      exact hnot ⟨hA, hB⟩
    simp only [G, diIbpAmp, hη0, mul_zero, Complex.ofReal_zero, zero_mul]
  have hwiden : (∫ s in Icc (Real.sqrt a) (Real.sqrt 3), G s) =
      ∫ s in Icc (diIbpLo a θ) (diIbpHi a θ), G s := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ s, H s) ?_
    funext s
    by_cases hs : s ∈ Icc (diIbpLo a θ) (diIbpHi a θ)
    · by_cases hs' : s ∈ Icc (Real.sqrt a) (Real.sqrt 3)
      · rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs', Set.indicator_of_mem hs]
        exact (hGzero s hs hs').symm
    · have hs' : s ∉ Icc (Real.sqrt a) (Real.sqrt 3) := fun h => hs (hsub h)
      rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs]
  have hIcc : (∫ s in Icc (diIbpLo a θ) (diIbpHi a θ), G s) =
      ∫ s in diIbpLo a θ..diIbpHi a θ, G s := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hbound := hK N ω B c hN hc hω hB
  have hpow : (N * |ω|)⁻¹ ^ p = (|ω| * N) ^ (-(p : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg (mul_nonneg hN.le (abs_nonneg ω)), mul_comm]
  calc ‖∫ t : ℝ, F t‖
      = ‖∫ t in Icc (a * N) (3 * N), F t‖ := by rw [hwhole]
    _ = ‖∫ s in Icc (Real.sqrt a) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2)‖ := by
        rw [hchg]
    _ = ‖∫ s in Icc (Real.sqrt a) (Real.sqrt 3), G s‖ := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hfun]
    _ = ‖∫ s in Icc (diIbpLo a θ) (diIbpHi a θ), G s‖ := by rw [hwiden]
    _ = ‖∫ s in diIbpLo a θ..diIbpHi a θ, G s‖ := by rw [hIcc]
    _ ≤ K * N * (N * |ω|)⁻¹ ^ p := hbound
    _ = K * N * (|ω| * N) ^ (-(p : ℝ)) := by rw [hpow]

/-! ### The two obligations -/

/-- **The obligation.**  Repeated integration by parts discharges
`diIntegrationByPartsObligation`: the constant `K` depends only on `p`, `θ` and `η`. -/
theorem diIntegrationByPartsObligation_holds : diIntegrationByPartsObligation := by
  unfold diIntegrationByPartsObligation
  intro p θ η _hp hθ0 hθ _hη1 hsupp hη
  exact diIbp_whole_line_bound hθ0 (diIbp_shift_of_threshold hθ)
    (by unfold diCutoffSupportLo diCutoffSupportHi; norm_num) hη hsupp p

/-- **The printed range.**  Printed p. 229 states (1.27) for `0 < θ < 2`.  Printed p. 256
leaves `η` free on `[1/2, 1)`, so the estimate holds in that range for every smooth cutoff
supported in `[diPaperSupportLo, diCutoffSupportHi] = [9/10, 3]`, and such a cutoff exists
(`exists_paperAdmissibleEta`).  This is **not** the same statement as
`diIntegrationByPartsObligation`, whose support is the whole `[1/2, 3]`. -/
def diIntegrationByPartsPaperObligation : Prop :=
  ∀ (p : ℕ) (θ : ℝ) (η : ℝ → ℝ),
    2 ≤ p → 0 < θ → θ < 2 →
    (∀ t, |η t| ≤ 1) →
    (∀ t, η t ≠ 0 → diPaperSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η →
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N ω B c : ℝ),
        0 < N → 0 < c →
        1 / c ≤ |ω| →
        |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
        ‖∫ t : ℝ, (η (t / N) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((ω * t + B * Real.sqrt t : ℝ) : ℂ))‖ ≤
          K * N * (|ω| * N) ^ (-(p : ℝ))

theorem diIntegrationByPartsPaperObligation_holds :
    diIntegrationByPartsPaperObligation := by
  unfold diIntegrationByPartsPaperObligation
  intro p θ η _hp hθ0 hθ _hη1 hsupp hη
  exact diIbp_whole_line_bound hθ0 (diIbp_shift_of_paper hθ)
    (by unfold diPaperSupportLo diCutoffSupportHi; norm_num) hη hsupp p

/-! ### The refined support is not vacuous -/

/-- The printed constraints of p. 256 are compatible with a smooth cutoff that vanishes
on `[1/2, 9/10]`, equals `1` on `[1, 2]` and vanishes on `[3, ∞)`. -/
theorem exists_paperAdmissibleEta :
    ∃ η : ℝ → ℝ,
      (∀ t, |η t| ≤ 1) ∧
      (∀ t, η t ≠ 0 → diPaperSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      (∀ t, t ∈ Icc 1 2 → η t = 1) ∧
      (∀ t, t ∉ Ioo (1 / 2) 3 → η t = 0) := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 5, by norm_num, by norm_num⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · intro t ht
    have hs : Function.support f = Metric.ball (3 / 2 : ℝ) (3 / 5) := f.support_eq
    have hmem : t ∈ Metric.ball (3 / 2 : ℝ) (3 / 5) := by
      rw [← hs]
      exact ht
    rw [Metric.mem_ball, Real.dist_eq] at hmem
    have hlt := abs_lt.mp hmem
    have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
    have hlo : diPaperSupportLo = (9 / 10 : ℝ) := rfl
    rw [hhi, hlo]
    constructor <;> linarith
  · exact f.contDiff (n := (⊤ : ℕ∞))
  · intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hx : t ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    exact f.one_of_mem_closedBall hx
  · intro t ht
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    have hor : t ≤ 1 / 2 ∨ 3 ≤ t := by
      by_contra h
      exact ht ⟨lt_of_not_ge (fun h1 => h (Or.inl h1)),
        lt_of_not_ge (fun h2 => h (Or.inr h2))⟩
    rcases hor with h | h
    · rw [abs_of_nonpos (by linarith : t - 3 / 2 ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - 3 / 2)]
      linarith

/-- The printed range is therefore not vacuous: there is a cutoff satisfying the printed
constraints of p. 256 for which the repeated integration-by-parts estimate holds for every
`0 < θ < 2`. -/
theorem exists_paperEta_integrationByParts :
    ∃ η : ℝ → ℝ,
      (∀ t, |η t| ≤ 1) ∧
      (∀ t, t ∈ Icc 1 2 → η t = 1) ∧
      (∀ t, t ∉ Ioo (1 / 2) 3 → η t = 0) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      ∀ (p : ℕ) (θ : ℝ), 2 ≤ p → 0 < θ → θ < 2 →
        ∃ K : ℝ, 0 ≤ K ∧
          ∀ (N ω B c : ℝ),
            0 < N → 0 < c →
            1 / c ≤ |ω| →
            |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
            ‖∫ t : ℝ, (η (t / N) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((ω * t + B * Real.sqrt t : ℝ) : ℂ))‖ ≤
              K * N * (|ω| * N) ^ (-(p : ℝ)) := by
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := exists_paperAdmissibleEta
  refine ⟨η, h1, h4, h5, h3, fun p θ hp hθ0 hθ =>
    diIntegrationByPartsPaperObligation_holds p θ η hp hθ0 hθ h1 h2 h3⟩

end GoldbachCircleToolkit
