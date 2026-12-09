import GoldbachCircleToolkit.DIProposition3OscillatoryKit
import Mathlib

/-!
# Discharging the DI repeated integration-by-parts obligation

`DIProposition3OscillatoryKit` states the repeated integration-by-parts step of
printed pages 256--257 as the unproved `Prop` `diIntegrationByPartsObligation`:

  `‖∫ η(t/N) e(ω t + B √t) dt‖ ≤ K · N · (|ω| · N)^{-p}`,

uniformly in `N`, `ω`, `B` and `c`, with `K` depending only on `p`, `θ` and `η`.

This module discharges it.  The proof is the classical one, arranged so that no
flatness of `η` at the endpoints of its support has to be *established*:
flatness does hold here -- the support hypothesis makes `η` vanish outside
`[1/2, 3]`, and `C^∞` then forces every derivative of `η` to vanish at both
endpoints -- but the proof below never has to build that fact.

* **Substitution.**  The change of variables `t = N s²` turns the phase into
  `Ψ(s) = ω N s² + B √N s`, whose derivative `Ψ'(s) = 2 ω N (s + μ)` with
  `μ = B / (2 ω √N)` is **affine** in `s`.  Hence `ρ = 1 / Ψ'` has closed-form
  iterated derivatives, and the amplitude becomes `2 N s η(s²)`, which is
  smooth.
* **Widening.**  The image interval `[√(1/2), √3]` is widened to
  `[√(1/2) − ε, √3 + ε]` with `ε = δ / (2 √2)` and `δ = 1 − (2 − √2) θ > 0`.
  On the widened interval the amplitude vanishes on a whole neighbourhood of
  both endpoints, so every integration-by-parts boundary term is zero
  **without** invoking flatness.
* **Recursion.**  `g_{k+1} = −(g_k ρ)'` stays real-valued; `ℂ` only enters at
  the end.  Because `ρ` has a pole at `s = −μ`, the integration-by-parts step
  is stated in `ContDiffAt` form on the interval, never as global smoothness
  of `ρ`.
* **Uniform constant.**  The recursion constant `2 A · T^p` is spelled out,
  with `A` depending only on `p`, `θ` and `η` and
  `T = diIbpTotalConst (diIbpEps θ) p` depending only on `p` and `θ`.  This is
  what lets `K` be chosen **before** `N`, `ω`, `B` and `c`.

The threshold `θ < (2 + √2) / 2` is the one already present in
`diIntegrationByPartsObligation`; it comes from the worst case of the pole
separation on the whole support `t ≥ N/2`.  It is **not** the printed `θ < 2`
of page 229, and this module does not claim to recover it.

A note on the smoothness order.  The obligation supplies
`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`, that is, `η` is `C^∞`.  The order must
not be a bare `⊤`: in `ContDiff`, `⊤ : WithTop ℕ∞` is `ω`, i.e. analytic, and an
analytic `η` vanishing outside `[1/2, 3]` is identically zero, which would make
the obligation vacuous.

A note on the unused hypotheses: neither `2 ≤ p` nor the bound `|η t| ≤ 1` of
the obligation is used.  Only `0 < N`, `0 < c`, the lower bound on `|ω|`, the
bound on `|B|`, the support hypothesis and `C^∞` smoothness of `η` enter.
-/

public section

namespace GoldbachCircleToolkit

open DIProposition3Oscillatory
open MeasureTheory intervalIntegral Set Filter Topology

/-- The smooth order used throughout: `C^∞`, i.e. the finite top of `ℕ∞`, **not** the
analytic `⊤ : WithTop ℕ∞` (see `diIntegrationByPartsObligation`). -/
abbrev diIbpSmoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Constants -/

/-- The phase-derivative margin `δ = 1 − (2 − √2)θ` on the whole support `t ≥ N/2`.
Positive exactly for `θ < (2 + √2)/2`. -/
noncomputable def diIbpMargin (θ : ℝ) : ℝ := 1 - (2 - Real.sqrt 2) * θ

/-- The widening `ε = δ / (2√2)`, which is also the distance kept from the pole `−μ`. -/
noncomputable def diIbpEps (θ : ℝ) : ℝ := diIbpMargin θ / (2 * Real.sqrt 2)

/-- Lower end of the widened `s`-interval. -/
noncomputable def diIbpLo (θ : ℝ) : ℝ := Real.sqrt diCutoffSupportLo - diIbpEps θ

/-- Upper end of the widened `s`-interval. -/
noncomputable def diIbpHi (θ : ℝ) : ℝ := Real.sqrt diCutoffSupportHi + diIbpEps θ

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

/-! ### Positivity of the constants -/

private lemma diIbpMargin_pos {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) : 0 < diIbpMargin θ :=
  diFullSupportMargin_pos hθ

private lemma diIbpMargin_lt_one {θ : ℝ} (hθ : 0 < θ) : diIbpMargin θ < 1 := by
  unfold diIbpMargin
  have h : 0 < (2 - Real.sqrt 2) * θ := by
    have h2 : 0 < 2 - Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact mul_pos h2 hθ
  linarith

private lemma diIbpEps_pos {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) : 0 < diIbpEps θ := by
  unfold diIbpEps
  exact div_pos (diIbpMargin_pos hθ) (by positivity)

private lemma diIbpEps_lt {θ : ℝ} (hθ0 : 0 < θ) (_hθ : θ < (2 + Real.sqrt 2) / 2) :
    diIbpEps θ < Real.sqrt diCutoffSupportLo := by
  rw [sqrt_supportLo]
  unfold diIbpEps
  have hδ1 := diIbpMargin_lt_one hθ0
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hmul : 1 / Real.sqrt 2 * (2 * Real.sqrt 2) = 2 := by
    field_simp [h2.ne']
  rw [div_lt_iff₀ (by positivity), hmul]
  linarith

private lemma diIbpLo_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) :
    0 < diIbpLo θ := by
  unfold diIbpLo
  have := diIbpEps_lt hθ0 hθ
  linarith

private lemma diIbpLo_lt {θ : ℝ} (_hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) :
    diIbpLo θ < Real.sqrt diCutoffSupportLo := by
  unfold diIbpLo
  have := diIbpEps_pos hθ
  linarith

private lemma diIbpLo_le_hi {θ : ℝ} (_hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) :
    diIbpLo θ ≤ diIbpHi θ := by
  unfold diIbpLo diIbpHi
  have hε := diIbpEps_pos hθ
  have h1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have h2 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  rw [sqrt_supportLo, sqrt_supportHi]
  linarith

/-! ### The pole stays away from the widened interval -/

private lemma diIbpMu_abs_le {N ω B c θ : ℝ} (hθ0 : 0 < θ) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) :
    |diIbpMu N ω B| ≤ θ * (Real.sqrt 2 - 1) := by
  unfold diIbpMu
  have hω0 : 0 < |ω| := lt_of_lt_of_le (by positivity) hω
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hnn : 0 ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N := by
    have : 0 ≤ Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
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
private lemma diIbpLo_sub_mu_eq_eps (θ : ℝ) :
    diIbpLo θ - θ * (Real.sqrt 2 - 1) = diIbpEps θ := by
  unfold diIbpLo diIbpEps diIbpMargin
  rw [sqrt_supportLo]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [h2]
  linear_combination -2 * θ * hsq

private lemma diIbpShift_ge_eps {N ω B c θ s : ℝ} (hθ0 : 0 < θ)
    (_hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    diIbpEps θ ≤ s + diIbpMu N ω B := by
  have hμ := diIbpMu_abs_le hθ0 hN hc hω hB
  have hkey := diIbpLo_sub_mu_eq_eps θ
  have h1 : diIbpLo θ ≤ s := hs.1
  have h2 : -(θ * (Real.sqrt 2 - 1)) ≤ diIbpMu N ω B := by
    have := neg_abs_le (diIbpMu N ω B)
    linarith
  linarith

private lemma diIbpShift_pos {N ω B c θ s : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    0 < s + diIbpMu N ω B :=
  lt_of_lt_of_le (diIbpEps_pos hθ) (diIbpShift_ge_eps hθ0 hθ hN hc hω hB hs)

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

private lemma diIbpRho_mul_deriv_phase {N ω B c θ s : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    diIbpRho N ω B s * deriv (diIbpPhase N ω B) s = 1 := by
  have hshift := diIbpShift_pos hθ0 hθ hN hc hω hB hs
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

private lemma contDiffAt_diIbpRho {N ω B c θ s : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    ContDiffAt ℝ diIbpSmoothOrder (diIbpRho N ω B) s := by
  have hshift := diIbpShift_pos hθ0 hθ hN hc hω hB hs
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

private lemma contDiffAt_diIbpSeq {N ω B c θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    ContDiffAt ℝ diIbpSmoothOrder (diIbpSeq N ω B η k) s := by
  induction k generalizing s with
  | zero =>
    exact (contDiff_diIbpAmp hη).contDiffAt
  | succ k ih =>
    have hρ := contDiffAt_diIbpRho hθ0 hθ hN hc hω hB hs
    have hk := ih hs
    have hmul : ContDiffAt ℝ diIbpSmoothOrder
        (fun s => diIbpSeq N ω B η k s * diIbpRho N ω B s) s := hk.mul hρ
    have hd : ContDiffAt ℝ diIbpSmoothOrder
        (fun s => deriv (fun s => diIbpSeq N ω B η k s * diIbpRho N ω B s) s) s :=
      hmul.derivWithin (m := diIbpSmoothOrder) (by simp)
    exact hd.neg

private lemma diIbpSeq_eq_zero_of_outside {N ω B : ℝ} {η : ℝ → ℝ}
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.sqrt diCutoffSupportLo) ∪ Ioi (Real.sqrt diCutoffSupportHi)) :
    diIbpSeq N ω B η k s = 0 := by
  have hopen : IsOpen (Ioo (0 : ℝ) (Real.sqrt diCutoffSupportLo) ∪
      Ioi (Real.sqrt diCutoffSupportHi)) := isOpen_Ioo.union isOpen_Ioi
  induction k generalizing s with
  | zero =>
    unfold diIbpSeq diIbpAmp
    have hη0 : η (s ^ 2) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp (s ^ 2) hne
      rcases hs with ⟨hs0, hs1⟩ | hs1
      · have hsq : s ^ 2 < diCutoffSupportLo := by
          have h5 : s ^ 2 < (Real.sqrt diCutoffSupportLo) ^ 2 := by
            rw [sq_lt_sq, abs_of_nonneg hs0.le, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact hs1
          have h6 : (Real.sqrt diCutoffSupportLo) ^ 2 = diCutoffSupportLo :=
            Real.sq_sqrt (by unfold diCutoffSupportLo; norm_num)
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
private lemma norm_iteratedDeriv_rho_le {N ω B c θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c) (hω : 1 / c ≤ |ω|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) (m : ℕ) {s : ℝ}
    (hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)) :
    ‖iteratedDeriv m (diIbpRho N ω B) s‖ ≤
      diIbpRhoBound (diIbpEps θ) m / (N * |ω|) := by
  have hshift := diIbpShift_pos hθ0 hθ hN hc hω hB hs
  have hge := diIbpShift_ge_eps hθ0 hθ hN hc hω hB hs
  have hε := diIbpEps_pos hθ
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
  have hinv : (s + diIbpMu N ω B)⁻¹ ≤ (diIbpEps θ)⁻¹ :=
    inv_anti₀ hε hge
  have hpow : ((s + diIbpMu N ω B)⁻¹) ^ (m + 1) ≤ ((diIbpEps θ)⁻¹) ^ (m + 1) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hshift.le) hinv _
  have h5 : (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((diIbpEps θ)⁻¹) ^ (m + 1) =
      diIbpRhoBound (diIbpEps θ) m / (N * |ω|) := by
    unfold diIbpRhoBound
    rw [inv_pow]
    have hN0 : N ≠ 0 := hN.ne'
    have hω0' : |ω| ≠ 0 := hω0.ne'
    field_simp [hN0, hω0', (pow_pos hε _).ne']
  calc (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((s + diIbpMu N ω B)⁻¹) ^ (m + 1)
      ≤ (2 * |ω| * N)⁻¹ * (m.factorial : ℝ) * ((diIbpEps θ)⁻¹) ^ (m + 1) := by gcongr
    _ = diIbpRhoBound (diIbpEps θ) m / (N * |ω|) := h5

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

private lemma diIbpHi_gt {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) :
    Real.sqrt diCutoffSupportHi < diIbpHi θ := by
  unfold diIbpHi
  have := diIbpEps_pos hθ
  linarith

private lemma diIbpLo_mem_outside {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) :
    diIbpLo θ ∈ Ioo 0 (Real.sqrt diCutoffSupportLo) ∪ Ioi (Real.sqrt diCutoffSupportHi) :=
  Or.inl ⟨diIbpLo_pos hθ0 hθ, diIbpLo_lt hθ0 hθ⟩

private lemma diIbpHi_mem_outside {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) :
    diIbpHi θ ∈ Ioo 0 (Real.sqrt diCutoffSupportLo) ∪ Ioi (Real.sqrt diCutoffSupportHi) :=
  Or.inr (diIbpHi_gt hθ)

/-- **The `p`-fold integration by parts.**  Iterating `diIbp_step` on the widened interval,
where every boundary term vanishes because the amplitude is zero on a neighbourhood of both
endpoints. -/
theorem diIbp_iterate {N ω B c θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (k : ℕ) :
    (∫ s in diIbpLo θ..diIbpHi θ,
        ((diIbpSeq N ω B η 0 s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))) =
      (1 / (2 * Real.pi * Complex.I)) ^ k *
        ∫ s in diIbpLo θ..diIbpHi θ,
          ((diIbpSeq N ω B η k s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)) := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have hab := diIbpLo_le_hi hθ0 hθ
    have hmem : ∀ s ∈ Set.uIcc (diIbpLo θ) (diIbpHi θ),
        s ∈ Icc (diIbpLo θ) (diIbpHi θ) := by
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      exact hs
    have hstep : (∫ s in diIbpLo θ..diIbpHi θ,
        ((diIbpSeq N ω B η k s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))) =
        (1 / (2 * Real.pi * Complex.I)) *
          ∫ s in diIbpLo θ..diIbpHi θ,
            ((diIbpSeq N ω B η (k + 1) s : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)) :=
      diIbp_step (a := diIbpLo θ) (b := diIbpHi θ)
        (g := diIbpSeq N ω B η k) (ρ := diIbpRho N ω B) (Ψ := diIbpPhase N ω B)
        (fun s hs => contDiffAt_diIbpSeq hθ0 hθ hN hc hω hB hη k (hmem s hs))
        (fun s hs => contDiffAt_diIbpRho hθ0 hθ hN hc hω hB (hmem s hs))
        (fun s _ => (contDiff_diIbpPhase N ω B).contDiffAt)
        (fun s hs => diIbpRho_mul_deriv_phase hθ0 hθ hN hc hω hB (hmem s hs))
        (diIbpSeq_eq_zero_of_outside hsupp k (diIbpLo_mem_outside hθ0 hθ))
        (diIbpSeq_eq_zero_of_outside hsupp k (diIbpHi_mem_outside hθ))
    rw [ih, hstep, pow_succ]
    ring

/-! ### The constant must be chosen **before** `N`, `ω`, `B` and `c`

An existentially quantified recursion constant can only be produced after `N`, `ω`, `B` and `c`
are fixed, whereas `diIntegrationByPartsObligation` quantifies `∃ K` first.  The two lemmas
below make the constant explicit: `A` depends only on `p` and `η`, and
`T = diIbpTotalConst (diIbpEps θ) p` depends only on `p` and `θ`. -/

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
lemma norm_iteratedDeriv_seq_le_explicit {N ω B c θ : ℝ} {η : ℝ → ℝ} {A : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η) (p : ℕ) (hA0 : 0 ≤ A)
    (hA : ∀ j ≤ p, ∀ s ∈ Icc (diIbpLo θ) (diIbpHi θ),
      ‖iteratedDeriv j (fun s : ℝ => s * η (s ^ 2)) s‖ ≤ A)
    (k : ℕ) (hk : k ≤ p) :
    ∀ j ≤ p - k, ∀ s ∈ Icc (diIbpLo θ) (diIbpHi θ),
      ‖iteratedDeriv j (diIbpSeq N ω B η k) s‖ ≤
        2 * A * diIbpTotalConst (diIbpEps θ) p ^ k * N * (N * |ω|)⁻¹ ^ k := by
  have hε := diIbpEps_pos hθ
  have hT0 : 0 ≤ diIbpTotalConst (diIbpEps θ) p := diIbpTotalConst_nonneg hε p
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
    set T := diIbpTotalConst (diIbpEps θ) p
    set D := 2 * A * T ^ k
    have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) hA0) (pow_nonneg hT0 k)
    have hstep : iteratedDeriv j (diIbpSeq N ω B η (k + 1)) s =
        - iteratedDeriv (j + 1) (diIbpSeq N ω B η k * diIbpRho N ω B) s := by
      have h1 : diIbpSeq N ω B η (k + 1) =
          fun s => -deriv (diIbpSeq N ω B η k * diIbpRho N ω B) s := rfl
      rw [h1, iteratedDeriv_fun_neg, ← iteratedDeriv_succ']
    rw [hstep, norm_neg]
    have hgk : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (diIbpSeq N ω B η k) s :=
      (contDiffAt_diIbpSeq hθ0 hθ hN hc hω hB hη k hs).of_le (by simp)
    have hρk : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (diIbpRho N ω B) s :=
      (contDiffAt_diIbpRho hθ0 hθ hN hc hω hB hs).of_le (by simp)
    rw [iteratedDeriv_mul hgk hρk]
    have hsum : ‖∑ i ∈ Finset.range (j + 2),
        ((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
          iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ ≤
        D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps θ) j := by
      calc ‖∑ i ∈ Finset.range (j + 2),
              ((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
                iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖
          ≤ ∑ i ∈ Finset.range (j + 2),
              ‖((j + 1).choose i : ℝ) * iteratedDeriv i (diIbpSeq N ω B η k) s *
                iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (j + 2),
              ((j + 1).choose i : ℝ) * (D * N * (N * |ω|)⁻¹ ^ k) *
                (diIbpRhoBound (diIbpEps θ) (j + 1 - i) / (N * |ω|)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ j + 1 := by
              rw [Finset.mem_range] at hi; omega
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 : ‖iteratedDeriv i (diIbpSeq N ω B η k) s‖ ≤
                D * N * (N * |ω|)⁻¹ ^ k := hC i (by omega) s hs
            have h2 : ‖iteratedDeriv (j + 1 - i) (diIbpRho N ω B) s‖ ≤
                diIbpRhoBound (diIbpEps θ) (j + 1 - i) / (N * |ω|) :=
              norm_iteratedDeriv_rho_le hθ0 hθ hN hc hω hB (j + 1 - i) hs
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
                    (diIbpRhoBound (diIbpEps θ) (j + 1 - i) / (N * |ω|)) :=
                  mul_le_mul_of_nonneg_left h2 (mul_nonneg hnn hNN)
        _ = D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps θ) j := by
            unfold diIbpStepConst
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ]
            ring
    have hT' : diIbpStepConst (diIbpEps θ) j ≤ T := diIbpStepConst_le_total hε (by omega)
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
        ≤ D * N * (N * |ω|)⁻¹ ^ (k + 1) * diIbpStepConst (diIbpEps θ) j := hsum
      _ ≤ D * N * (N * |ω|)⁻¹ ^ (k + 1) * T :=
          mul_le_mul_of_nonneg_left hT' hNN'
      _ = (D * T) * N * (N * |ω|)⁻¹ ^ (k + 1) := by ring
      _ = 2 * A * T ^ (k + 1) * N * (N * |ω|)⁻¹ ^ (k + 1) := by rw [hDT]

/-- **The interval estimate, with the recursion constant as an explicit parameter.** -/
theorem diIbp_interval_bound_of {N ω B c θ : ℝ} {η : ℝ → ℝ} {C : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2) (hN : 0 < N) (hc : 0 < c)
    (hω : 1 / c ≤ |ω|) (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc (diIbpLo θ) (diIbpHi θ),
      ‖diIbpSeq N ω B η p s‖ ≤ C * N * (N * |ω|)⁻¹ ^ p) :
    ‖∫ s in diIbpLo θ..diIbpHi θ,
        ((diIbpAmp N η s : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
      4 * C * (2 * Real.pi)⁻¹ ^ p * N * (N * |ω|)⁻¹ ^ p := by
  have hab := diIbpLo_le_hi hθ0 hθ
  have hiter := diIbp_iterate hθ0 hθ hN hc hω hB hη hsupp p
  have h0 : diIbpSeq N ω B η 0 = diIbpAmp N η := rfl
  rw [h0] at hiter
  rw [hiter, norm_mul, norm_pow]
  have hn1 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ = (2 * Real.pi)⁻¹ := by
    have h : (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_div, norm_one, h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  rw [hn1]
  have hbound : ∀ s ∈ Set.uIcc (diIbpLo θ) (diIbpHi θ),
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
    (a := diIbpLo θ) (b := diIbpHi θ)
    (C := C * N * (N * |ω|)⁻¹ ^ p)
    (f := fun s => ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ)))
    (fun s hs => hbound s (Set.uIoc_subset_uIcc hs))
  have hnn : 0 ≤ C * N * (N * |ω|)⁻¹ ^ p :=
    mul_nonneg (mul_nonneg hC0 hN.le)
      (pow_nonneg (inv_nonneg.mpr (mul_nonneg hN.le (abs_nonneg ω))) p)
  have hlen : |diIbpHi θ - diIbpLo θ| ≤ 4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    unfold diIbpHi diIbpLo
    have hε : diIbpEps θ ≤ 1 := by
      unfold diIbpEps
      rw [div_le_one (by positivity)]
      have hm := diIbpMargin_lt_one hθ0
      have h1 : 1 ≤ 2 * Real.sqrt 2 := by
        have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        linarith
      linarith
    have hhi : Real.sqrt diCutoffSupportHi ≤ 2 := by
      rw [sqrt_supportHi]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hlo : 0 ≤ Real.sqrt diCutoffSupportLo := Real.sqrt_nonneg _
    linarith
  have hfinal : ‖∫ s in diIbpLo θ..diIbpHi θ,
      ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
      4 * C * N * (N * |ω|)⁻¹ ^ p :=
    le_of_le_of_eq (le_trans hint (mul_le_mul_of_nonneg_left hlen hnn)) (by ring)
  calc ((2 * Real.pi)⁻¹) ^ p * ‖∫ s in diIbpLo θ..diIbpHi θ,
          ((diIbpSeq N ω B η p s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖
      ≤ ((2 * Real.pi)⁻¹) ^ p * (4 * C * N * (N * |ω|)⁻¹ ^ p) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 4 * C * ((2 * Real.pi)⁻¹) ^ p * N * (N * |ω|)⁻¹ ^ p := by ring

/-- **The interval estimate, uniform in `N`, `ω`, `B` and `c`.**  This is the shape the
obligation needs: the constant is chosen before the parameters. -/
theorem diIbp_interval_bound_uniform {θ : ℝ} {η : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (2 + Real.sqrt 2) / 2)
    (hη : ContDiff ℝ diIbpSmoothOrder η)
    (hsupp : ∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi)
    (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N ω B c : ℝ), 0 < N → 0 < c → 1 / c ≤ |ω| →
      |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c →
      ‖∫ s in diIbpLo θ..diIbpHi θ,
          ((diIbpAmp N η s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))‖ ≤
        K * N * (N * |ω|)⁻¹ ^ p := by
  have hab := diIbpLo_le_hi hθ0 hθ
  obtain ⟨A, hA0, hA⟩ := exists_uniform_amp_bound hη p hab
  have hT0 : 0 ≤ diIbpTotalConst (diIbpEps θ) p :=
    diIbpTotalConst_nonneg (diIbpEps_pos hθ) p
  refine ⟨4 * (2 * A * diIbpTotalConst (diIbpEps θ) p ^ p) * (2 * Real.pi)⁻¹ ^ p,
    by positivity, ?_⟩
  intro N ω B c hN hc hω hB
  have hC : ∀ s ∈ Icc (diIbpLo θ) (diIbpHi θ),
      ‖diIbpSeq N ω B η p s‖ ≤
        (2 * A * diIbpTotalConst (diIbpEps θ) p ^ p) * N * (N * |ω|)⁻¹ ^ p := by
    intro s hs
    have h := norm_iteratedDeriv_seq_le_explicit hθ0 hθ hN hc hω hB hη p hA0 hA p (le_refl p)
      0 (by omega) s hs
    rw [iteratedDeriv_zero] at h
    exact h
  exact diIbp_interval_bound_of hθ0 hθ hN hc hω hB hη hsupp p
    (mul_nonneg (mul_nonneg (by norm_num) hA0) (pow_nonneg hT0 p)) hC

/-! ### From the widened interval back to the whole line

The obligation integrates over all of `ℝ`.  The support of `t ↦ η(t/N)` sits in `[N/2, 3N]`, the
substitution `t = N s²` turns that into `[1/√2, √3]`, and on the widened interval the integrand
vanishes outside `[1/√2, √3]`, so the integral may be moved to `[diIbpLo θ, diIbpHi θ]`. -/

/-- Change of variables `t = N u²` on `[N/2, 3N]`. -/
theorem diIbp_change_of_variables (N : ℝ) (hN : 0 < N) (F : ℝ → ℂ) :
    (∫ t in Icc (N / 2) (3 * N), F t) =
      ∫ u in Icc (1 / Real.sqrt 2) (Real.sqrt 3), (2 * N * u) • F (N * u ^ 2) := by
  set a : ℝ := 1 / Real.sqrt 2
  set b : ℝ := Real.sqrt 3
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hab : a ≤ b := by
    have h1 : a ≤ 1 := by
      dsimp [a]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : 1 ≤ b := by
      dsimp [b]
      exact Real.one_le_sqrt.mpr (by norm_num)
    linarith
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => N * u ^ 2) (N * (2 * u)) u := by
    intro u
    simpa using ((hasDerivAt_pow 2 u).const_mul N)
  have hcont : ContinuousOn (fun u : ℝ => N * u ^ 2) (Icc a b) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have hmono : StrictMonoOn (fun u : ℝ => N * u ^ 2) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := lt_trans ha hu.1
    rw [(hderiv u).deriv]
    positivity
  have hinj : InjOn (fun u : ℝ => N * u ^ 2) (Icc a b) := hmono.injOn
  have hwithin : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u : ℝ => N * u ^ 2) (N * (2 * u))
      (Icc a b) u := fun u _ => (hderiv u).hasDerivWithinAt
  have himg : (fun u : ℝ => N * u ^ 2) '' Icc a b = Icc (N / 2) (3 * N) := by
    rw [hcont.image_Icc_of_monotoneOn hab hmono.monotoneOn]
    congr 1
    · dsimp [a]
      have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq]
      ring
    · dsimp [b]
      have hsq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [hsq]
      ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hwithin hinj]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro u hu
  have hu0 : 0 ≤ u := le_trans ha.le hu.1
  have habs : |N * (2 * u)| = 2 * N * u := by
    rw [abs_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [habs]

/-- **The obligation.**  Repeated integration by parts discharges
`diIntegrationByPartsObligation`: the constant `K` depends only on `p`, `θ` and `η`. -/
theorem diIntegrationByPartsObligation_holds : diIntegrationByPartsObligation := by
  unfold diIntegrationByPartsObligation
  intro p θ η _hp hθ0 hθ _hη1 hsupp hη
  obtain ⟨K, hK0, hK⟩ := diIbp_interval_bound_uniform hθ0 hθ hη hsupp p
  refine ⟨K, hK0, fun N ω B c hN hc hω hB => ?_⟩
  have hab := diIbpLo_le_hi hθ0 hθ
  set F : ℝ → ℂ := fun t => (η (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B * Real.sqrt t : ℝ) : ℂ))
  set G : ℝ → ℂ := fun s => ((diIbpAmp N η s : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (diIbpPhase N ω B s : ℂ))
  have hsuppF : Function.support F ⊆ Icc (N / 2) (3 * N) := by
    intro t ht
    simp only [Function.mem_support] at ht
    have hηne : η (t / N) ≠ 0 := by
      intro h0
      apply ht
      simp only [F, h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨h1, h2⟩ := hsupp (t / N) hηne
    have hlo : diCutoffSupportLo = (1 / 2 : ℝ) := rfl
    have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
    rw [hlo] at h1
    rw [hhi] at h2
    have h1' : N / 2 ≤ t := by
      have := (le_div_iff₀ hN).mp h1
      linarith
    have h2' : t ≤ 3 * N := by
      have := (div_le_iff₀ hN).mp h2
      linarith
    exact ⟨h1', h2'⟩
  have hwhole : (∫ t : ℝ, F t) = ∫ t in Icc (N / 2) (3 * N), F t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ t, H t) ?_
    funext t
    by_cases ht : t ∈ Icc (N / 2) (3 * N)
    · exact (Set.indicator_of_mem ht F).symm
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsuppF (Function.mem_support.mpr hne))
  have hchg : (∫ t in Icc (N / 2) (3 * N), F t) =
      ∫ s in Icc (1 / Real.sqrt 2) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2) :=
    diIbp_change_of_variables N hN F
  have hfun : ∀ s ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 3),
      (2 * N * s) • F (N * s ^ 2) = G s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    have hsq : Real.sqrt (N * s ^ 2) = Real.sqrt N * s := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_sq hs0]
    have hdiv : (N * s ^ 2) / N = s ^ 2 := by field_simp [hN.ne']
    have hexp : (ω * (N * s ^ 2) + B * (Real.sqrt N * s) : ℝ) =
        ω * N * s ^ 2 + B * Real.sqrt N * s := by ring
    simp only [F, G, diIbpAmp, diIbpPhase, hdiv, hsq, Complex.real_smul, hexp]
    push_cast
    ring
  have hsub : Icc (1 / Real.sqrt 2) (Real.sqrt 3) ⊆
      Icc (diIbpLo θ) (diIbpHi θ) := by
    intro s hs
    have h1 : diIbpLo θ ≤ 1 / Real.sqrt 2 := by
      have h := diIbpLo_lt hθ0 hθ
      rw [sqrt_supportLo] at h
      exact h.le
    have h2 : Real.sqrt 3 ≤ diIbpHi θ := by
      have h := diIbpHi_gt hθ
      rw [sqrt_supportHi] at h
      exact h.le
    exact ⟨le_trans h1 hs.1, le_trans hs.2 h2⟩
  have hGzero : ∀ s ∈ Icc (diIbpLo θ) (diIbpHi θ),
      s ∉ Icc (1 / Real.sqrt 2) (Real.sqrt 3) → G s = 0 := by
    intro s hs hnot
    have hs0 : 0 < s := lt_of_lt_of_le (diIbpLo_pos hθ0 hθ) hs.1
    have hη0 : η (s ^ 2) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp (s ^ 2) hne
      have hlo : diCutoffSupportLo = (1 / 2 : ℝ) := rfl
      have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
      rw [hlo] at h1
      rw [hhi] at h2
      have hA : 1 / Real.sqrt 2 ≤ s := by
        have h4 : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have h3 : (1 / Real.sqrt 2) ^ 2 ≤ s ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_pos (by positivity), abs_of_pos hs0] at h5
        exact h5
      have hB : s ≤ Real.sqrt 3 := by
        have h4 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        have h3 : s ^ 2 ≤ Real.sqrt 3 ^ 2 := by linarith
        have h5 := sq_le_sq.mp h3
        rw [abs_of_pos hs0, abs_of_nonneg (Real.sqrt_nonneg 3)] at h5
        exact h5
      exact hnot ⟨hA, hB⟩
    simp only [G, diIbpAmp, hη0, mul_zero, Complex.ofReal_zero, zero_mul]
  have hwiden : (∫ s in Icc (1 / Real.sqrt 2) (Real.sqrt 3), G s) =
      ∫ s in Icc (diIbpLo θ) (diIbpHi θ), G s := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine congrArg (fun H : ℝ → ℂ => ∫ s, H s) ?_
    funext s
    by_cases hs : s ∈ Icc (diIbpLo θ) (diIbpHi θ)
    · by_cases hs' : s ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 3)
      · rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs', Set.indicator_of_mem hs]
        exact (hGzero s hs hs').symm
    · have hs' : s ∉ Icc (1 / Real.sqrt 2) (Real.sqrt 3) := fun h => hs (hsub h)
      rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs]
  have hIcc : (∫ s in Icc (diIbpLo θ) (diIbpHi θ), G s) =
      ∫ s in diIbpLo θ..diIbpHi θ, G s := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hbound := hK N ω B c hN hc hω hB
  have hpow : (N * |ω|)⁻¹ ^ p = (|ω| * N) ^ (-(p : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg (mul_nonneg hN.le (abs_nonneg ω)), mul_comm]
  calc ‖∫ t : ℝ, F t‖
      = ‖∫ t in Icc (N / 2) (3 * N), F t‖ := by rw [hwhole]
    _ = ‖∫ s in Icc (1 / Real.sqrt 2) (Real.sqrt 3), (2 * N * s) • F (N * s ^ 2)‖ := by
        rw [hchg]
    _ = ‖∫ s in Icc (1 / Real.sqrt 2) (Real.sqrt 3), G s‖ := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hfun]
    _ = ‖∫ s in Icc (diIbpLo θ) (diIbpHi θ), G s‖ := by rw [hwiden]
    _ = ‖∫ s in diIbpLo θ..diIbpHi θ, G s‖ := by rw [hIcc]
    _ ≤ K * N * (N * |ω|)⁻¹ ^ p := hbound
    _ = K * N * (|ω| * N) ^ (-(p : ℝ)) := by rw [hpow]

end GoldbachCircleToolkit
