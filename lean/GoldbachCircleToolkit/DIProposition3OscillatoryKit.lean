import GoldbachCircleToolkit.DIProposition3Kit
import GoldbachCircleToolkit.DICuspKloostermanKit
import GoldbachCircleToolkit.DIHybridLargeSieveKit
import GoldbachCircleToolkit.CongruenceVarianceCircleKit
import GoldbachCircleToolkit.RamanujanGcdBoundKit
import Mathlib

/-!
# Oscillatory / Poisson machinery for DI Proposition 3, estimate (1.27)

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.

This module freezes the statement of estimate (1.27) of Proposition 3 (printed
p. 229) and machine-checks the parts of its proof on printed pp. 256--257 that
are elementary analysis and arithmetic.  The Poisson summation step and the
repeated integration by parts are stated as explicit `Prop`-valued obligations
at the end of the file.  The target estimate itself is **not** claimed here, and
**the printed zero-frequency line `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` of printed
p. 257 is not discharged either**: the printed `δ₁`-sum runs over the solution
set of (2.15)--(2.16), which is generally a proper subset of `(ZMod c)ˣ`, so the
full unit-group von Sterneck bound proved here is a different statement.

**The printed argument covers only part of the range of (1.27).**  Printed
p. 256 opens the section with: Now we proceed to prove (1.27) for `c ≦ N^{1−ε}`,
the remaining range `N^{1−ε} < c ≦ N` being covered by (1.26).  The
declarations below formalise the `c ≦ N^{1−ε}` argument only; nothing here
covers the `(1.26)` half.

**The formalised route does not cover the whole printed range of `θ`.**  The
frozen statement quantifies `0 < θ < 2`, as printed, but
`diIntegrationByPartsObligation` is stated for `θ < (2+√2)/2 ≈ 1.707` only,
because the whole-support phase-derivative margin `1 − (2−√2)θ` is positive
exactly below that threshold.  The route formalised here therefore does not
reach (1.27) for `θ ∈ [(2+√2)/2, 2)`.  Whether the printed `θ < 2` can be
recovered, for instance by splitting the integral at `t = N`, is not settled
here.

**The implied constant of (1.27).**  Printed (1.27) writes `≪_ε`, and printed
p. 232, Theorem 5 (1.38), states explicitly: the constant implied in `≪`
depending on `ε` alone.  `proposition3Estimate127` follows that reading and
quantifies `∃ C` after `ε` and before `P`, so `C` is uniform in the cusp `a`, in
`q` and in `c`.  This is a reading of the printed text, recorded here because
printed (1.27) itself does not spell it out.

## Page / equation map

`p. NNN` always means the printed page.  The tag `not printed` marks a
declaration that is this module's own route to a printed `≪`, not a
transcription of a printed line.

| Lean declaration | paper |
| :--- | :--- |
| `proposition3Estimate127` | (1.27), printed p. 229, with `S_aa(m,n;c)` instantiated as `DICuspKloosterman.cuspKloostermanSum P P.paperSelector m n` and `c = P.modulusC` |
| `diCutoffSupportLo`, `diCutoffSupportHi` | `η(x) = 0` outside `(1/2, 3)`, printed p. 256 |
| `diFrequencyA` | `A = (α₁−α₂)/c`, printed p. 256 |
| `diFrequencyB` | `B = 2(√m₁−√m₂)θ/c`, printed p. 256 |
| `diPhaseDerivative` | derivative of `(A−u)t + B√t`, printed p. 257 |
| `diPaperMargin_pos` | `1 − (√2−1)θ > 0` for `θ < 2`; the positivity behind the printed `|B|/2√t ≦ (√2−1)θc^{-1}` |
| `diB_derivative_le_paper` | `|B|/2√t ≦ (√2−1)θc^{-1}`, printed p. 257, on `t ≥ N` |
| `diPhaseDerivative_lower_bound_paper` | **not printed**: the phase-derivative lower bound on `t ≥ N`, obtained from the two printed ingredients `|A−u| ≧ 1/c` and `|B|/2√t ≦ (√2−1)θc^{-1}` of printed p. 257 |
| `diB_derivative_le_on_support`, `diPhaseDerivative_lower_bound`, `diFullSupportMargin_pos` | **not printed**: the same bounds on the whole support `t ≥ N/2`, which need `θ < (2+√2)/2` |
| `abs_sub_ge_inv_of_lattice` | `u ≠ A ⟹ |A−u| ≥ 1/c`, printed p. 257 |
| `poissonDualTail_le` | a truncated absolute-value form of `∑_{u≠A} f̂(u) ≪ N(c/N)^p`, printed p. 257 |
| `diFrequency_eq_int_imp_dvd` | `u = A ⟹ α₁ ≡ α₂ (mod c)`, printed p. 257 |
| `diResiduePair_injective` | `α₁ ≡ α₂ ⟹ δ₁ ≡ δ₂`, printed p. 257 |
| `diTrivialEstimate_fhatA` | `f̂(A) ≪ N`, printed p. 257 |
| `gcd_harmonic_row_sum_le` | **not printed**: the elementary route towards the row-sum term of printed p. 257.  Printed p. 257 states only the combined `≪ θ^{-1}cN^{1+ε}‖b_N‖₂⁴`; the intermediate `∑_{m₁≠m₂} |b_{m₁}b_{m₂}| (m₁−m₂,c)/|m₁−m₂| ≪ N^ε ‖b_N‖₂²` is this module's own step, not a printed line |
| `diShiftedRowSum_le`, `diFixedRowSum_le`, `diTwoSidedRowSum_le` | **not printed**: the row-sum Cauchy--Schwarz step; the Cauchy--Schwarz line itself is on printed p. 256 |
| `diEpsilonBudget` | square-root / `ε` budget, printed p. 257 |
| `diPoissonSummationObligation` | `∑ f(n) = ∑ f̂(u)`, printed pp. 256--257 |
| `diIntegrationByPartsObligation` | `f̂(u) ≪ N(|A−u|N)^{-p}`, printed p. 257 |
| `diUnitGroupRamanujanGcdObligation` | **not printed**: the full unit-group Ramanujan bound `‖∑_{x ∈ (ZMod c)ˣ} e(kx/c)‖ ≤ (|k|,c)`.  The printed p. 257 line `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` is **not** this statement and is **not** discharged here |
| `diUnitGroupRamanujanGcdObligation_holds` | discharge of the preceding line, from the upstream von Sterneck bound |

## Conventions confirmed against the scan

* `e(x) = exp(2πi x)`; the repository's `diOscillatoryPhase θ c m n` is
  `exp(i · 4πθ√(mn)/c) = e(2θ√(mn)/c)`, matching printed p. 256.  Every
  `Complex.exp` in the two obligations at the end of this file carries the
  factor `2π`, because the paper writes `e(·)` throughout.
* Printed p. 256 defines the cutoff by
  `η(x) = 1 if x ∈ (1, 2]; 0 if x ∉ (1/2, 3)`, and demands `η` to be of `C^∞`
  class.  Hence the Cauchy--Schwarz weight is `η(n/N)` — **not**
  `η(√(mn)/N)`, which is only used for the Mellin separation behind (1.26) —
  and the oscillatory integral has support `t ∈ (N/2, 3N)`.
* `f(n) = η(n/N) e(An + B√n)` with `A = (α₁−α₂)/c` on the `α`-side and
  `B = 2(√m₁−√m₂)θ/c` on the `δ`-side; the Poisson phase is
  `(A − u)t + B√t`, i.e. the Fourier **minus**-sign convention.
* The paper's printed line — If `u ≠ A` then `|A−u| ≥ 1/c` while
  `|B|/2√t ≦ (√2−1)θc^{-1} ≦ 2(√2−1)c^{-1}` — does not state the range of `t`
  on which it is used.  The only reading that makes it hold on the support is
  `√t > √N`, i.e. `t ≥ N`; that restriction is this module's reconstruction,
  not printed text.  Since the support of `η` is `(1/2, 3)`, the printed
  constant then holds only on the part of the support where `η` need not
  vanish.  On the whole support `t ≥ N/2` one
  gets `|B|/2√t ≦ (2−√2)θ/c` instead, and the resulting phase-derivative margin
  `1 − (2−√2)θ` is positive exactly when `θ < (2+√2)/2 ≈ 1.707`.  The printed
  hypothesis `θ < 2` therefore does **not** suffice on the whole support.  Both
  versions are formalised below, and the difference is recorded explicitly
  rather than papered over.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIProposition3Oscillatory

private theorem sqrt_two_sub_one_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ## 1. The frozen statement of (1.27) -/

/--
Estimate (1.27) of Proposition 3 of Deshouillers--Iwaniec, printed p. 229:

`|B_a(θ,c,N)| ≪_ε θ^{-1/2} c^{1/2} N^{1/2+ε} ‖b_N‖₂²`,
valid for `0 < θ < 2` and `0 < c < N`.

`B_a(θ,c,N)` is the printed sum
`∑_{N<m,n≤2N} b_m b̄_n S_aa(m,n;c) e(2√(mn)θ/c)`, so the cusp Kloosterman
kernel `S_aa(m,n;c)` of (2.14)--(2.16) is **not** a free parameter: it is
instantiated here with `DICuspKloosterman.cuspKloostermanSum P P.paperSelector`
and `c = P.modulusC`.  Quantifying over an unconstrained `S : ℕ → ℕ → ℂ` would
make this statement strictly stronger than (1.27) and refutable — take `b`
supported at a single index `m₀` of the dyadic block, so that
`proposition3B` collapses to `‖b m₀‖² · ‖S m₀ m₀‖`, and then choose `S m₀ m₀`
larger than the right-hand side after `C` has been fixed.

The implicit constant is expanded as an explicit positive constant depending
only on `ε`, quantified before `P`, `N`, `θ` and `b`.
-/
def proposition3Estimate127 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : DICuspKloosterman.CuspParameters) (N θ : ℝ) (b : ℕ → ℂ),
        0 < N → 1 ≤ P.modulusC → (P.modulusC : ℝ) < N → 0 < θ → θ < 2 →
        ‖DIProposition3.proposition3B N θ (P.modulusC : ℝ) b
            (DICuspKloosterman.cuspKloostermanSum P P.paperSelector)‖ ≤
          C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) *
            DIProposition3.proposition3CoefficientEnergy N b

/-! ## 2. The cutoff, the two frequencies and the phase derivative -/

/-- Left endpoint of the support of DI's smooth cutoff `η`.  Printed p. 256
defines `η(x) = 1 if x ∈ (1, 2]; 0 if x ∉ (1/2, 3)`, so `η` vanishes outside
`(1/2, 3)`. -/
noncomputable def diCutoffSupportLo : ℝ := 1 / 2

/-- Right endpoint of the support of DI's smooth cutoff `η` (printed p. 256). -/
noncomputable def diCutoffSupportHi : ℝ := 3

/-- The linear frequency `A = (α₁ − α₂)/c` of printed p. 256. -/
noncomputable def diFrequencyA (α₁ α₂ : ℤ) (c : ℕ) : ℝ :=
  ((α₁ - α₂ : ℤ) : ℝ) / (c : ℝ)

/-- The square-root frequency `B = 2(√m₁ − √m₂)θ/c` of printed p. 256. -/
noncomputable def diFrequencyB (m₁ m₂ : ℕ) (θ : ℝ) (c : ℕ) : ℝ :=
  2 * (Real.sqrt (m₁ : ℝ) - Real.sqrt (m₂ : ℝ)) * θ / (c : ℝ)

/-- Derivative with respect to `t` of the Poisson dual phase
`(A − u)t + B√t` (printed p. 257). -/
noncomputable def diPhaseDerivative (A B t : ℝ) : ℝ :=
  A + B / (2 * Real.sqrt t)

/-! ## 3. The two phase-derivative margins -/

/-- The margin used by the printed text on `t ≥ N`: `1 − (√2 − 1)θ > 0` for
`θ < 2`.  This is the positivity behind the printed chain
`|B|/2√t ≦ (√2 − 1)θc^{-1} ≦ 2(√2 − 1)c^{-1}` of printed p. 257. -/
theorem diPaperMargin_pos {θ : ℝ} (hθ2 : θ < 2) :
    0 < 1 - (Real.sqrt 2 - 1) * θ := by
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_nonneg
  nlinarith

/-- The margin on the **whole** support `t ≥ N/2`: `1 − (2 − √2)θ > 0` for
`θ < (2 + √2)/2`.

This is not a printed line.  The printed p. 257 bound is used with `√t > √N`,
which only holds on `t ≥ N`; that restriction is this module's reconstruction of
the unstated range.  On the whole support one has `√N/√t ≤ √2` and the constant
`√2 − 1` becomes `2 − √2`.  The threshold `(2 + √2)/2 ≈ 1.707` is strictly
below the printed `θ < 2`, so the printed hypothesis does not by itself make
the phase derivative bounded away from zero on the whole support. -/
theorem diFullSupportMargin_pos {θ : ℝ} (hθ : θ < (2 + Real.sqrt 2) / 2) :
    0 < 1 - (2 - Real.sqrt 2) * θ := by
  have hpos : 0 < 2 - Real.sqrt 2 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hkey : (2 - Real.sqrt 2) * ((2 + Real.sqrt 2) / 2) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hmul : (2 - Real.sqrt 2) * θ < (2 - Real.sqrt 2) * ((2 + Real.sqrt 2) / 2) :=
    mul_lt_mul_of_pos_left hθ hpos
  linarith

/-! ## 4. The `u ≠ A` lattice step -/

/-- Route step 3, first half: `u ≠ A` implies `|A − u| ≥ 1/c`.

Since `A = (α₁ − α₂)/c` with `α₁, α₂ ∈ ℤ` and `u ∈ ℤ`, the difference
`A − u` is a nonzero integer divided by `c`. -/
theorem abs_sub_ge_inv_of_lattice {α₁ α₂ u : ℤ} {c : ℕ} (hc : 0 < c)
    (hne : diFrequencyA α₁ α₂ c ≠ (u : ℝ)) :
    1 / (c : ℝ) ≤ |diFrequencyA α₁ α₂ c - (u : ℝ)| := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hrew : diFrequencyA α₁ α₂ c - (u : ℝ) =
      ((α₁ - α₂ - u * (c : ℤ) : ℤ) : ℝ) / (c : ℝ) := by
    unfold diFrequencyA
    have hc' : (c : ℝ) ≠ 0 := hcR.ne'
    push_cast
    field_simp [hc']
  have hz : α₁ - α₂ - u * (c : ℤ) ≠ 0 := by
    intro h0
    apply hne
    have hsub : diFrequencyA α₁ α₂ c - (u : ℝ) = 0 := by
      rw [hrew, h0]
      simp
    linarith
  have h1 : (1 : ℝ) ≤ |((α₁ - α₂ - u * (c : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  rw [hrew, abs_div, abs_of_pos hcR]
  exact div_le_div_of_nonneg_right h1 hcR.le

/-! ## 5. The quantitative phase-derivative lower bound -/

/-- Triangle-inequality lower bound for the phase derivative. -/
theorem diPhaseDerivative_abs_ge (A B t : ℝ) (ht : 0 < t) :
    |A| - |B| / (2 * Real.sqrt t) ≤ |diPhaseDerivative A B t| := by
  unfold diPhaseDerivative
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have htri : |A| ≤ |A + B / (2 * Real.sqrt t)| + |B / (2 * Real.sqrt t)| := by
    have h := abs_add_le (A + B / (2 * Real.sqrt t)) (-(B / (2 * Real.sqrt t)))
    have h2 : A + B / (2 * Real.sqrt t) + -(B / (2 * Real.sqrt t)) = A := by ring
    rw [h2, abs_neg] at h
    linarith
  have habsX : |B / (2 * Real.sqrt t)| = |B| / (2 * Real.sqrt t) := by
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hst)]
  linarith

/-- Route step 3, the printed bound: on `t ≥ N`, `|B|/2√t ≦ (√2 − 1)θ/c`.
This is the first inequality of the printed chain on p. 257. -/
theorem diB_derivative_le_paper {B N c θ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hθ : 0 < θ)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    {t : ℝ} (ht : N ≤ t) :
    |B| / (2 * Real.sqrt t) ≤ (Real.sqrt 2 - 1) * θ / c := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hst' : Real.sqrt N ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have h1 : |B| / (2 * Real.sqrt t) ≤
      θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) := by
    calc |B| / (2 * Real.sqrt t)
      _ ≤ (2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) / (2 * Real.sqrt t) :=
          div_le_div_of_nonneg_right hB (by positivity)
      _ = θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) := by ring
  have h2 : θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) ≤
      θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt N) := by
    apply div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hθ.le sqrt_two_sub_one_nonneg) (Real.sqrt_nonneg N))
      (by positivity)
    exact mul_le_mul_of_nonneg_left hst' hc.le
  have h3 : θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt N) =
      (Real.sqrt 2 - 1) * θ / c := by
    rw [mul_div_mul_right _ _ hsN.ne']
    ring
  linarith

/-- Route step 3, the whole-support bound.  On `t ≥ N/2` one has `√N/√t ≤ √2`,
so the printed constant `√2 − 1` becomes `2 − √2`.  This is **not** a printed
line; see `diFullSupportMargin_pos` for the price it costs in `θ`. -/
theorem diB_derivative_le_on_support {B N c θ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hθ : 0 < θ)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    {t : ℝ} (ht : N / 2 ≤ t) :
    |B| / (2 * Real.sqrt t) ≤ (2 - Real.sqrt 2) * θ / c := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hs12 : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 < t := by linarith
  have hst' : Real.sqrt (1 / 2 : ℝ) * Real.sqrt N ≤ Real.sqrt t := by
    have h1 : (1 / 2 : ℝ) * N ≤ t := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (by norm_num)] at h2
  have h1 : |B| / (2 * Real.sqrt t) ≤
      θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) := by
    calc |B| / (2 * Real.sqrt t)
      _ ≤ (2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c) / (2 * Real.sqrt t) :=
          div_le_div_of_nonneg_right hB (by positivity)
      _ = θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) := by ring
  have h2 : θ * (Real.sqrt 2 - 1) * Real.sqrt N / (c * Real.sqrt t) ≤
      θ * (Real.sqrt 2 - 1) * Real.sqrt N /
        (c * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt N)) := by
    apply div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hθ.le sqrt_two_sub_one_nonneg) (Real.sqrt_nonneg N))
      (by positivity)
    exact mul_le_mul_of_nonneg_left hst' hc.le
  have h3 : θ * (Real.sqrt 2 - 1) * Real.sqrt N /
        (c * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt N)) =
      θ * (Real.sqrt 2 - 1) / (c * Real.sqrt (1 / 2 : ℝ)) := by
    rw [div_eq_div_iff (mul_ne_zero hc.ne' (mul_ne_zero hs12.ne' hsN.ne'))
      (mul_ne_zero hc.ne' hs12.ne')]
    ring
  have h4 : θ * (Real.sqrt 2 - 1) / (c * Real.sqrt (1 / 2 : ℝ)) =
      (2 - Real.sqrt 2) * θ / c := by
    have hs12eq : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have hkey : (Real.sqrt 2 - 1) / Real.sqrt (1 / 2 : ℝ) = 2 - Real.sqrt 2 := by
      rw [hs12eq, one_div (Real.sqrt 2), div_inv_eq_mul]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    calc θ * (Real.sqrt 2 - 1) / (c * Real.sqrt (1 / 2 : ℝ))
      _ = θ * ((Real.sqrt 2 - 1) / Real.sqrt (1 / 2 : ℝ)) / c := by ring
      _ = θ * (2 - Real.sqrt 2) / c := by rw [hkey]
      _ = (2 - Real.sqrt 2) * θ / c := by ring
  linarith

/-- Route step 3: the quantitative lower bound for the phase derivative on the
**whole** support `t ≥ N/2`.  Here `A` stands for the shifted frequency
`A − u` of printed p. 257, and `1/c ≤ |A|` is `abs_sub_ge_inv_of_lattice`.
The margin is positive exactly when `θ < (2 + √2)/2`, see
`diFullSupportMargin_pos`; the printed hypothesis `θ < 2` is not enough. -/
theorem diPhaseDerivative_lower_bound {A B N c θ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hθ : 0 < θ) (hA : 1 / c ≤ |A|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    {t : ℝ} (ht : N / 2 ≤ t) :
    (1 - (2 - Real.sqrt 2) * θ) / c ≤ |diPhaseDerivative A B t| := by
  have ht0 : 0 < t := by linarith
  have hder := diPhaseDerivative_abs_ge A B t ht0
  have hB' := diB_derivative_le_on_support hN hc hθ hB ht
  have hsplit : (1 - (2 - Real.sqrt 2) * θ) / c =
      1 / c - (2 - Real.sqrt 2) * θ / c := by
    field_simp [hc.ne']
  linarith

/-- The printed form of the same lower bound, on `t ≥ N`, where the margin
`1 − (√2 − 1)θ` is positive for every `θ < 2`. -/
theorem diPhaseDerivative_lower_bound_paper {A B N c θ : ℝ} (hN : 0 < N)
    (hc : 0 < c) (hθ : 0 < θ) (hA : 1 / c ≤ |A|)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    {t : ℝ} (ht : N ≤ t) :
    (1 - (Real.sqrt 2 - 1) * θ) / c ≤ |diPhaseDerivative A B t| := by
  have ht0 : 0 < t := by linarith
  have hder := diPhaseDerivative_abs_ge A B t ht0
  have hB' := diB_derivative_le_paper hN hc hθ hB ht
  have hsplit : (1 - (Real.sqrt 2 - 1) * θ) / c =
      1 / c - (Real.sqrt 2 - 1) * θ / c := by
    field_simp [hc.ne']
  linarith

/-! ## 6. The absolutely summable Poisson dual tail -/

/-- Telescoping bound `∑_{k=1}^{n} 1/k² ≤ 2 − 1/n` for `n ≥ 1`, obtained from
`1/(k+1)² ≤ 1/k − 1/(k+1)`.  The `n = 1` base case is handled separately because
the telescoping identity degenerates there. -/
private theorem sum_range_shift_inv_sq_le_two_div :
    ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rw [Finset.sum_range_succ]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
      norm_num
    · have ihm := ih (by omega)
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have hsub : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) =
            1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp
          ring
        rw [hsub]
        rw [div_le_div_iff₀ (pow_pos hm1 2) (mul_pos hmpos hm1)]
        rw [one_mul, one_mul, sq ((m : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ∑ x ∈ Finset.range m, (1 : ℝ) / ((x : ℝ) + 1) ^ 2 +
            (1 : ℝ) / ((m : ℝ) + 1) ^ 2
        _ ≤ (2 - 1 / (m : ℝ)) + (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) :=
            add_le_add ihm hstep
        _ = 2 - 1 / ((m : ℝ) + 1) := by ring
        _ = 2 - 1 / ((m + 1 : ℕ) : ℝ) := by push_cast; ring

/-- The discrete `1/k²` tail is bounded by `2 − 1/(n+1)`. -/
private theorem sum_range_shift_inv_sq_le_two_sub (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤
      2 - 1 / ((n : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 := sum_range_shift_inv_sq_le_two_div n (by omega)
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by linarith)
    linarith

/-- The discrete `1/k²` tail is bounded by `2`. -/
theorem sum_range_shift_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := sum_range_shift_inv_sq_le_two_sub n
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private theorem inv_le_abs_sub_of_lattice {A : ℝ} {c : ℕ} (hc : 0 < c)
    {z : ℤ} (hz : (c : ℝ) * A = (z : ℝ)) (u : ℤ) (hu : (u : ℝ) ≠ A) :
    1 / (c : ℝ) ≤ |A - (u : ℝ)| := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hrew : A - (u : ℝ) = ((z - u * (c : ℤ) : ℤ) : ℝ) / (c : ℝ) := by
    have hA : A = (z : ℝ) / (c : ℝ) := by
      field_simp [hcR.ne']
      linarith
    rw [hA]
    push_cast
    field_simp [hcR.ne']
  have hz0 : z - u * (c : ℤ) ≠ 0 := by
    intro h0
    apply hu
    have hsub : A - (u : ℝ) = 0 := by
      rw [hrew, h0]
      simp
    linarith
  have h1 : (1 : ℝ) ≤ |((z - u * (c : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz0
  rw [hrew, abs_div, abs_of_pos hcR]
  exact div_le_div_of_nonneg_right h1 hcR.le

/-- One-sided discrete tail: for a finite set of integers strictly below `A`,
`∑ |A − u|^{-p} ≤ c^p + 2`. -/
private theorem sum_abs_sub_rpow_below_le {A : ℝ} {s : Finset ℤ} {p c : ℝ}
    (hp : 2 ≤ p) (hc : 0 < c)
    (hl : ∀ u ∈ s, 1 / c ≤ |A - (u : ℝ)|)
    (hbelow : ∀ u ∈ s, (u : ℝ) < A) :
    ∑ u ∈ s, |A - (u : ℝ)| ^ (-p) ≤ c ^ p + 2 := by
  classical
  let e : ℤ → ℕ := fun u => (Int.floor A - u).toNat
  let K : ℕ := s.sup e + 1
  let g : ℕ → ℝ := fun k => (max (k : ℝ) (1 / c)) ^ (-p)
  have hu_le : ∀ u ∈ s, u ≤ Int.floor A := by
    intro u hu
    have hlt : (u : ℝ) < A := hbelow u hu
    have hfl : A < (Int.floor A : ℝ) + 1 := by
      have := Int.lt_floor_add_one A
      exact_mod_cast this
    have hz : u < Int.floor A + 1 := by
      have : (u : ℝ) < (Int.floor A : ℝ) + 1 := lt_trans hlt hfl
      exact_mod_cast this
    omega
  have he_nonneg : ∀ u ∈ s, 0 ≤ Int.floor A - u := by
    intro u hu
    have := hu_le u hu
    omega
  have he : Set.InjOn e ↑s := by
    intro u₁ hu₁ u₂ hu₂ h
    have hnn₁ := Int.toNat_of_nonneg (he_nonneg u₁ (Finset.mem_coe.mp hu₁))
    have hnn₂ := Int.toNat_of_nonneg (he_nonneg u₂ (Finset.mem_coe.mp hu₂))
    have h'' : ((Int.floor A - u₁).toNat : ℤ) =
        ((Int.floor A - u₂).toNat : ℤ) := by
      have h1 : (Int.floor A - u₁).toNat = (Int.floor A - u₂).toNat := h
      exact_mod_cast h1
    rw [hnn₁, hnn₂] at h''
    omega
  have hbound : ∀ u ∈ s, |A - (u : ℝ)| ^ (-p) ≤ g (e u) := by
    intro u hu
    have hpos : 0 < A - (u : ℝ) := by linarith [hbelow u hu]
    have habs : |A - (u : ℝ)| = A - (u : ℝ) := abs_of_pos hpos
    have h1 : 1 / c ≤ |A - (u : ℝ)| := hl u hu
    have h2 : (e u : ℝ) ≤ |A - (u : ℝ)| := by
      have heq : (e u : ℝ) = (Int.floor A : ℝ) - (u : ℝ) := by
        have hnn : ((Int.floor A - u).toNat : ℤ) = Int.floor A - u :=
          Int.toNat_of_nonneg (he_nonneg u hu)
        have hz : (e u : ℤ) = Int.floor A - u := hnn
        calc (e u : ℝ)
          _ = ((e u : ℤ) : ℝ) := (Int.cast_natCast (e u)).symm
          _ = ((Int.floor A - u : ℤ) : ℝ) := congrArg (fun x : ℤ => (x : ℝ)) hz
          _ = (Int.floor A : ℝ) - (u : ℝ) := Int.cast_sub _ _
      rw [heq, habs]
      have hfl' : (Int.floor A : ℝ) ≤ A := Int.floor_le A
      linarith [hfl']
    have hmax : max (e u : ℝ) (1 / c) ≤ |A - (u : ℝ)| := max_le h2 h1
    have hmaxpos : 0 < max (e u : ℝ) (1 / c) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / c) (le_max_right _ _)
    calc |A - (u : ℝ)| ^ (-p)
      _ = (|A - (u : ℝ)|)⁻¹ ^ p := Real.rpow_neg_eq_inv_rpow _ _
      _ ≤ (max (e u : ℝ) (1 / c))⁻¹ ^ p := by
          apply Real.rpow_le_rpow (inv_nonneg.mpr (abs_nonneg _))
            (inv_anti₀ hmaxpos hmax) (by linarith)
      _ = (max (e u : ℝ) (1 / c)) ^ (-p) := (Real.rpow_neg_eq_inv_rpow _ _).symm
      _ = g (e u) := rfl
  have hsum : ∑ u ∈ s, |A - (u : ℝ)| ^ (-p) ≤ ∑ k ∈ Finset.range K, g k := by
    apply Finset.sum_le_sum_of_injOn e he
    · intro k hk
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := e) hu))
    · intro u hu
      exact hbound u (Finset.mem_coe.mp hu)
    · intro k _ _
      exact Real.rpow_nonneg (le_max_of_le_right (by positivity)) (-p)
  have hg0 : g 0 = c ^ p := by
    simp only [g, Nat.cast_zero, max_eq_right (by positivity : (0 : ℝ) ≤ 1 / c)]
    rw [one_div, Real.rpow_neg (inv_nonneg.mpr hc.le) p, Real.inv_rpow hc.le p, inv_inv]
  have hgstep : ∀ j : ℕ, g (j + 1) ≤ (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    intro j
    have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hmax : (j : ℝ) + 1 ≤ max ((j + 1 : ℕ) : ℝ) (1 / c) := by
      have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [this]
      exact le_max_left _ _
    have hmaxpos : 0 < max ((j + 1 : ℕ) : ℝ) (1 / c) :=
      lt_of_lt_of_le hjpos hmax
    have h1 : g (j + 1) = (max ((j + 1 : ℕ) : ℝ) (1 / c))⁻¹ ^ p :=
      Real.rpow_neg_eq_inv_rpow _ _
    have h2 : (max ((j + 1 : ℕ) : ℝ) (1 / c))⁻¹ ^ p ≤
        (max ((j + 1 : ℕ) : ℝ) (1 / c))⁻¹ ^ (2 : ℝ) := by
      have hmax1 : 1 ≤ max ((j + 1 : ℕ) : ℝ) (1 / c) :=
        le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)) hmax
      apply Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hmaxpos)
        (inv_le_one_of_one_le₀ hmax1) hp
    have h3 : (max ((j + 1 : ℕ) : ℝ) (1 / c))⁻¹ ^ (2 : ℝ) =
        (max ((j + 1 : ℕ) : ℝ) (1 / c)) ^ (-(2 : ℝ)) :=
      (Real.rpow_neg_eq_inv_rpow _ 2).symm
    have h4 : (max ((j + 1 : ℕ) : ℝ) (1 / c)) ^ (-(2 : ℝ)) ≤
        ((j : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
      apply Real.rpow_le_rpow (inv_nonneg.mpr hmaxpos.le)
        (inv_anti₀ hjpos hmax) (by norm_num)
    have h5 : ((j : ℝ) + 1) ^ (-(2 : ℝ)) = 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [Real.rpow_neg hjpos.le]
      simp [one_div]
    linarith
  have htail : ∑ k ∈ Finset.range K, g k ≤ c ^ p + 2 := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · rw [hK0]; simp; positivity
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
      rw [hm, Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range m, g (j + 1) ≤
          ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hgstep j)
      have htwo := sum_range_shift_inv_sq_le_two m
      linarith [hg0]
  linarith

/-- Two-sided discrete tail: `∑_{u ∈ s} |A − u|^{-p} ≤ 2 c^p + 4` for `p ≥ 2`,
`c > 0`, provided `|A − u| ≥ 1/c` for every `u ∈ s` with `u ≠ A`.

The constant `2 c^p + 4` is what the one-sided argument below actually yields
(`c^p + 2` on each side).  The sharper `4 c^p` is true, but needs the lattice
reindexing `A − u = (z − c u)/c`; the printed estimate on p. 257 is only `(≪)`. -/
theorem sum_abs_sub_rpow_le {A : ℝ} {s : Finset ℤ} {p c : ℝ}
    (hp : 2 ≤ p) (hc : 0 < c)
    (hl : ∀ u ∈ s, (u : ℝ) ≠ A → 1 / c ≤ |A - (u : ℝ)|) :
    ∑ u ∈ s, (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p)) ≤
      2 * c ^ p + 4 := by
  classical
  let g : ℤ → ℝ := fun u =>
    if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p)
  have hsplit : ∑ u ∈ s, g u =
      ∑ u ∈ s.filter (fun u : ℤ => (u : ℝ) < A), g u +
        ∑ u ∈ s.filter (fun u : ℤ => ¬ (u : ℝ) < A), g u := by
    exact (Finset.sum_filter_add_sum_filter_not s
      (fun u : ℤ => (u : ℝ) < A) g).symm
  have hsecond : ∑ u ∈ s.filter (fun u : ℤ => ¬ (u : ℝ) < A), g u =
      ∑ u ∈ s.filter (fun u : ℤ => A < (u : ℝ)), g u := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hlt : (u : ℝ) < A
    · have hnot : ¬ A < (u : ℝ) := not_lt_of_gt hlt
      rw [ite_eq_right (not_not.mpr hlt), ite_eq_right hnot]
    · by_cases hgt : A < (u : ℝ)
      · have hnot : ¬ (u : ℝ) < A := not_lt_of_gt hgt
        rw [ite_eq_left hnot, ite_eq_left hgt]
      · have heq : (u : ℝ) = A := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [ite_eq_left hlt, ite_eq_right hgt]
        simp only [g]
        exact ite_eq_left heq
  have hfirst : ∑ u ∈ s.filter (fun u : ℤ => (u : ℝ) < A), g u ≤ c ^ p + 2 := by
    have hcongr : ∑ u ∈ s.filter (fun u : ℤ => (u : ℝ) < A), g u =
        ∑ u ∈ s.filter (fun u : ℤ => (u : ℝ) < A), |A - (u : ℝ)| ^ (-p) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hlt : (u : ℝ) < A := (Finset.mem_filter.mp hu).2
      have hne : (u : ℝ) ≠ A := ne_of_lt hlt
      simp [g, hne]
    rw [hcongr]
    apply sum_abs_sub_rpow_below_le hp hc
    · intro u hu
      exact hl u (Finset.mem_filter.mp hu).1 (ne_of_lt (Finset.mem_filter.mp hu).2)
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
  have hsecond' : ∑ u ∈ s.filter (fun u : ℤ => A < (u : ℝ)), g u ≤ c ^ p + 2 := by
    let s' : Finset ℤ := (s.filter (fun u : ℤ => A < (u : ℝ))).map
      ⟨fun u : ℤ => -u, neg_injective⟩
    have hcongr : ∑ u ∈ s.filter (fun u : ℤ => A < (u : ℝ)), g u =
        ∑ v ∈ s', (if (v : ℝ) = -A then (0 : ℝ) else |-A - (v : ℝ)| ^ (-p)) := by
      simp only [s', Finset.sum_map, Function.Embedding.coeFn_mk]
      apply Finset.sum_congr rfl
      intro u hu
      have hgt : A < (u : ℝ) := (Finset.mem_filter.mp hu).2
      have hne1 : (u : ℝ) ≠ A := ne_of_gt hgt
      have hne2 : ((-u : ℤ) : ℝ) ≠ -A := by
        rw [Int.cast_neg]
        intro h
        linarith
      have habs : |-A - ((-u : ℤ) : ℝ)| = |A - (u : ℝ)| := by
        rw [Int.cast_neg, show -A - -(u : ℝ) = -(A - (u : ℝ)) by ring, abs_neg]
      simp only [g]
      rw [ite_eq_right hne1, ite_eq_right hne2, habs]
    have hcongr2 : ∑ v ∈ s', (if (v : ℝ) = -A then (0 : ℝ) else |-A - (v : ℝ)| ^ (-p)) =
        ∑ v ∈ s', |-A - (v : ℝ)| ^ (-p) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      have hgt : A < (u : ℝ) := (Finset.mem_filter.mp hu).2
      have hne2 : ((-u : ℤ) : ℝ) ≠ -A := by
        rw [Int.cast_neg]
        intro h
        linarith
      have hgoal : (if ((-u : ℤ) : ℝ) = -A then (0 : ℝ)
          else |-A - ((-u : ℤ) : ℝ)| ^ (-p)) =
          |-A - ((-u : ℤ) : ℝ)| ^ (-p) := ite_eq_right hne2
      exact hgoal
    rw [hcongr]
    rw [hcongr2]
    apply sum_abs_sub_rpow_below_le hp hc
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      have hgt : A < (u : ℝ) := (Finset.mem_filter.mp hu).2
      have habs : |-A - ((-u : ℤ) : ℝ)| = |A - (u : ℝ)| := by
        rw [Int.cast_neg, show -A - -(u : ℝ) = -(A - (u : ℝ)) by ring, abs_neg]
      have hgoal : 1 / c ≤ |-A - ((-u : ℤ) : ℝ)| := by
        rw [habs]
        exact hl u (Finset.mem_filter.mp hu).1 (ne_of_gt hgt)
      exact hgoal
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      have hgt : A < (u : ℝ) := (Finset.mem_filter.mp hu).2
      have hgoal : ((-u : ℤ) : ℝ) < -A := by
        rw [Int.cast_neg]
        linarith
      exact hgoal
  calc ∑ u ∈ s, (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p))
    _ = ∑ u ∈ s, g u := rfl
    _ = ∑ u ∈ s.filter (fun u : ℤ => (u : ℝ) < A), g u +
          ∑ u ∈ s.filter (fun u : ℤ => ¬ (u : ℝ) < A), g u := hsplit
    _ ≤ (c ^ p + 2) + (c ^ p + 2) := by
        rw [hsecond]
        exact add_le_add hfirst hsecond'
    _ = 2 * c ^ p + 4 := by ring

/-- Route step 3, second half: the Poisson dual sum away from `u = A` is
absolutely summable.  This is a **truncated, absolute-value** form of printed
p. 257 — the paper sums `f̂(u)` over all `u ≠ A` and writes only `≪`:

`∑_{u ≠ A} f̂(u) ≪ N (c/N)^p ≪ c^{-1}`,

with the explicit constant `6`.  `sum_abs_sub_rpow_le` gives `2c^p + 4`, and
`2c^p + 4 ≤ 6c^p` follows from `c^p ≥ 1` for `1 ≤ c` and `2 ≤ p`; that step is
in the proof below.  The truncation to `Finset.Icc (-M) M` is what makes the
statement a finite inequality; passing to the limit in `M` is the step that
turns it into the printed `tsum` estimate. -/
theorem poissonDualTail_le {A : ℝ} {M : ℕ} {p N : ℝ} {c : ℕ}
    (hp : 2 ≤ p) (hN : 0 < N) (hc : 1 ≤ c)
    {z : ℤ} (hz : (c : ℝ) * A = (z : ℝ)) :
    N * ∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if (u : ℝ) = A then (0 : ℝ) else (|A - (u : ℝ)| * N) ^ (-p)) ≤
      6 * N * ((c : ℝ) / N) ^ p := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hl : ∀ u ∈ S, (u : ℝ) ≠ A → 1 / (c : ℝ) ≤ |A - (u : ℝ)| :=
    fun u _ hu => inv_le_abs_sub_of_lattice (by omega) hz u hu
  have hfactor : ∑ u ∈ S,
        (if (u : ℝ) = A then (0 : ℝ) else (|A - (u : ℝ)| * N) ^ (-p)) =
      N ^ (-p) * ∑ u ∈ S,
        (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases heq : (u : ℝ) = A
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      rw [Real.mul_rpow (abs_nonneg _) hN.le]
      ring
  have htail := sum_abs_sub_rpow_le (s := S) (p := p) (c := (c : ℝ)) hp hcpos hl
  have hmul : N * (N ^ (-p) * ∑ u ∈ S,
        (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p))) ≤
      N * (N ^ (-p) * (2 * (c : ℝ) ^ p + 4)) := by
    have hNp : 0 ≤ N ^ (-p) := Real.rpow_nonneg hN.le (-p)
    have hsum0 : 0 ≤ ∑ u ∈ S,
        (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-p)) := by
      apply Finset.sum_nonneg
      intro u _
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (abs_nonneg _) (-p)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail hNp) hN.le
  have hrhs : N * (N ^ (-p) * (2 * (c : ℝ) ^ p + 4)) ≤
      6 * N * ((c : ℝ) / N) ^ p := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcp1 : 1 ≤ (c : ℝ) ^ p := Real.one_le_rpow hc1 (by linarith)
    have hcp : 2 * (c : ℝ) ^ p + 4 ≤ 6 * (c : ℝ) ^ p := by linarith
    have hNp : N * N ^ (-p) = N ^ (1 - p) := by
      calc N * N ^ (-p) = N ^ (1 : ℝ) * N ^ (-p) := by rw [Real.rpow_one]
        _ = N ^ ((1 : ℝ) + -p) := (Real.rpow_add hN 1 (-p)).symm
        _ = N ^ (1 - p) := by ring_nf
    have hsub : N ^ (1 - p) = N / N ^ p := by
      rw [Real.rpow_sub hN 1 p, Real.rpow_one]
    have hdiv : ((c : ℝ) / N) ^ p = (c : ℝ) ^ p / N ^ p :=
      Real.div_rpow hcpos.le hN.le p
    calc N * (N ^ (-p) * (2 * (c : ℝ) ^ p + 4))
      _ = (N * N ^ (-p)) * (2 * (c : ℝ) ^ p + 4) := by ring
      _ = N ^ (1 - p) * (2 * (c : ℝ) ^ p + 4) := by rw [hNp]
      _ = (N / N ^ p) * (2 * (c : ℝ) ^ p + 4) := by rw [hsub]
      _ ≤ (N / N ^ p) * (6 * (c : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hcp (by positivity)
      _ = 6 * N * ((c : ℝ) ^ p / N ^ p) := by ring
      _ = 6 * N * ((c : ℝ) / N) ^ p := by rw [hdiv]
  rw [hfactor]
  linarith

/-! ## 7. The `u = A` case: residue-pair collapse -/

/-- Route step 5: `u = A` forces `c ∣ α₁ − α₂`, i.e. `α₁ ≡ α₂ (mod c)`
(printed p. 257). -/
theorem diFrequency_eq_int_imp_dvd {α₁ α₂ u : ℤ} {c : ℕ} (hc : 0 < c)
    (h : diFrequencyA α₁ α₂ c = (u : ℝ)) : (c : ℤ) ∣ α₁ - α₂ := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 : ((α₁ - α₂ : ℤ) : ℝ) = (u : ℝ) * (c : ℝ) := by
    unfold diFrequencyA at h
    rw [div_eq_iff hcR] at h
    exact h
  have h3 : (α₁ - α₂ : ℤ) = u * (c : ℤ) := by exact_mod_cast h2
  exact ⟨u, by linarith⟩

/-- Route step 5, arithmetic core: if `α₁ ≡ α₂ (mod M)` and `α_i δ_i ≡ 1 (mod M)`
for `i = 1, 2`, then `δ₁ ≡ δ₂ (mod M)`.

This is the content of the printed sentence — and consequently
`δ₁ ≡ δ₂ (mod c)`.  Here (2.16) supplies `α_i ≡ δ̄_i`, so `α_i δ_i ≡ 1`.  The paper
applies this with the modulus coming from (2.15)--(2.16); identifying that
modulus with `c` is a separate step that is not formalised here. -/
theorem diResiduePair_injective {M : ℕ} [NeZero M] {α₁ α₂ δ₁ δ₂ : ZMod M}
    (h₁ : α₁ * δ₁ = 1) (h₂ : α₂ * δ₂ = 1) (hα : α₁ = α₂) : δ₁ = δ₂ := by
  have h0 : α₁ * (δ₁ - δ₂) = 0 := by
    calc α₁ * (δ₁ - δ₂) = α₁ * δ₁ - α₁ * δ₂ := mul_sub _ _ _
      _ = 1 - α₂ * δ₂ := by rw [h₁, hα]
      _ = 0 := by rw [h₂, sub_self]
  have hsub : δ₁ - δ₂ = 0 := by
    calc δ₁ - δ₂ = (δ₁ * α₁) * (δ₁ - δ₂) := by rw [mul_comm δ₁ α₁, h₁, one_mul]
      _ = δ₁ * (α₁ * (δ₁ - δ₂)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  exact sub_eq_zero.mp hsub

/-! ## 8. The trivial estimate for `f̂(A)` -/

/-- Route step 5: the trivial estimate `f̂(A) ≪ N` of printed p. 257.

Here `η` is DI's cutoff, which printed p. 256 makes vanish outside
`(1/2, 3)`, so `η(t/N)` is supported in `[N/2, 3N]`; it is bounded by `1`, and
the phase is `e(B√t) = exp(2πi·B√t)`, which is what the integrand below
carries.  The explicit constant `5N/2` is the length of `[N/2, 3N]`. -/
theorem diTrivialEstimate_fhatA {N B : ℝ} (hN : 0 < N) (η : ℝ → ℝ)
    (hη : ∀ t, |η t| ≤ 1) :
    ‖∫ t in (N / 2)..(3 * N),
        (η (t / N) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * B * Real.sqrt t : ℝ) : ℂ))‖ ≤
      5 * N / 2 := by
  have hpt : ∀ t ∈ Set.uIoc (N / 2) (3 * N),
      ‖(η (t / N) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * B * Real.sqrt t : ℝ) : ℂ))‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hη (t / N)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs : |3 * N - N / 2| = 5 * N / 2 := by
    rw [show 3 * N - N / 2 = 5 * N / 2 by ring, abs_of_pos (by linarith)]
  linarith

/-! ## 9. Dyadic row sums of `gcd/|m₁ − m₂|` -/

/-- Route step 6: the harmonic row sum
`∑_{1 ≤ r ≤ R} gcd(r,c)/r ≤ τ(c)(1 + log R)`.

This inequality is **not printed**, and neither is the intermediate estimate it
is used for.  Printed p. 257 states only the combined
`≪ θ^{-1} c N^{1+ε} ‖b_N‖₂⁴`; the step
`∑_{m₁≠m₂} |b_{m₁}b_{m₂}| gcd(m₁−m₂,c)/|m₁−m₂| ≪ N^ε ‖b_N‖₂²` is this
module's own intermediate, reached together with `diShiftedRowSum_le` and
`diTwoSidedRowSum_le`. -/
theorem gcd_harmonic_row_sum_le {c R : ℕ} (hc : 1 ≤ c) :
    ∑ r ∈ Finset.Icc 1 R, (Nat.gcd r c : ℝ) / (r : ℝ) ≤
      (c.divisors.card : ℝ) * (1 + Real.log (R : ℝ)) := by
  classical
  have hstep1 : ∑ r ∈ Finset.Icc 1 R, (Nat.gcd r c : ℝ) / (r : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 R,
        (∑ d ∈ c.divisors, if d ∣ r then (d : ℝ) else 0) / (r : ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hmem : Nat.gcd r c ∈ c.divisors := Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_right r c, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun d : ℕ => if d ∣ r then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    have hdvd : Nat.gcd r c ∣ r := Nat.gcd_dvd_left r c
    simp only [hdvd, ↓reduceIte] at hsingle
    exact hsingle
  have hstep2 : ∑ r ∈ Finset.Icc 1 R,
        (∑ d ∈ c.divisors, if d ∣ r then (d : ℝ) else 0) / (r : ℝ) =
      ∑ d ∈ c.divisors, ∑ r ∈ Finset.Icc 1 R,
        (if d ∣ r then (d : ℝ) / (r : ℝ) else 0) := by
    have h1 : ∀ r : ℕ, (∑ d ∈ c.divisors, if d ∣ r then (d : ℝ) else 0) / (r : ℝ) =
        ∑ d ∈ c.divisors, (if d ∣ r then (d : ℝ) / (r : ℝ) else 0) := by
      intro r
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
  have hstep3 : ∀ d ∈ c.divisors,
        ∑ r ∈ Finset.Icc 1 R, (if d ∣ r then (d : ℝ) / (r : ℝ) else 0) ≤
          ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) := by
    intro d hd
    have hrew : ∑ r ∈ Finset.Icc 1 R, (if d ∣ r then (d : ℝ) / (r : ℝ) else 0) =
        ∑ r ∈ (Finset.Icc 1 R).filter (fun r : ℕ => d ∣ r), (d : ℝ) / (r : ℝ) := by
      rw [Finset.sum_filter]
    rw [hrew]
    have hinj : Set.InjOn (fun r : ℕ => r / d)
        ↑((Finset.Icc 1 R).filter (fun r : ℕ => d ∣ r)) := by
      intro r₁ hr₁ r₂ hr₂ h
      have h₁ : d ∣ r₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have h₂ : d ∣ r₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      have e₁ : d * (r₁ / d) = r₁ := Nat.mul_div_cancel' h₁
      have e₂ : d * (r₂ / d) = r₂ := Nat.mul_div_cancel' h₂
      change r₁ / d = r₂ / d at h
      calc r₁ = d * (r₁ / d) := e₁.symm
        _ = d * (r₂ / d) := by rw [h]
        _ = r₂ := e₂
    have hsub : ((Finset.Icc 1 R).filter (fun r : ℕ => d ∣ r)).image
        (fun r : ℕ => r / d) ⊆ Finset.Icc 1 R := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hr' := Finset.mem_filter.mp hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr'.1).1
      have hrR : r ≤ R := (Finset.mem_Icc.mp hr'.1).2
      have hdvd : d ∣ r := hr'.2
      have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
        rw [hd0] at hd
        have hc0 : c = 0 := Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hd).1
        omega
      have hdle : d ≤ r := Nat.le_of_dvd hr1 hdvd
      have hk1 : 1 ≤ r / d := by
        have : d * 1 ≤ r := by omega
        exact Nat.le_div_iff_mul_le hdpos |>.mpr (by omega)
      have hkR : r / d ≤ R := by
        have : r / d ≤ r := Nat.div_le_self r d
        omega
      exact Finset.mem_Icc.mpr ⟨hk1, hkR⟩
    have hbound : ∀ r ∈ (Finset.Icc 1 R).filter (fun r : ℕ => d ∣ r),
        (d : ℝ) / (r : ℝ) ≤ (1 : ℝ) / ((r / d : ℕ) : ℝ) := by
      intro r hr
      have hdvd : d ∣ r := (Finset.mem_filter.mp hr).2
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
        rw [hd0] at hdvd
        omega
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hqpos : 0 < r / d := by
        have hmulN : d * (r / d) = r := Nat.mul_div_cancel' hdvd
        by_contra h0
        have hq0 : r / d = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, mul_zero] at hmulN
        omega
      have hqR : (0 : ℝ) < ((r / d : ℕ) : ℝ) := by exact_mod_cast hqpos
      have hmul : (d : ℝ) * ((r / d : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have heq : (d : ℝ) / (r : ℝ) = 1 / ((r / d : ℕ) : ℝ) := by
        rw [div_eq_div_iff hrR.ne' hqR.ne']
        linarith [hmul]
      exact le_of_eq heq
    calc ∑ r ∈ (Finset.Icc 1 R).filter (fun r : ℕ => d ∣ r), (d : ℝ) / (r : ℝ)
      _ ≤ ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) := by
          apply Finset.sum_le_sum_of_injOn (fun r : ℕ => r / d) hinj hsub
          · intro r hr
            exact hbound r (Finset.mem_coe.mp hr)
          · intro k _ _
            positivity
  have hharm : ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (R : ℝ) := by
    have hq : (∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ)) = ((harmonic R : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      exact Finset.sum_congr rfl (fun k _ => one_div (k : ℝ))
    rw [hq]
    have h1 := harmonic_le_one_add_log R
    have h2 : ((harmonic R : ℚ) : ℝ) ≤ 1 + Real.log (R : ℝ) := by exact_mod_cast h1
    exact h2
  calc ∑ r ∈ Finset.Icc 1 R, (Nat.gcd r c : ℝ) / (r : ℝ)
    _ ≤ ∑ d ∈ c.divisors, ∑ r ∈ Finset.Icc 1 R,
          (if d ∣ r then (d : ℝ) / (r : ℝ) else 0) := by
        rw [← hstep2]; exact hstep1
    _ ≤ ∑ _d ∈ c.divisors, (1 + Real.log (R : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact (hstep3 d hd).trans hharm
    _ = (c.divisors.card : ℝ) * (1 + Real.log (R : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Route step 6, per-shift bound: for any shift `r`,
`∑_m ‖b_m‖ ‖b_{m+r}‖ ≤ (1/2)(∑ ‖b_m‖² + ∑ ‖b_{m+r}‖²)`.

Applied with `s` the dyadic index set, the second sum is the coefficient energy
of the **shifted** block `{N + r < n ≤ 2N + r}`, not of the original dyadic
block.  Reaching the module's intermediate
`∑_{m₁≠m₂} |b_{m₁}b_{m₂}| gcd(m₁−m₂,c)/|m₁−m₂| ≪ N^ε ‖b_N‖₂²` therefore needs
one further step, bounding `∑_r w(r) ∑_{m∈s} ‖b(m+r)‖²` by
`‖b‖₂² ∑_r w(r)` after summing over `r`; that step is not formalised here. -/
theorem diShiftedRowSum_le (s : Finset ℕ) (b : ℕ → ℂ) (r : ℕ) :
    ∑ m ∈ s, ‖b m‖ * ‖b (m + r)‖ ≤
      ((∑ m ∈ s, ‖b m‖ ^ 2) + (∑ m ∈ s, ‖b (m + r)‖ ^ 2)) / 2 := by
  have h : ∀ m ∈ s, ‖b m‖ * ‖b (m + r)‖ ≤
      (‖b m‖ ^ 2 + ‖b (m + r)‖ ^ 2) / 2 := by
    intro m _
    have hsq : 0 ≤ (‖b m‖ - ‖b (m + r)‖) ^ 2 := sq_nonneg _
    nlinarith
  calc ∑ m ∈ s, ‖b m‖ * ‖b (m + r)‖
    _ ≤ ∑ m ∈ s, (‖b m‖ ^ 2 + ‖b (m + r)‖ ^ 2) / 2 := Finset.sum_le_sum h
    _ = ((∑ m ∈ s, ‖b m‖ ^ 2) + (∑ m ∈ s, ‖b (m + r)‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- Route step 6, the weighted row-sum Cauchy--Schwarz step, for an **arbitrary**
injective reindexing `e : ℕ → ℕ` into `Finset.Icc 1 D`.

The natural application has `e m₂ = |m₁ − m₂|`, which is **not** injective on
`s.erase m₁` — the two indices `m₁ − r` and `m₁ + r` both map to `r`.  That is
why this lemma takes the injection as a hypothesis, and why the actual
application below (`diTwoSidedRowSum_le`) splits the row at `m₁` and applies
this lemma twice, once with `e m₂ = m₁ − m₂` on `{m₂ < m₁}` and once with
`e m₂ = m₂ − m₁` on `{m₂ > m₁}`, paying a factor `2`. -/
theorem diFixedRowSum_le (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (hw : ∀ r, 0 ≤ w r) {D : ℕ}
    (hinj : Set.InjOn e ↑s)
    (hpos : ∀ m ∈ s, 1 ≤ e m) (hD : ∀ m ∈ s, e m ≤ D) :
    ∑ m ∈ s, ‖b m‖ * w (e m) ≤
      Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := by
  classical
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun m : ℕ => ‖b m‖)
    (fun m : ℕ => w (e m))
  have hW : ∑ m ∈ s, w (e m) ^ 2 ≤ ∑ r ∈ Finset.Icc 1 D, w r ^ 2 := by
    apply Finset.sum_le_sum_of_injOn e hinj
    · intro r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Icc.mpr ⟨hpos m hm, hD m hm⟩
    · intro m _
      exact le_rfl
    · intro r _ _
      exact pow_nonneg (hw r) 2
  calc ∑ m ∈ s, ‖b m‖ * w (e m)
    _ ≤ Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2) * Real.sqrt (∑ m ∈ s, w (e m) ^ 2) := hcs
    _ ≤ Real.sqrt (∑ m ∈ s, ‖b m‖ ^ 2) * Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := by
        apply mul_le_mul
        · exact le_rfl
        · exact Real.sqrt_le_sqrt hW
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _

/-- Route step 6, the actual application: for a fixed `m₁`, the row sum over
`m₂ ≠ m₁` weighted by `w(|m₁ − m₂|)` is at most twice the Cauchy--Schwarz
bound of `diFixedRowSum_le`.

`(m₁ - m₂) + (m₂ - m₁)` is the natural-number absolute value `|m₁ − m₂|`. -/
theorem diTwoSidedRowSum_le (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r) (m₁ : ℕ) {D : ℕ}
    (hD : ∀ m₂ ∈ s.erase m₁, (m₁ - m₂) + (m₂ - m₁) ≤ D) :
    ∑ m₂ ∈ s.erase m₁, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      2 * Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := by
  classical
  let lo : Finset ℕ := (s.erase m₁).filter (fun m₂ : ℕ => m₂ < m₁)
  let hi : Finset ℕ := (s.erase m₁).filter (fun m₂ : ℕ => m₁ < m₂)
  have hsplit : ∑ m₂ ∈ s.erase m₁, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) =
      (∑ m₂ ∈ lo, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁))) +
        (∑ m₂ ∈ hi, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁))) := by
    have h := (Finset.sum_filter_add_sum_filter_not (s.erase m₁)
      (fun m₂ : ℕ => m₂ < m₁) (fun m₂ : ℕ => ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)))).symm
    have hfe : (s.erase m₁).filter (fun m₂ : ℕ => ¬ m₂ < m₁) = hi := by
      ext m₂
      constructor
      · intro hm₂
        have hm : m₂ ∈ s.erase m₁ := (Finset.mem_filter.mp hm₂).1
        have hnot : ¬ m₂ < m₁ := (Finset.mem_filter.mp hm₂).2
        have hne : m₂ ≠ m₁ := (Finset.mem_erase.mp hm).1
        exact Finset.mem_filter.mpr ⟨hm, by omega⟩
      · intro hm₂
        have hm₂' : m₂ ∈ (s.erase m₁).filter (fun m₂ : ℕ => m₁ < m₂) := hm₂
        have hm : m₂ ∈ s.erase m₁ := (Finset.mem_filter.mp hm₂').1
        have hgt : m₁ < m₂ := (Finset.mem_filter.mp hm₂').2
        exact Finset.mem_filter.mpr ⟨hm, by omega⟩
    rw [h, hfe]
  have hlo_id : ∀ m₂ ∈ lo, (m₁ - m₂) + (m₂ - m₁) = m₁ - m₂ := by
    intro m₂ hm₂
    have hlt : m₂ < m₁ := (Finset.mem_filter.mp hm₂).2
    rw [Nat.sub_eq_zero_of_le (by omega : m₂ ≤ m₁), add_zero]
  have hhi_id : ∀ m₂ ∈ hi, (m₁ - m₂) + (m₂ - m₁) = m₂ - m₁ := by
    intro m₂ hm₂
    have hgt : m₁ < m₂ := (Finset.mem_filter.mp hm₂).2
    rw [Nat.sub_eq_zero_of_le (by omega : m₁ ≤ m₂), zero_add]
  have hlo : ∑ m₂ ∈ lo, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      Real.sqrt (∑ m₂ ∈ lo, ‖b m₂‖ ^ 2) * Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := by
    have hcongr : ∑ m₂ ∈ lo, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) =
        ∑ m₂ ∈ lo, ‖b m₂‖ * w (m₁ - m₂) :=
      Finset.sum_congr rfl (fun m₂ hm₂ => by rw [hlo_id m₂ hm₂])
    rw [hcongr]
    have hinj : Set.InjOn (fun m₂ : ℕ => m₁ - m₂) ↑lo := by
      intro x hx y hy h
      have hxl : x < m₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyl : y < m₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      change m₁ - x = m₁ - y at h
      omega
    have hpos : ∀ m₂ ∈ lo, 1 ≤ m₁ - m₂ := by
      intro m₂ hm₂
      have hlt : m₂ < m₁ := (Finset.mem_filter.mp hm₂).2
      omega
    have hD' : ∀ m₂ ∈ lo, m₁ - m₂ ≤ D := by
      intro m₂ hm₂
      have hmem := (Finset.mem_filter.mp hm₂).1
      have h1 := hD m₂ hmem
      rwa [hlo_id m₂ hm₂] at h1
    exact diFixedRowSum_le lo b w (fun m₂ : ℕ => m₁ - m₂) hw hinj hpos hD'
  have hhi : ∑ m₂ ∈ hi, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      Real.sqrt (∑ m₂ ∈ hi, ‖b m₂‖ ^ 2) * Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := by
    have hcongr : ∑ m₂ ∈ hi, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) =
        ∑ m₂ ∈ hi, ‖b m₂‖ * w (m₂ - m₁) :=
      Finset.sum_congr rfl (fun m₂ hm₂ => by rw [hhi_id m₂ hm₂])
    rw [hcongr]
    have hinj : Set.InjOn (fun m₂ : ℕ => m₂ - m₁) ↑hi := by
      intro x hx y hy h
      have hxg : m₁ < x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyg : m₁ < y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      change x - m₁ = y - m₁ at h
      omega
    have hpos : ∀ m₂ ∈ hi, 1 ≤ m₂ - m₁ := by
      intro m₂ hm₂
      have hgt : m₁ < m₂ := (Finset.mem_filter.mp hm₂).2
      omega
    have hD' : ∀ m₂ ∈ hi, m₂ - m₁ ≤ D := by
      intro m₂ hm₂
      have hmem := (Finset.mem_filter.mp hm₂).1
      have h1 := hD m₂ hmem
      rwa [hhi_id m₂ hm₂] at h1
    exact diFixedRowSum_le hi b w (fun m₂ : ℕ => m₂ - m₁) hw hinj hpos hD'
  have hElo : ∑ m₂ ∈ lo, ‖b m₂‖ ^ 2 ≤ ∑ m₂ ∈ s, ‖b m₂‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m₂ hm₂
      have hm₂' : m₂ ∈ (s.erase m₁).filter (fun m₂ : ℕ => m₂ < m₁) := hm₂
      exact Finset.erase_subset m₁ s (Finset.mem_filter.mp hm₂').1
    · intro m₂ _ _
      exact sq_nonneg _
  have hEhi : ∑ m₂ ∈ hi, ‖b m₂‖ ^ 2 ≤ ∑ m₂ ∈ s, ‖b m₂‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m₂ hm₂
      have hm₂' : m₂ ∈ (s.erase m₁).filter (fun m₂ : ℕ => m₁ < m₂) := hm₂
      exact Finset.erase_subset m₁ s (Finset.mem_filter.mp hm₂').1
    · intro m₂ _ _
      exact sq_nonneg _
  have hsq : Real.sqrt (∑ m₂ ∈ lo, ‖b m₂‖ ^ 2) ≤ Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) :=
    Real.sqrt_le_sqrt hElo
  have hsq' : Real.sqrt (∑ m₂ ∈ hi, ‖b m₂‖ ^ 2) ≤ Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) :=
    Real.sqrt_le_sqrt hEhi
  have hW0 : 0 ≤ Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) := Real.sqrt_nonneg _
  have h1 : ∑ m₂ ∈ lo, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) * Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) :=
    hlo.trans (mul_le_mul_of_nonneg_right hsq hW0)
  have h2 : ∑ m₂ ∈ hi, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) * Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) :=
    hhi.trans (mul_le_mul_of_nonneg_right hsq' hW0)
  linarith

/-! ## 10. The `ε` budget after taking the square root -/

/-- Route step 6: the `ε` budget.  Printed p. 257 ends with
`|B_a(θ;c,N)|² ≪ θ^{-1} c N^{1+ε} ‖b_N‖₂⁴`; taking the square root gives
(1.27).  The exponent `1 + ε` on `N` in the squared estimate corresponds to
`1/2 + ε/2` in (1.27), so the `ε` of (1.27) is the `2ε` of the squared
estimate. -/
theorem diEpsilonBudget {B C θ c N E ε : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (hc : 0 < c) (hN : 0 < N) (hE : 0 ≤ E)
    (h : B ^ 2 ≤ C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε) * E ^ 2) :
    B ≤ Real.sqrt C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) * E := by
  have hB : B ≤ |B| := le_abs_self B
  have habs : |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
  have hsq : Real.sqrt (B ^ 2) ≤
      Real.sqrt (C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε) * E ^ 2) :=
    Real.sqrt_le_sqrt h
  have hθN : 0 ≤ θ ^ (-(1 : ℝ)) := Real.rpow_nonneg hθ.le _
  have hNE : 0 ≤ N ^ ((1 : ℝ) + 2 * ε) := Real.rpow_nonneg hN.le _
  have hrhs : Real.sqrt (C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε) * E ^ 2) =
      Real.sqrt C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) * E := by
    have hE2 : Real.sqrt (E ^ 2) = E := Real.sqrt_sq hE
    have h1 : Real.sqrt (C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε) * E ^ 2) =
        Real.sqrt (C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε)) * Real.sqrt (E ^ 2) := by
      rw [Real.sqrt_mul (by positivity)]
    have h2 : Real.sqrt (C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε)) =
        Real.sqrt (C * θ ^ (-(1 : ℝ)) * c) * Real.sqrt (N ^ ((1 : ℝ) + 2 * ε)) := by
      rw [Real.sqrt_mul (by positivity)]
    have h3 : Real.sqrt (C * θ ^ (-(1 : ℝ)) * c) =
        Real.sqrt (C * θ ^ (-(1 : ℝ))) * Real.sqrt c := by
      rw [Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt (C * θ ^ (-(1 : ℝ))) = Real.sqrt C * Real.sqrt (θ ^ (-(1 : ℝ))) := by
      rw [Real.sqrt_mul hC (θ ^ (-(1 : ℝ)))]
    have h5 : Real.sqrt (θ ^ (-(1 : ℝ))) = θ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hθ.le]
      ring_nf
    have h6 : Real.sqrt (N ^ ((1 : ℝ) + 2 * ε)) = N ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      ring_nf
    rw [h1, h2, h3, h4, h5, h6, hE2]
  linarith

/-! ## 11. Open obligations

None of the following is proved in this file, and none of them is assumed in
any theorem above.  They are stated as `Prop`s so that a later module can
discharge them and then assemble (1.27).

Both obligations are written with the paper's `e(x) = exp(2πi x)` convention,
and both assume `supp η ⊆ [diCutoffSupportLo, diCutoffSupportHi] = [1/2, 3]`,
the `N`-**independent** interval of printed p. 256 (the support is not required
to be exactly that interval), together with `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`,
i.e. `η` is `C^∞` (this is what the scoped notation `∞` unfolds to; the notation
is not opened here because it would make `ω` a token).  The order must not be a
bare `⊤`: in `ContDiff`, `⊤ : WithTop ℕ∞` is `ω` (analytic), and an analytic `η`
vanishing outside `[1/2, 3]` is identically zero, which would make both
obligations vacuous.  The integrand is `η(t/N)`, whose support is then
contained in `[N/2, 3N]`. -/

/-- **Open obligation O1** (printed pp. 256--257): Poisson summation for the
smooth cutoff, in the exact convention of the paper,

`∑_n f(n) = ∑_u f̂(u)`, `f̂(u) = ∫ η(t/N) e((A − u)t + B√t) dt`,
`f(n) = η(n/N) e(An + B√n)`.

The summability hypotheses are made explicit because the two `tsum`s are over
all of `ℤ` while `f` is supported on `n ≥ 0`. -/
def diPoissonSummationObligation : Prop :=
  ∀ (N A B : ℝ) (η : ℝ → ℝ),
    0 < N →
    (∀ t, |η t| ≤ 1) →
    (∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η →
    Summable (fun n : ℤ => (η ((n : ℝ) / N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((A * (n : ℝ) + B * Real.sqrt (n : ℝ) : ℝ) : ℂ))) →
    Summable (fun u : ℤ => ∫ t : ℝ, (η (t / N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((A - (u : ℝ)) * t + B * Real.sqrt t : ℝ) : ℂ))) →
    (∑' n : ℤ, (η ((n : ℝ) / N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((A * (n : ℝ) + B * Real.sqrt (n : ℝ) : ℝ) : ℂ))) =
      ∑' u : ℤ, ∫ t : ℝ, (η (t / N) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((A - (u : ℝ)) * t + B * Real.sqrt t : ℝ) : ℂ))

/-- **Open obligation O2** (printed p. 257): the repeated integration-by-parts
bound `f̂(u) ≪ N(|A − u|N)^{-p}` for `u ≠ A`.

Here `ω` is the shifted frequency `A − u`; `1/c ≤ |ω|` is what
`abs_sub_ge_inv_of_lattice` proves, while `|B| ≤ 2θ(√2 − 1)√N/c` is a
**hypothesis** consumed by `diB_derivative_le_paper`, not a conclusion of this
module — it comes from `|√m₁ − √m₂| ≤ (√2 − 1)√N` for `N < m₁, m₂ ≤ 2N`, which
is not formalised here.  The positivity of the phase derivative on the whole
support `t ≥ N/2` is `diPhaseDerivative_lower_bound`.

**Why `θ < (2 + √2)/2` and not the printed `θ < 2`.**  The printed line uses
`√t > √N`, so its phase-derivative margin is `1 − (√2 − 1)θ`, positive for
every `θ < 2`.  On the whole support `t ≥ N/2` the margin is
`1 − (2 − √2)θ` (`diFullSupportMargin_pos`), which is positive only for
`θ < (2 + √2)/2 ≈ 1.707`.  Since the integral below runs over the whole
support, the whole-support threshold is the one that is actually needed.

**Why the constant is `∃ K`, uniform in `N, ω, B, c`.**  The printed `≪`
constant absorbs the `p` derivatives of the fixed cutoff `η`.  Making it
explicit as `K` — chosen after `p`, `θ` and `η` but **before** `N`, `ω`, `B`
and `c` — keeps the obligation faithful without asserting an unjustified
constant `1`. -/
def diIntegrationByPartsObligation : Prop :=
  ∀ (p : ℕ) (θ : ℝ) (η : ℝ → ℝ),
    2 ≤ p → 0 < θ → θ < (2 + Real.sqrt 2) / 2 →
    (∀ t, |η t| ≤ 1) →
    (∀ t, η t ≠ 0 → diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi) →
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

/-- The **full unit-group** Ramanujan bound.  This is **not** the printed
zero-frequency line of p. 257 and does **not** discharge it.

The unnormalized bound is available upstream as
`RamanujanGcdBound.toolkit_ramanujanSum_norm_le_gcd`
(`‖ramanujanSum D k‖ ≤ gcd(|k|, D)`), where `ramanujanSum D k` is the complete
sum over `(ZMod D)ˣ`.

Printed p. 257 needs instead the **partial** sum over the solution set of
(2.15)--(2.16), namely
`|∑_{δ₁} e((m₁ − m₂)δ₁/c)| = |S_aa(0, m₁ − m₂; c)| ≦ (m₁ − m₂, c)`.  That set is
generally a **proper subset** of `(ZMod c)ˣ`, so the statement below does not
imply it.  Concrete witness: take `q = 12`, `w = 4`, `u = 1`, `γ = 1`.  Then
`qOverW = 3`, `modulusOne = γ·qOverW = 3`, `gcdWQ = gcd(4, 3) = 1` and
`modulusC = γq/gcdWQ = 12`; `δ₁ = 2` satisfies `Nat.Coprime 2 3`,
`IsCoprime (1 + 1·2) 4` and the congruence of (2.15) modulo `gcdWQ = 1`, so
`2 ∈ deltaSet`, yet `Nat.gcd 2 12 = 2 ≠ 1`.  The printed zero-frequency line
therefore remains an **open** obligation of this module.  It is described here
rather than stated as a `Prop` because its exact formalisation, including the
sign of `m₁ − m₂` and the prefactor of (2.14), still needs its own audit against
printed p. 257. -/
def diUnitGroupRamanujanGcdObligation : Prop :=
  ∀ (c : ℕ) [NeZero c] (k : ℤ),
    ‖ramanujanSum c k‖ ≤ (Nat.gcd k.natAbs c : ℝ)

/-- The full unit-group Ramanujan bound holds: it is exactly the upstream von
Sterneck bound.  This discharges `diUnitGroupRamanujanGcdObligation` only; see
that declaration for why it does **not** discharge the printed p. 257
zero-frequency line. -/
theorem diUnitGroupRamanujanGcdObligation_holds :
    diUnitGroupRamanujanGcdObligation :=
  fun c _ k => RamanujanGcdBound.toolkit_ramanujanSum_norm_le_gcd c k

end DIProposition3Oscillatory
end GoldbachCircleToolkit
