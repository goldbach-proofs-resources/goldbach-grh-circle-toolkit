import GoldbachCircleToolkit.DICuspKloostermanKit
import Mathlib

/-!
# Deshouillers--Iwaniec Proposition 3, inequality (1.27) for `N^{1−ε} ≤ c < N`

Printed page 256 of Deshouillers--Iwaniec, Invent. Math. 70 (1982), splits the
proof of (1.27) according to the size of the Kloosterman modulus `c`:

> Now we proceed to prove (1.27) for c ≦ N^{1−ε}, the remaining range
> N^{1−ε} < c ≦ N being covered by (1.26).

This module formalises that second sentence: it derives the printed (1.27)
bound

  |B_a(θ,c,N)| ≪_ε θ^{−1/2} c^{1/2} N^{1/2+ε} ‖b_N‖₂²

in the range `N^{1−ε} ≤ c < N` from the already-proved printed (1.26)
estimate

  |B_a(θ,c,N)| ≪ (c + N + √(θ c N)) ‖b_N‖₂²,

which `DICuspKloostermanKit.exists_norm_cuspProposition3BPaper_le` supplies with
an absolute implied constant for the canonical finite cusp model
`cuspProposition3BPaper`.  The endpoint convention is recorded below: this
range is a superset of the printed remaining range `N^{1−ε} < c < N`, because
Proposition 3 itself assumes `c < N`.

The transfer is an elementary comparison.  In the range `c < N` and `θ < 2`,

  c + N + √(θ c N) ≤ N + N + √(2 N²) = (2 + √2) N,

while `c ≥ N^{1−ε}`, `θ < 2` and `N ≥ 1` give

  N ≤ √2 · θ^{−1/2} · √c · N^{1/2+ε}.

Combining the two inequalities yields (1.27) with an implied constant that is
**absolute**: it does not depend on `ε`, on the cusp parameters, or on `N`, `θ`
and `b`.  This is stronger than the printed `≪_ε`, which only requires the
constant to depend on `ε`.

Three points of faithfulness are recorded explicitly:

* The lower bound `1 ≤ N` used in the comparison is not an extra hypothesis:
  `P.modulusC ≥ 1` by `modulusC_pos`, so the range condition `c < N` already
  forces `N > 1`.
* No hypothesis `1 ≤ c` is needed, so the statement is slightly stronger than
  the corresponding half of `DIProposition3OscillatoryKit.proposition3Estimate127`,
  which carries that hypothesis.
* The upper endpoint is the one printed in Proposition 3 itself.  Printed page
  229 states that the last inequality holds provided `θ < 2` and `c < N`, so the
  strict endpoint `c < N` used here is the printed hypothesis of (1.27); the
  informal split quoted above from printed page 256 writes `c ≦ N` there.  At
  the lower endpoint this module uses `N^{1−ε} ≤ c`, which is slightly stronger
  than the printed `N^{1−ε} < c`.
-/

public section

namespace GoldbachCircleToolkit

open DICuspKloosterman DIProposition3 DIHybridLargeSieve

/-! ## The absolute constant supplied by (1.26) -/

/-- The absolute constant in the printed estimate (1.26), extracted from the
existential statement proved upstream in `DICuspKloostermanKit`. -/
noncomputable def estimate126Constant : ℝ :=
  Classical.choose exists_norm_cuspProposition3BPaper_le

theorem estimate126Constant_nonneg : 0 ≤ estimate126Constant :=
  (Classical.choose_spec exists_norm_cuspProposition3BPaper_le).1

/-- The printed estimate (1.26) with the extracted absolute constant. -/
theorem norm_cuspProposition3BPaper_le_estimate126
    (P : CuspParameters) {N θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) (b : ℕ → ℂ) :
    ‖cuspProposition3BPaper P N θ b‖ ≤
      estimate126Constant *
        ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
        dyadicCoefficientEnergy N b :=
  (Classical.choose_spec exists_norm_cuspProposition3BPaper_le).2 P hN hθ b

/-! ## The explicit constant used for the range transfer -/

/-- The absolute constant in the range transfer from (1.26) to (1.27).  The
additive `1` only turns the nonnegative upstream constant into a positive one,
as required by the existential shape of the printed `≪`; it does not change the
estimate. -/
noncomputable def estimate127RangeConstant : ℝ :=
  estimate126Constant * (2 + Real.sqrt 2) * Real.sqrt 2 + 1

theorem estimate127RangeConstant_pos : 0 < estimate127RangeConstant := by
  unfold estimate127RangeConstant
  have h1 : 0 ≤ estimate126Constant * (2 + Real.sqrt 2) * Real.sqrt 2 := by
    have hC := estimate126Constant_nonneg
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    positivity
  linarith

/-! ## The two elementary comparisons -/

/-- In the range `c < N` and `θ < 2` the printed (1.26) bracket is at most
`(2 + √2) N`. -/
theorem estimate126_bracket_le {c N θ : ℝ} (hcpos : 0 < c)
    (hθ2 : θ < 2) (hhi : c < N) :
    c + N + Real.sqrt (θ * c * N) ≤ (2 + Real.sqrt 2) * N := by
  have hNpos : 0 < N := lt_of_le_of_lt hcpos.le hhi
  have hprod : θ * c * N ≤ 2 * N ^ 2 := by
    have h1 : θ * c ≤ 2 * c := mul_le_mul_of_nonneg_right hθ2.le hcpos.le
    have h2 : 2 * c ≤ 2 * N := by linarith
    calc
      θ * c * N ≤ 2 * c * N := mul_le_mul_of_nonneg_right h1 hNpos.le
      _ ≤ 2 * N * N := mul_le_mul_of_nonneg_right h2 hNpos.le
      _ = 2 * N ^ 2 := by ring
  have hsq0 : Real.sqrt (θ * c * N) ≤ Real.sqrt (2 * N ^ 2) := Real.sqrt_le_sqrt hprod
  have hsq1 : Real.sqrt (2 * N ^ 2) = Real.sqrt 2 * N := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hNpos.le]
  have hsplit : (2 + Real.sqrt 2) * N = 2 * N + Real.sqrt 2 * N := by ring
  linarith

/-- In the range `N^{1−ε} ≤ c`, `θ < 2` and `N ≥ 1` the printed (1.27) bracket
dominates `N`. -/
theorem one_le_estimate127_bracket {c N θ ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε)
    (hθ0 : 0 < θ) (hθ2 : θ < 2) (hlo : N ^ ((1 : ℝ) - ε) ≤ c) :
    N ≤ Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hrpow : θ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt θ := by
    calc
      θ ^ (-(1 / 2 : ℝ)) = (θ ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hθ0.le (1 / 2 : ℝ)
      _ = 1 / θ ^ (1 / 2 : ℝ) := (one_div _).symm
      _ = 1 / Real.sqrt θ := by rw [Real.sqrt_eq_rpow]
  have hsqrtθ : Real.sqrt θ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hθ2.le
  have hθinv : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt θ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hθ0) hsqrtθ
  have hθfactor : 1 ≤ Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ)) := by
    rw [hrpow]
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : Real.sqrt 2 * (1 / Real.sqrt 2) ≤ Real.sqrt 2 * (1 / Real.sqrt θ) :=
      mul_le_mul_of_nonneg_left hθinv (Real.sqrt_nonneg 2)
    have heq : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
      field_simp [h2pos.ne']
    linarith
  have hcsqrt : N ^ ((1 - ε) / 2) ≤ Real.sqrt c := by
    have h1 : Real.sqrt (N ^ ((1 : ℝ) - ε)) ≤ Real.sqrt c := Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le] at h1
    have hexp : (1 - ε) * (1 / 2 : ℝ) = (1 - ε) / 2 := by ring
    rwa [hexp] at h1
  have hNpow : N ≤ N ^ ((1 : ℝ) + ε / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_le hN (by linarith : (1 : ℝ) ≤ 1 + ε / 2)
    simpa using h
  have hexp : ((1 - ε) / 2 : ℝ) + ((1 / 2 : ℝ) + ε) = 1 + ε / 2 := by ring
  have hcomb : N ^ ((1 - ε) / 2) * N ^ ((1 / 2 : ℝ) + ε) = N ^ ((1 : ℝ) + ε / 2) := by
    rw [← Real.rpow_add hNpos, hexp]
  calc
    N ≤ N ^ ((1 : ℝ) + ε / 2) := hNpow
    _ = N ^ ((1 - ε) / 2) * N ^ ((1 / 2 : ℝ) + ε) := hcomb.symm
    _ ≤ Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) :=
      mul_le_mul_of_nonneg_right hcsqrt (Real.rpow_nonneg hNpos.le _)
    _ = 1 * (Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε)) := by ring
    _ ≤ (Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ))) * (Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_right hθfactor
        (mul_nonneg (Real.sqrt_nonneg c) (Real.rpow_nonneg hNpos.le _))
    _ = Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) := by
      ring

/-! ## The range transfer -/

/-- The printed estimate (1.27) in the range `N^{1−ε} ≤ c < N`, obtained from
the printed (1.26).  This is the second sentence of printed page 256.

The constant `estimate127RangeConstant` is absolute: it depends neither on `ε`
nor on the cusp parameters, `N`, `θ` or `b`. -/
theorem norm_cuspProposition3BPaper_le_estimate127_upperRange
    (P : CuspParameters) {N θ ε : ℝ} (b : ℕ → ℂ)
    (hε : 0 < ε) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hlo : N ^ ((1 : ℝ) - ε) ≤ (P.modulusC : ℝ))
    (hhi : (P.modulusC : ℝ) < N) :
    ‖cuspProposition3BPaper P N θ b‖ ≤
      estimate127RangeConstant * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
        N ^ ((1 / 2 : ℝ) + ε) *
        dyadicCoefficientEnergy N b := by
  have hc1 : (1 : ℝ) ≤ (P.modulusC : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt P.modulusC_pos
  have hcpos : 0 < (P.modulusC : ℝ) := lt_of_lt_of_le zero_lt_one hc1
  have hN : 1 ≤ N := by linarith
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hE : 0 ≤ dyadicCoefficientEnergy N b := dyadicCoefficientEnergy_nonneg N b
  have h126 := norm_cuspProposition3BPaper_le_estimate126 P hNpos hθ0 b
  have hA := estimate126_bracket_le hcpos hθ2 hhi
  have hB := one_le_estimate127_bracket hN hε hθ0 hθ2 hlo
  have hCnn : 0 ≤ estimate126Constant * (2 + Real.sqrt 2) := by
    have hC := estimate126Constant_nonneg
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    positivity
  have hK : estimate126Constant * (2 + Real.sqrt 2) * Real.sqrt 2 ≤
      estimate127RangeConstant := by
    unfold estimate127RangeConstant
    linarith
  have hbracket : 0 ≤ θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
      N ^ ((1 / 2 : ℝ) + ε) * dyadicCoefficientEnergy N b := by
    have h1 : 0 ≤ θ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hθ0.le _
    have h2 : 0 ≤ Real.sqrt (P.modulusC : ℝ) := Real.sqrt_nonneg _
    have h3 : 0 ≤ N ^ ((1 / 2 : ℝ) + ε) := Real.rpow_nonneg hNpos.le _
    positivity
  calc
    ‖cuspProposition3BPaper P N θ b‖ ≤
        estimate126Constant *
          ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
          dyadicCoefficientEnergy N b := h126
    _ ≤ estimate126Constant * ((2 + Real.sqrt 2) * N) *
          dyadicCoefficientEnergy N b := by
        have hmono : estimate126Constant *
            ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) ≤
            estimate126Constant * ((2 + Real.sqrt 2) * N) :=
          mul_le_mul_of_nonneg_left hA estimate126Constant_nonneg
        exact mul_le_mul_of_nonneg_right hmono hE
    _ = (estimate126Constant * (2 + Real.sqrt 2)) * N *
          dyadicCoefficientEnergy N b := by ring
    _ ≤ (estimate126Constant * (2 + Real.sqrt 2)) *
          (Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε)) *
          dyadicCoefficientEnergy N b := by
        have hmono : (estimate126Constant * (2 + Real.sqrt 2)) * N ≤
            (estimate126Constant * (2 + Real.sqrt 2)) *
              (Real.sqrt 2 * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
                N ^ ((1 / 2 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left hB hCnn
        exact mul_le_mul_of_nonneg_right hmono hE
    _ = (estimate126Constant * (2 + Real.sqrt 2) * Real.sqrt 2) *
          θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
          N ^ ((1 / 2 : ℝ) + ε) * dyadicCoefficientEnergy N b := by ring
    _ = (estimate126Constant * (2 + Real.sqrt 2) * Real.sqrt 2) *
          (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * dyadicCoefficientEnergy N b) := by ring
    _ ≤ estimate127RangeConstant *
          (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * dyadicCoefficientEnergy N b) :=
        mul_le_mul_of_nonneg_right hK hbracket
    _ = estimate127RangeConstant * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
          N ^ ((1 / 2 : ℝ) + ε) * dyadicCoefficientEnergy N b := by ring

/-! ## The existential form matching printed (1.27) -/

/-- The printed estimate (1.27) restricted to the complementary range
`N^{1−ε} ≤ c < N`, in the existential shape used by
`DIProposition3OscillatoryKit.proposition3Estimate127`.

The implied constant is absolute, so in particular it is admissible for the
printed `≪_ε` reading. -/
def proposition3Estimate127UpperRange : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ),
        0 < θ → θ < 2 →
        N ^ ((1 : ℝ) - ε) ≤ (P.modulusC : ℝ) → (P.modulusC : ℝ) < N →
        ‖cuspProposition3BPaper P N θ b‖ ≤
          C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) *
            dyadicCoefficientEnergy N b

theorem proposition3Estimate127UpperRange_holds : proposition3Estimate127UpperRange := by
  intro ε hε
  refine ⟨estimate127RangeConstant, estimate127RangeConstant_pos, ?_⟩
  intro P N θ b hθ0 hθ2 hlo hhi
  exact norm_cuspProposition3BPaper_le_estimate127_upperRange P b hε hθ0 hθ2 hlo hhi

/-- The same range transfer written with the unfolded printed form
`proposition3B`, so that it can be compared directly with
`DIProposition3OscillatoryKit.proposition3Estimate127`. -/
theorem proposition3B_le_estimate127_upperRange
    (P : CuspParameters) {N θ ε : ℝ} (b : ℕ → ℂ)
    (hε : 0 < ε) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hlo : N ^ ((1 : ℝ) - ε) ≤ (P.modulusC : ℝ))
    (hhi : (P.modulusC : ℝ) < N) :
    ‖proposition3B N θ (P.modulusC : ℝ) b
        (cuspKloostermanSum P P.paperSelector)‖ ≤
      estimate127RangeConstant * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
        N ^ ((1 / 2 : ℝ) + ε) *
        proposition3CoefficientEnergy N b :=
  norm_cuspProposition3BPaper_le_estimate127_upperRange P b hε hθ0 hθ2 hlo hhi

end GoldbachCircleToolkit
