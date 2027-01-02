import GoldbachCircleToolkit.DIProposition3RangeKit
import GoldbachCircleToolkit.DIProposition3CauchySchwarzKit
import GoldbachCircleToolkit.DIPoissonSummationKit
import GoldbachCircleToolkit.DIIntegrationByPartsKit
import GoldbachCircleToolkit.DIProposition3DualIntegralKit
import GoldbachCircleToolkit.DIZeroFrequencyEpsKit
import GoldbachCircleToolkit.DIProposition3RowSumEpsilonKit
import Mathlib

set_option maxHeartbeats 1000000

/-!
# Complete proof of Deshouillers--Iwaniec Proposition 3, estimate (1.27)

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288, Proposition 3, estimate (1.27), printed p. 229.

This module discharges `DIProposition3Oscillatory.proposition3Estimate127` unconditionally
in pure Mathlib (strictly standard axioms), covering the full printed parameter range
`0 < θ < 2`, `1 ≤ c < N`, for every `ε > 0` with an implied constant depending only on `ε`.

## Assembly architecture

The proof fuses the verified component shards in `GoldbachCircleToolkit`:

1. **Upper modulus range `N^{1 - ε} ≤ c < N`**: handled directly by
   `DIProposition3RangeKit.proposition3B_le_estimate127_upperRange` (derived from (1.26) in
   `DICuspKloostermanKit.exists_norm_cuspProposition3BPaper_le`).
2. **Lower modulus range `1 ≤ c < N^{1 - ε}`**:
   * Swap the outer and inner variables of `proposition3B` (`m` outside, `n` inside) and apply
     `DIProposition3CauchySchwarz.proposition3B_norm_sq_le_cutoff_row_energy_Icc` with a
     nonnegative smooth `ContDiffBump` cutoff `paperEta` equal to `1` on `[1, 2]` and
     supported inside `[9/10, 3]`.
   * Absorb the `m`-part of `DICuspKloosterman.prefactor` by unit modulus and the `n`-part
     into the coefficients, then expand the squared `n`-sum and move the finite `m`-sum inside.
   * Apply Poisson summation (`DIPoissonSummationKit.diPoissonSummationObligation_holds`) to
     each inner `m`-sum with frequencies `A = (α(δ₁) - α(δ₂))/c` and `B = 2(√n₁ - √n₂)θ/c`.
   * For `u ≠ A`, apply `DIIntegrationByPartsKit.diIbp_whole_line_bound` at the **fixed**
     parameter `θ₀ = 2` on `a = 9/10`: because `2(√2 - 1) < √(9/10)`, this produces a
     single IBP constant `K_p` depending only on `p = ⌈3/ε⌉ + 2` (hence only on `ε`),
     uniform across all `0 < θ < 2`.  Summing over `u ≠ A` via `sum_abs_sub_rpow_le` gives
     both summability and the tail bound `O_ε(θ⁻¹ c N^{1 + 2ε} ‖b_N‖₂²)`.
   * For `u = A`, injectivity of `P.paperSelector.alpha` (`paperSelector_alpha_injOn`) and
     `α < c` (`alpha_lt_modulusC`) force `δ₁ = δ₂` and `u = A = 0`.
     - Diagonal `n₁ = n₂`: controlled by `deltaSet_card_le` and
       `DIProposition3DualIntegral.diDual_trivial_bound`.
     - Off-diagonal `n₁ ≠ n₂`: summing over `δ` first yields the zero-frequency cusp
       Kloosterman sum `S_aa(0, |n₁ - n₂|; c)`, bounded by
       `DIZeroFrequencyEps.norm_cuspKloostermanSum_zero_le_eps_of_le`; the dual integral is
       bounded by `DIProposition3DualIntegral.diDual_whole_line_bound` and `diDual_inv_freq_le`;
       summing over `n₁ ≠ n₂` uses `DIProposition3RowSumEpsilon.dyadic_row_sum_le_rpow`.
   * Combine the three pieces and take square roots via
     `DIProposition3Oscillatory.diEpsilonBudget`.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIProposition3Estimate127

open DICuspKloosterman DIProposition3 DIHybridLargeSieve DIProposition3Oscillatory
open DIProposition3DualIntegral DIZeroFrequency DIZeroFrequencyEps

/-! ## Section 1: Fixed nonnegative smooth cutoff on `[9/10, 3]` -/

private noncomputable def paperBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 3 / 5, by norm_num, by norm_num⟩

private noncomputable def paperEta : ℝ → ℝ := paperBump

private lemma paperEta_nonneg (t : ℝ) : 0 ≤ paperEta t :=
  paperBump.nonneg

private lemma paperEta_abs_le_one (t : ℝ) : |paperEta t| ≤ 1 := by
  rw [abs_of_nonneg (paperEta_nonneg t)]
  exact paperBump.le_one

private lemma paperEta_one_of_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : paperEta t = 1 := by
  have hx : t ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith
  exact paperBump.one_of_mem_closedBall hx

private lemma paperEta_supp_paper {t : ℝ} (ht : paperEta t ≠ 0) :
    diPaperSupportLo ≤ t ∧ t ≤ diCutoffSupportHi := by
  have hs : Function.support paperBump = Metric.ball (3 / 2 : ℝ) (3 / 5) :=
    paperBump.support_eq
  have hmem : t ∈ Metric.ball (3 / 2 : ℝ) (3 / 5) := by
    rw [← hs]
    exact ht
  rw [Metric.mem_ball, Real.dist_eq] at hmem
  have hlt := abs_lt.mp hmem
  have hlo : diPaperSupportLo = (9 / 10 : ℝ) := rfl
  have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
  rw [hlo, hhi]
  constructor <;> linarith

private lemma paperEta_supp {t : ℝ} (ht : paperEta t ≠ 0) :
    diCutoffSupportLo ≤ t ∧ t ≤ diCutoffSupportHi := by
  obtain ⟨h1, h2⟩ := paperEta_supp_paper ht
  have hlo1 : diCutoffSupportLo = (1 / 2 : ℝ) := rfl
  have hlo2 : diPaperSupportLo = (9 / 10 : ℝ) := rfl
  rw [hlo1]
  rw [hlo2] at h1
  exact ⟨by linarith, h2⟩

private lemma paperEta_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) paperEta :=
  paperBump.contDiff (n := (⊤ : ℕ∞))

/-! ## Section 2: Elementary phase and dyadic helpers -/

private lemma phase_eq_exp (x : ℝ) :
    phase x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

private lemma star_phase (x : ℝ) : star (phase x) = phase (-x) := by
  unfold phase
  change starRingEnd ℂ (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma diOscillatoryPhase_comm (θ c : ℝ) (m n : ℕ) :
    diOscillatoryPhase θ c m n = diOscillatoryPhase θ c n m := by
  unfold diOscillatoryPhase
  rw [mul_comm (m : ℝ) (n : ℝ)]

private lemma diOscillatoryPhase_eq_phase (θ c : ℝ) (m n : ℕ) :
    diOscillatoryPhase θ c m n =
      phase (2 * θ * Real.sqrt (n : ℝ) / c * Real.sqrt (m : ℝ)) := by
  unfold diOscillatoryPhase phase
  rw [Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1
  push_cast
  ring

private lemma prefactor_split (P : CuspParameters) (m n : ℕ) :
    prefactor P m n =
      phase ((m : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ)) *
        phase (-(n : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ)) := by
  unfold prefactor
  rw [← phase_add]
  congr 1
  ring

private lemma dyadicIndices_card_le {N : ℝ} (hN : 0 < N) :
    ((dyadicIndices N).card : ℝ) ≤ 2 * N := by
  have h := dyadicMultiplesCard_le N hN (d := 1) one_pos
  have hfilt : (dyadicIndices N).filter (fun n => 1 ∣ n) = dyadicIndices N := by
    ext n
    simp
  rw [hfilt, Nat.cast_one, div_one] at h
  exact h

private lemma sum_norm_sq_le_card_mul_energy (s : Finset ℕ) (b : ℕ → ℂ) :
    (∑ n ∈ s, ‖b n‖) ^ 2 ≤ (s.card : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2) := by
  have hcs : (∑ n ∈ s, ‖b n‖) ≤
      Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) * Real.sqrt (s.card : ℝ) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun n => ‖b n‖) (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hL : 0 ≤ ∑ n ∈ s, ‖b n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ n ∈ s, ‖b n‖) ^ 2 ≤
      (Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) * Real.sqrt (s.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hL hcs 2
  have hrhs : (Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) * Real.sqrt (s.card : ℝ)) ^ 2 =
      (s.card : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  linarith

private lemma abs_diFrequencyB_le {N θ : ℝ} {c n₁ n₂ : ℕ}
    (hθ0 : 0 < θ) (hθ2 : θ < 2) (hc : 0 < c)
    (hn₁ : n₁ ∈ dyadicIndices N) (hn₂ : n₂ ∈ dyadicIndices N) :
    |diFrequencyB n₁ n₂ θ c| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N / (c : ℝ) := by
  have h1 : N < (n₁ : ℝ) ∧ (n₁ : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn₁).2
  have h2 : N < (n₂ : ℝ) ∧ (n₂ : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn₂).2
  have hs1lo : Real.sqrt N ≤ Real.sqrt (n₁ : ℝ) := Real.sqrt_le_sqrt h1.1.le
  have hs2lo : Real.sqrt N ≤ Real.sqrt (n₂ : ℝ) := Real.sqrt_le_sqrt h2.1.le
  have hs1hi : Real.sqrt (n₁ : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt h1.2
  have hs2hi : Real.sqrt (n₂ : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt h2.2
  have hdiff : |Real.sqrt (n₁ : ℝ) - Real.sqrt (n₂ : ℝ)| ≤ (Real.sqrt 2 - 1) * Real.sqrt N := by
    rw [abs_le]
    constructor <;> linarith
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hs2nn : 0 ≤ Real.sqrt 2 - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  unfold diFrequencyB
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hθ0, abs_of_pos hcpos]
  apply div_le_div_of_nonneg_right _ hcpos.le
  have hstep1 : 2 * |Real.sqrt (n₁ : ℝ) - Real.sqrt (n₂ : ℝ)| * θ ≤
      2 * ((Real.sqrt 2 - 1) * Real.sqrt N) * θ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2)) hθ0.le
  have hstep2 : 2 * ((Real.sqrt 2 - 1) * Real.sqrt N) * θ ≤
      2 * ((Real.sqrt 2 - 1) * Real.sqrt N) * 2 :=
    mul_le_mul_of_nonneg_left hθ2.le
      (mul_nonneg (by norm_num) (mul_nonneg hs2nn (Real.sqrt_nonneg N)))
  linarith

/-! ## Section 3: Uniform IBP constant at `θ₀ = 2` and Poisson dual tail -/

private lemma two_mul_sqrt_two_sub_one_lt_sqrt_paperLo :
    (2 : ℝ) * (Real.sqrt 2 - 1) < Real.sqrt diPaperSupportLo := by
  have h2 : Real.sqrt 2 < 10 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h910 : (6 / 7 : ℝ) < Real.sqrt diPaperSupportLo := by
    unfold diPaperSupportLo
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma exists_paperEta_ibp_uniform (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N ω B c : ℝ), 0 < N → 0 < c → 1 / c ≤ |ω| →
        |B| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N / c →
        ‖∫ t : ℝ, (paperEta (t / N) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B * Real.sqrt t : ℝ) : ℂ))‖ ≤
          K * N * (|ω| * N) ^ (-(p : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := diIbp_whole_line_bound (a := diPaperSupportLo) (θ := 2)
    (η := paperEta) (by norm_num) two_mul_sqrt_two_sub_one_lt_sqrt_paperLo
    (by unfold diPaperSupportLo diCutoffSupportHi; norm_num)
    paperEta_contDiff (fun _ h => paperEta_supp_paper h) p
  refine ⟨K, hK0, fun N ω B c hN hc hω hB => hK N ω B c hN hc hω ?_⟩
  linarith

private noncomputable def diDualTerm (N A B : ℝ) (u : ℤ) : ℂ :=
  ∫ t : ℝ, (paperEta (t / N) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((A - (u : ℝ)) * t + B * Real.sqrt t : ℝ) : ℂ))

private lemma diDualTail_summable_and_le {p c : ℕ} {K N B : ℝ} {α₁ α₂ : ℤ}
    (hp : 2 ≤ p) (hK0 : 0 ≤ K) (hN : 0 < N) (hc : 1 ≤ c)
    (hB : |B| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N / (c : ℝ))
    (hK : ∀ (N' ω B' c' : ℝ), 0 < N' → 0 < c' → 1 / c' ≤ |ω| →
      |B'| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N' / c' →
      ‖∫ t : ℝ, (paperEta (t / N') : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B' * Real.sqrt t : ℝ) : ℂ))‖ ≤
        K * N' * (|ω| * N') ^ (-(p : ℝ))) :
    let A := diFrequencyA α₁ α₂ c
    let tail : ℤ → ℂ := fun u => if (u : ℝ) = A then 0 else diDualTerm N A B u
    Summable (fun u : ℤ => ‖tail u‖) ∧
      Summable (diDualTerm N A B) ∧
      ‖∑' u : ℤ, tail u‖ ≤ 6 * K * N * ((c : ℝ) / N) ^ (p : ℝ) := by
  classical
  intro A tail
  have hcpos : 0 < c := by omega
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcpos
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hfin : ∀ s : Finset ℤ,
      ∑ u ∈ s, ‖tail u‖ ≤ 6 * K * N * ((c : ℝ) / N) ^ (p : ℝ) := by
    intro s
    have hpt : ∀ u ∈ s, ‖tail u‖ ≤
        K * N * N ^ (-(p : ℝ)) *
          (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-(p : ℝ))) := by
      intro u _
      by_cases hu : (u : ℝ) = A
      · simp [tail, hu]
      · simp only [tail, hu, ↓reduceIte]
        have hlat : 1 / (c : ℝ) ≤ |A - (u : ℝ)| :=
          abs_sub_ge_inv_of_lattice hcpos (Ne.symm hu)
        have hibp := hK N (A - (u : ℝ)) B (c : ℝ) hN hcR hlat hB
        change ‖diDualTerm N A B u‖ ≤ _
        calc ‖diDualTerm N A B u‖
            ≤ K * N * (|A - (u : ℝ)| * N) ^ (-(p : ℝ)) := hibp
          _ = K * N * (|A - (u : ℝ)| ^ (-(p : ℝ)) * N ^ (-(p : ℝ))) := by
              rw [Real.mul_rpow (abs_nonneg _) hN.le]
          _ = K * N * N ^ (-(p : ℝ)) * |A - (u : ℝ)| ^ (-(p : ℝ)) := by ring
    have hsum1 : ∑ u ∈ s, ‖tail u‖ ≤
        K * N * N ^ (-(p : ℝ)) *
          ∑ u ∈ s, (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-(p : ℝ))) := by
      calc ∑ u ∈ s, ‖tail u‖
          ≤ ∑ u ∈ s, K * N * N ^ (-(p : ℝ)) *
              (if (u : ℝ) = A then (0 : ℝ) else |A - (u : ℝ)| ^ (-(p : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = _ := by rw [← Finset.mul_sum]
    have hl : ∀ u ∈ s, (u : ℝ) ≠ A → 1 / (c : ℝ) ≤ |A - (u : ℝ)| :=
      fun u _ hu => abs_sub_ge_inv_of_lattice hcpos (Ne.symm hu)
    have hsum2 := sum_abs_sub_rpow_le (A := A) (s := s) (p := (p : ℝ)) (c := (c : ℝ))
      hpR hcR hl
    have hKN : 0 ≤ K * N * N ^ (-(p : ℝ)) := by
      have : 0 ≤ N ^ (-(p : ℝ)) := Real.rpow_nonneg hN.le _
      positivity
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcp1 : (1 : ℝ) ≤ (c : ℝ) ^ (p : ℝ) := Real.one_le_rpow hc1 (by linarith)
    have hcp : 2 * (c : ℝ) ^ (p : ℝ) + 4 ≤ 6 * (c : ℝ) ^ (p : ℝ) := by linarith
    have hmul : K * N * N ^ (-(p : ℝ)) * (6 * (c : ℝ) ^ (p : ℝ)) =
        6 * K * N * ((c : ℝ) / N) ^ (p : ℝ) := by
      rw [Real.div_rpow hcR.le hN.le (p : ℝ), Real.rpow_neg hN.le (p : ℝ)]
      ring
    calc ∑ u ∈ s, ‖tail u‖
        ≤ K * N * N ^ (-(p : ℝ)) * (2 * (c : ℝ) ^ (p : ℝ) + 4) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hKN)
      _ ≤ K * N * N ^ (-(p : ℝ)) * (6 * (c : ℝ) ^ (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hcp hKN
      _ = 6 * K * N * ((c : ℝ) / N) ^ (p : ℝ) := hmul
  have hsumm_norm : Summable (fun u : ℤ => ‖tail u‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  have hsumm_tail : Summable tail := hsumm_norm.of_norm
  have hsumm_diff : Summable (fun u : ℤ => if (u : ℝ) = A then diDualTerm N A B u else 0) := by
    refine summable_of_ne_finset_zero (s := {Int.floor A}) ?_
    intro u hu
    have hne : u ≠ Int.floor A := by simpa using hu
    have hneq : (u : ℝ) ≠ A := by
      intro heq
      apply hne
      have hfl : Int.floor (u : ℝ) = u := Int.floor_intCast u
      rw [heq] at hfl
      exact hfl.symm
    simp [hneq]
  have hsumm_full : Summable (diDualTerm N A B) := by
    have hfun : diDualTerm N A B =
        fun u => tail u + (if (u : ℝ) = A then diDualTerm N A B u else 0) := by
      funext u
      by_cases hu : (u : ℝ) = A <;> simp [tail, hu]
    rw [hfun]
    exact hsumm_tail.add hsumm_diff
  have htsum_le : ∑' u : ℤ, ‖tail u‖ ≤ 6 * K * N * ((c : ℝ) / N) ^ (p : ℝ) :=
    le_of_tendsto hsumm_norm.hasSum (Filter.Eventually.of_forall hfin)
  exact ⟨hsumm_norm, hsumm_full, (norm_tsum_le_tsum_norm hsumm_norm).trans htsum_le⟩

/-! ## Section 4: Poisson summation and `u = A` zero-frequency splitting -/

private lemma finite_sum_eq_tsum_poisson {c : ℕ} {N B : ℝ} {α₁ α₂ : ℤ}
    (hN : 0 < N) (hc : 1 ≤ c)
    (hB : |B| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N / (c : ℝ)) :
    let A := diFrequencyA α₁ α₂ c
    (∑ m ∈ Finset.Icc 0 (Nat.floor (3 * N)),
        (paperEta ((m : ℝ) / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((A * (m : ℝ) + B * Real.sqrt (m : ℝ) : ℝ) : ℂ))) =
      ∑' u : ℤ, diDualTerm N A B u := by
  intro A
  let g : ℤ → ℂ := fun m =>
    (paperEta ((m : ℝ) / N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((A * (m : ℝ) + B * Real.sqrt (m : ℝ) : ℝ) : ℂ))
  let S : Finset ℤ := (Finset.Icc 0 (Nat.floor (3 * N))).map
    ⟨Nat.cast, Nat.cast_injective⟩
  have hzero : ∀ m : ℤ, m ∉ S → g m = 0 := by
    intro m hm
    have hη0 : paperEta ((m : ℝ) / N) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := paperEta_supp_paper hne
      have hlo : diPaperSupportLo = (9 / 10 : ℝ) := rfl
      have hhi : diCutoffSupportHi = (3 : ℝ) := rfl
      rw [hlo] at h1
      rw [hhi] at h2
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        have := (le_div_iff₀ hN).mp h1
        linarith
      have hm0 : 0 ≤ m := by
        have : (0 : ℝ) ≤ (m : ℝ) := hmpos.le
        exact_mod_cast this
      have hm3 : (m : ℝ) ≤ 3 * N := (div_le_iff₀ hN).mp h2
      have htoNat_cast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
      have htoNat_le : m.toNat ≤ Nat.floor (3 * N) := by
        apply Nat.le_floor
        have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast htoNat_cast
        linarith
      apply hm
      refine Finset.mem_map.mpr ⟨m.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, htoNat_le⟩, ?_⟩
      exact htoNat_cast
    simp [g, hη0]
  have hfin_eq : (∑ m ∈ Finset.Icc 0 (Nat.floor (3 * N)),
        (paperEta ((m : ℝ) / N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((A * (m : ℝ) + B * Real.sqrt (m : ℝ) : ℝ) : ℂ))) =
      ∑' m : ℤ, g m := by
    rw [tsum_eq_sum hzero]
    simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk, g, Int.cast_natCast]
  have hsumm_g : Summable g := summable_of_ne_finset_zero hzero
  obtain ⟨K2, hK20, hK2⟩ := exists_paperEta_ibp_uniform 2
  have hsumm_dual : Summable (diDualTerm N A B) :=
    (diDualTail_summable_and_le (p := 2) (by omega) hK20 hN hc hB hK2).2.1
  rw [hfin_eq]
  exact diPoissonSummationObligation_holds N A B paperEta hN
    paperEta_abs_le_one (fun _ h => paperEta_supp h) paperEta_contDiff
    hsumm_g hsumm_dual

private lemma diFrequencyA_ne_int_of_delta_ne (P : CuspParameters)
    {δ₁ δ₂ : ℕ} (hδ₁ : δ₁ ∈ P.deltaSet) (hδ₂ : δ₂ ∈ P.deltaSet)
    (hne : δ₁ ≠ δ₂) (u : ℤ) :
    (u : ℝ) ≠ diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC := by
  intro heq
  have hdvd : (P.modulusC : ℤ) ∣
      (P.paperSelector.alpha P δ₁ : ℤ) - (P.paperSelector.alpha P δ₂ : ℤ) :=
    diFrequency_eq_int_imp_dvd P.modulusC_pos heq.symm
  have hadm₁ : P.deltaAdmissible δ₁ := by
    classical
    exact (Finset.mem_filter.mp hδ₁).2
  have hadm₂ : P.deltaAdmissible δ₂ := by
    classical
    exact (Finset.mem_filter.mp hδ₂).2
  have hlt₁ : P.paperSelector.alpha P δ₁ < P.modulusC :=
    P.paperSelector.alpha_lt_modulusC P δ₁ hadm₁
  have hlt₂ : P.paperSelector.alpha P δ₂ < P.modulusC :=
    P.paperSelector.alpha_lt_modulusC P δ₂ hadm₂
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1 : 1 ≤ |k| := Int.one_le_abs hk_ne
    have hbound : (P.modulusC : ℤ) ≤ |(P.modulusC : ℤ) * k| := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast P.modulusC_pos : (0 : ℤ) < P.modulusC)]
      nlinarith
    rw [← hk] at hbound
    have hlt_abs : |(P.paperSelector.alpha P δ₁ : ℤ) - (P.paperSelector.alpha P δ₂ : ℤ)| <
        (P.modulusC : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    omega
  rw [hk0, mul_zero] at hk
  have hαeq : P.paperSelector.alpha P δ₁ = P.paperSelector.alpha P δ₂ := by omega
  exact hne (P.paperSelector_alpha_injOn (Finset.mem_coe.mpr hδ₁)
    (Finset.mem_coe.mpr hδ₂) hαeq)

private lemma poisson_split_delta (P : CuspParameters) {N B : ℝ}
    {δ₁ δ₂ : ℕ} (hδ₁ : δ₁ ∈ P.deltaSet) (hδ₂ : δ₂ ∈ P.deltaSet)
    (hN : 0 < N)
    (hB : |B| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N / (P.modulusC : ℝ)) :
    let A := diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
    (∑' u : ℤ, diDualTerm N A B u) =
      (if δ₁ = δ₂ then diDualTerm N 0 B 0 else 0) +
        ∑' u : ℤ, (if (u : ℝ) = A then (0 : ℂ) else diDualTerm N A B u) := by
  intro A
  obtain ⟨K2, hK20, hK2⟩ := exists_paperEta_ibp_uniform 2
  have hc1 : 1 ≤ P.modulusC := P.modulusC_pos
  have hsumm : Summable (diDualTerm N A B) :=
    (diDualTail_summable_and_le (p := 2) (by omega) hK20 hN hc1 hB hK2).2.1
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    have hA0 : A = 0 := by simp [A, diFrequencyA]
    rw [ite_eq_left rfl, hA0]
    have hsplit := hsumm.tsum_eq_add_tsum_ite (0 : ℤ)
    rw [hA0] at hsplit
    rw [hsplit]
    congr 1
    refine tsum_congr fun u => ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
      simp [hu, hu']
  · rw [ite_eq_right hδ, zero_add]
    refine tsum_congr fun u => ?_
    have hne : (u : ℝ) ≠ A := diFrequencyA_ne_int_of_delta_ne P hδ₁ hδ₂ hδ u
    simp [hne]

/-! ## Section 5: Variable swap, Cauchy--Schwarz, and zero-frequency norm helper -/

private lemma proposition3B_swap (N θ c : ℝ) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) :
    proposition3B N θ c b S =
      proposition3B N θ c (fun k => star (b k)) (fun n m => S m n) := by
  unfold proposition3B bilinearKloostermanForm quadraticForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [star_star, diOscillatoryPhase_comm θ c m n]
  ring

private lemma proposition3CoefficientEnergy_star (N : ℝ) (b : ℕ → ℂ) :
    proposition3CoefficientEnergy N (fun k => star (b k)) =
      proposition3CoefficientEnergy N b := by
  simp [proposition3CoefficientEnergy_eq_sum]

private lemma norm_sum_deltaSet_sub_eq (P : CuspParameters) (n₁ n₂ : ℕ) :
    ‖∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))‖ =
      ‖cuspKloostermanSum P P.paperSelector 0 ((n₁ - n₂) + (n₂ - n₁))‖ := by
  rw [norm_cuspKloostermanSum_zero]
  by_cases hle : n₂ ≤ n₁
  · have hd : (n₁ - n₂) + (n₂ - n₁) = n₁ - n₂ := by omega
    rw [hd]
    have hcast : (((n₁ - n₂ : ℕ) : ℝ)) = (n₁ : ℝ) - (n₂ : ℝ) := Nat.cast_sub hle
    rw [hcast]
  · have hlt : n₁ ≤ n₂ := by omega
    have hd : (n₁ - n₂) + (n₂ - n₁) = n₂ - n₁ := by omega
    rw [hd]
    have hcast : (((n₂ - n₁ : ℕ) : ℝ)) = (n₂ : ℝ) - (n₁ : ℝ) := Nat.cast_sub hlt
    have hconj : (∑ δ ∈ P.deltaSet,
        phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) =
        star (∑ δ ∈ P.deltaSet,
          phase (((n₂ - n₁ : ℕ) : ℝ) * (δ : ℝ) / (P.modulusC : ℝ))) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [star_phase, hcast]
      congr 1
      ring
    rw [hconj, norm_star]

/-! ## Section 6: Expanding the cutoff row energy into diagonal, off-diagonal, and tail -/

private noncomputable def cutoffCoeff (P : CuspParameters) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  star (b n) * phase (-(n : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ))

private lemma norm_cutoffCoeff (P : CuspParameters) (b : ℕ → ℂ) (n : ℕ) :
    ‖cutoffCoeff P b n‖ = ‖b n‖ := by
  unfold cutoffCoeff
  rw [norm_mul, norm_star, norm_phase, mul_one]

private noncomputable def cutoffMainDiag (P : CuspParameters) (N : ℝ) (b : ℕ → ℂ) : ℂ :=
  ∑ n ∈ dyadicIndices N,
    cutoffCoeff P b n * star (cutoffCoeff P b n) * ((P.deltaSet.card : ℕ) : ℂ) *
      diDualTerm N 0 0 0

private noncomputable def cutoffMainOff (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ) : ℂ :=
  ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ (dyadicIndices N).erase n₁,
    cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
      (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
      diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0

private noncomputable def cutoffTailSum (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ) : ℂ :=
  ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
    cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
      ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
        phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
          ∑' u : ℤ,
            if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
            then (0 : ℂ)
            else diDualTerm N
              (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
              (diFrequencyB n₁ n₂ θ P.modulusC) u

private lemma inner_norm_eq_reduced (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ) (m : ℕ) :
    ‖∑ n ∈ dyadicIndices N,
        star (b n) * cuspKloostermanSum P P.paperSelector m n *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ =
      ‖∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
        cutoffCoeff P b n * summand P P.paperSelector m n δ *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ := by
  set φ : ℂ := phase ((m : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ))
  have hrew : (∑ n ∈ dyadicIndices N,
      star (b n) * cuspKloostermanSum P P.paperSelector m n *
        diOscillatoryPhase θ (P.modulusC : ℝ) m n) =
      φ * ∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
        cutoffCoeff P b n * summand P P.paperSelector m n δ *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold cuspKloostermanSum
    rw [prefactor_split, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    dsimp only [φ]
    unfold cutoffCoeff
    ring
  rw [hrew, norm_mul, norm_phase, one_mul]

private lemma summand_osc_prod_conj (P : CuspParameters) (θ : ℝ)
    (m n₁ n₂ δ₁ δ₂ : ℕ) :
    (summand P P.paperSelector m n₁ δ₁ * diOscillatoryPhase θ (P.modulusC : ℝ) m n₁) *
      star (summand P P.paperSelector m n₂ δ₂ * diOscillatoryPhase θ (P.modulusC : ℝ) m n₂) =
      phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
              (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
            diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ)) := by
  rw [star_mul, mul_comm (star (diOscillatoryPhase θ (P.modulusC : ℝ) m n₂))]
  unfold summand
  rw [diOscillatoryPhase_eq_phase, diOscillatoryPhase_eq_phase,
    star_phase, star_phase, ← phase_add, ← phase_add, ← phase_add,
    ← phase_eq_exp, ← phase_add]
  congr 1
  unfold diFrequencyA diFrequencyB
  push_cast
  ring

private lemma reduced_norm_sq_expand (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ) (m : ℕ) :
    ((‖∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
        cutoffCoeff P b n * summand P P.paperSelector m n δ *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
        cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
          ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
            phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                    (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                  diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  change (∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
      cutoffCoeff P b n * summand P P.paperSelector m n δ *
        diOscillatoryPhase θ (P.modulusC : ℝ) m n) *
    star (∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
      cutoffCoeff P b n * summand P P.paperSelector m n δ *
        diOscillatoryPhase θ (P.modulusC : ℝ) m n) = _
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ₂ _ => ?_
  have hprod := summand_osc_prod_conj P θ m n₁ n₂ δ₁ δ₂
  have hstar : star (cutoffCoeff P b n₂ * summand P P.paperSelector m n₂ δ₂ *
      diOscillatoryPhase θ (P.modulusC : ℝ) m n₂) =
      star (cutoffCoeff P b n₂) * star (summand P P.paperSelector m n₂ δ₂ *
        diOscillatoryPhase θ (P.modulusC : ℝ) m n₂) := by
    rw [mul_assoc, star_mul, mul_comm]
  rw [hstar]
  calc cutoffCoeff P b n₁ * summand P P.paperSelector m n₁ δ₁ *
        diOscillatoryPhase θ (P.modulusC : ℝ) m n₁ *
        (star (cutoffCoeff P b n₂) * star (summand P P.paperSelector m n₂ δ₂ *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n₂))
      = cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
        ((summand P P.paperSelector m n₁ δ₁ *
            diOscillatoryPhase θ (P.modulusC : ℝ) m n₁) *
          star (summand P P.paperSelector m n₂ δ₂ *
            diOscillatoryPhase θ (P.modulusC : ℝ) m n₂)) := by ring
    _ = _ := by rw [hprod]

private lemma cutoff_row_energy_expand (P : CuspParameters) {N θ : ℝ}
    (b : ℕ → ℂ) (hN : 0 < N) (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    ((∑ m ∈ Finset.Icc 0 (Nat.floor (3 * N)),
        paperEta ((m : ℝ) / N) *
          ‖∑ n ∈ dyadicIndices N, star (b n) * cuspKloostermanSum P P.paperSelector m n *
              diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2 : ℝ) : ℂ) =
      cutoffMainDiag P N b + cutoffMainOff P N θ b + cutoffTailSum P N θ b := by
  let T : Finset ℕ := Finset.Icc 0 (Nat.floor (3 * N))
  have hcast :
      ((∑ m ∈ T, paperEta ((m : ℝ) / N) *
          ‖∑ n ∈ dyadicIndices N, star (b n) * cuspKloostermanSum P P.paperSelector m n *
              diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
          ((‖∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
              cutoffCoeff P b n * summand P P.paperSelector m n δ *
                diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_mul, inner_norm_eq_reduced P N θ b m]
  have hswap :
      (∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
          ((‖∑ n ∈ dyadicIndices N, ∑ δ ∈ P.deltaSet,
              cutoffCoeff P b n * summand P P.paperSelector m n δ *
                diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
            ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                        (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                      diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ)) := by
    simp_rw [reduced_norm_sq_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₂ _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hpois :
      (∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
            ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                        (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                      diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ))) =
        (∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
            (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
            diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0) +
          cutoffTailSum P N θ b := by
    unfold cutoffTailSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
    have hB : |diFrequencyB n₁ n₂ θ P.modulusC| ≤
        4 * (Real.sqrt 2 - 1) * Real.sqrt N / (P.modulusC : ℝ) :=
      abs_diFrequencyB_le hθ0 hθ2 P.modulusC_pos hn₁ hn₂
    have hinner :
        (∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
            phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
              ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                    diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ))) =
          (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
            diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0 +
          ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
            phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
              ∑' u : ℤ,
                if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                    (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
                then (0 : ℂ)
                else diDualTerm N
                  (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                    (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                  (diFrequencyB n₁ n₂ θ P.modulusC) u := by
      have hterm : ∀ δ₁ ∈ P.deltaSet, ∀ δ₂ ∈ P.deltaSet,
          phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
            ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                    (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                  diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ)) =
          (if δ₁ = δ₂ then
              phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ₁ : ℝ) / (P.modulusC : ℝ)) *
                diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0
            else 0) +
          phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
            ∑' u : ℤ,
              if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                  (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
              then (0 : ℂ)
              else diDualTerm N
                (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                  (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                (diFrequencyB n₁ n₂ θ P.modulusC) u := by
        intro δ₁ hδ₁ δ₂ hδ₂
        rw [finite_sum_eq_tsum_poisson hN P.modulusC_pos hB,
          poisson_split_delta P hδ₁ hδ₂ hN hB, mul_add]
        congr 1
        by_cases hδ : δ₁ = δ₂
        · subst hδ
          simp only [↓reduceIte]
          congr 2
          ring
        · simp [hδ]
      calc (∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑ m ∈ T, (paperEta ((m : ℝ) / N) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                        (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC * (m : ℝ) +
                      diFrequencyB n₁ n₂ θ P.modulusC * Real.sqrt (m : ℝ) : ℝ) : ℂ)))
          = ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              ((if δ₁ = δ₂ then
                  phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ₁ : ℝ) / (P.modulusC : ℝ)) *
                    diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0
                else 0) +
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑' u : ℤ,
                  if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
                  then (0 : ℂ)
                  else diDualTerm N
                    (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                    (diFrequencyB n₁ n₂ θ P.modulusC) u) :=
            Finset.sum_congr rfl fun δ₁ hδ₁ => Finset.sum_congr rfl fun δ₂ hδ₂ =>
              hterm δ₁ hδ₁ δ₂ hδ₂
        _ = (∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              if δ₁ = δ₂ then
                phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ₁ : ℝ) / (P.modulusC : ℝ)) *
                  diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0
              else 0) +
            ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑' u : ℤ,
                  if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
                  then (0 : ℂ)
                  else diDualTerm N
                    (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                    (diFrequencyB n₁ n₂ θ P.modulusC) u := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by
            refine congrArg (· + _) ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun δ₁ hδ₁ => ?_
            simp [hδ₁]
    rw [hinner, mul_add]
    ring
  have hdiag_split :
      (∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
            (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
            diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0) =
        cutoffMainDiag P N b + cutoffMainOff P N θ b := by
    unfold cutoffMainDiag cutoffMainOff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [← Finset.add_sum_erase _ _ hn₁]
    refine congrArg (· + _) ?_
    have hB0 : diFrequencyB n₁ n₁ θ P.modulusC = 0 := by simp [diFrequencyB]
    have hsum1 : (∑ δ ∈ P.deltaSet,
        phase (((n₁ : ℝ) - (n₁ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) =
        ((P.deltaSet.card : ℕ) : ℂ) := by
      simp [phase_zero]
    rw [hB0, hsum1]
  exact hcast.trans (hswap.trans (hpois.trans (congrArg (· + cutoffTailSum P N θ b) hdiag_split)))

/-! ## Section 7: Bounds on the diagonal, off-diagonal, and tail pieces -/

private lemma norm_cutoffMainDiag_le (P : CuspParameters) {N θ ε K_triv : ℝ} (b : ℕ → ℂ)
    (hε : 0 < ε) (hN1 : 1 ≤ N) (hθ0 : 0 < θ) (hθ2 : θ < 2) (hK_triv0 : 0 ≤ K_triv)
    (hK_triv : ∀ (N' B' : ℝ), 0 < N' →
      ‖∫ t : ℝ, (paperEta (t / N') : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((B' * Real.sqrt t : ℝ) : ℂ))‖ ≤ K_triv * N') :
    ‖cutoffMainDiag P N b‖ ≤
      (2 * K_triv) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
        proposition3CoefficientEnergy N b := by
  have hN : 0 < N := by linarith
  have hE0 : 0 ≤ proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDcard : (P.deltaSet.card : ℝ) ≤ (P.modulusC : ℝ) := by exact_mod_cast P.deltaSet_card_le
  have htriv : ‖diDualTerm N 0 0 0‖ ≤ K_triv * N := by
    have h := hK_triv N 0 hN
    simpa [diDualTerm] using h
  have hsum : ‖cutoffMainDiag P N b‖ ≤
      ∑ n ∈ dyadicIndices N, ‖b n‖ ^ 2 * (P.modulusC : ℝ) * (K_triv * N) := by
    unfold cutoffMainDiag
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_cutoffCoeff, Complex.norm_natCast, ← pow_two]
    have h1 : ‖b n‖ ^ 2 * (P.deltaSet.card : ℝ) ≤ ‖b n‖ ^ 2 * (P.modulusC : ℝ) :=
      mul_le_mul_of_nonneg_left hDcard (sq_nonneg _)
    exact mul_le_mul h1 htriv (norm_nonneg _) (by positivity)
  have hsum' : (∑ n ∈ dyadicIndices N, ‖b n‖ ^ 2 * (P.modulusC : ℝ) * (K_triv * N)) =
      K_triv * (P.modulusC : ℝ) * N * proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    calc (∑ n ∈ dyadicIndices N, ‖b n‖ ^ 2 * (P.modulusC : ℝ) * (K_triv * N))
        = (∑ n ∈ dyadicIndices N, ‖b n‖ ^ 2) * ((P.modulusC : ℝ) * (K_triv * N)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = _ := by ring
  have hθinv : (1 : ℝ) ≤ 2 * θ ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    have : θ * (2 * θ⁻¹) = 2 := by field_simp [hθ0.ne']
    nlinarith [inv_pos.mpr hθ0]
  have hN12ε : N ≤ N ^ ((1 : ℝ) + 2 * ε) := by
    rw [Real.rpow_add hN, Real.rpow_one]
    exact le_mul_of_one_le_right hN.le (Real.one_le_rpow hN1 (by linarith))
  have hA : K_triv * (P.modulusC : ℝ) * N * proposition3CoefficientEnergy N b ≤
      K_triv * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) * proposition3CoefficientEnergy N b := by
    have h' : (K_triv * (P.modulusC : ℝ)) * N ≤
        (K_triv * (P.modulusC : ℝ)) * N ^ ((1 : ℝ) + 2 * ε) :=
      mul_le_mul_of_nonneg_left hN12ε (by positivity)
    have := mul_le_mul_of_nonneg_right h' hE0
    linarith
  have hB : 0 ≤ K_triv * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
      proposition3CoefficientEnergy N b := by
    have : 0 ≤ N ^ ((1 : ℝ) + 2 * ε) := Real.rpow_nonneg hN.le _
    positivity
  calc ‖cutoffMainDiag P N b‖
      ≤ K_triv * (P.modulusC : ℝ) * N * proposition3CoefficientEnergy N b := hsum.trans_eq hsum'
    _ ≤ (2 * θ ^ (-(1 : ℝ))) * (K_triv * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
          proposition3CoefficientEnergy N b) := hA.trans (le_mul_of_one_le_left hB hθinv)
    _ = (2 * K_triv) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
          proposition3CoefficientEnergy N b := by ring

private lemma norm_cutoffMainOff_le (P : CuspParameters)
    {N θ ε K_dual C_zf C_row : ℝ} (b : ℕ → ℂ)
    (hN1 : 1 ≤ N) (hc1 : 1 ≤ P.modulusC) (hcN : (P.modulusC : ℝ) < N)
    (hθ0 : 0 < θ) (hK_dual0 : 0 ≤ K_dual) (hC_zf0 : 0 < C_zf)
    (hK_dual : ∀ (N' B' : ℝ), 0 < N' → B' ≠ 0 →
      ‖∫ t : ℝ, (paperEta (t / N') : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((B' * Real.sqrt t : ℝ) : ℂ))‖ ≤
        K_dual * |B'|⁻¹ * Real.sqrt N')
    (hC_zf : ∀ (P' : CuspParameters) (A' : AlphaSelector P') (n : ℕ) (N' : ℝ),
      (P'.modulusC : ℝ) ≤ N' →
      ‖cuspKloostermanSum P' A' 0 n‖ ≤ C_zf * N' ^ ε * ((n.gcd P'.modulusC : ℕ) : ℝ))
    (hC_row : ∀ (N' : ℝ), 1 ≤ N' → ∀ (b' : ℕ → ℂ) (c : ℕ), 1 ≤ c → (c : ℝ) ≤ N' →
      ∑ m₁ ∈ dyadicIndices N', ∑ m₂ ∈ (dyadicIndices N').erase m₁,
          ‖b' m₁‖ * ‖b' m₂‖ *
            ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
              (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
        C_row * N' ^ ε * proposition3CoefficientEnergy N' b') :
    ‖cutoffMainOff P N θ b‖ ≤
      (C_zf * K_dual * Real.sqrt 2 * C_row) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) *
        N ^ ((1 : ℝ) + 2 * ε) * proposition3CoefficientEnergy N b := by
  have hN : 0 < N := by linarith
  have hcRpos : (0 : ℝ) < (P.modulusC : ℝ) := by exact_mod_cast (by omega : 0 < P.modulusC)
  let coeff : ℝ := C_zf * K_dual * Real.sqrt 2 * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) *
    N ^ ((1 : ℝ) + ε)
  have hcoeff0 : 0 ≤ coeff := by
    have h1 : 0 ≤ θ ^ (-(1 : ℝ)) := Real.rpow_nonneg hθ0.le _
    have h2 : 0 ≤ N ^ ((1 : ℝ) + ε) := Real.rpow_nonneg hN.le _
    dsimp [coeff]; positivity
  have hterm : ∀ n₁ ∈ dyadicIndices N, ∀ n₂ ∈ (dyadicIndices N).erase n₁,
      ‖cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
          (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
          diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ ≤
        coeff * (‖b n₁‖ * ‖b n₂‖ *
          ((Nat.gcd ((n₁ - n₂) + (n₂ - n₁)) P.modulusC : ℝ) /
            (((n₁ - n₂) + (n₂ - n₁) : ℕ) : ℝ))) := by
    intro n₁ hn₁ n₂ hn₂
    have hne : n₂ ≠ n₁ := (Finset.mem_erase.mp hn₂).1
    have hn₂s : n₂ ∈ dyadicIndices N := Finset.erase_subset n₁ (dyadicIndices N) hn₂
    have h1 : N < (n₁ : ℝ) ∧ (n₁ : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn₁).2
    have h2 : N < (n₂ : ℝ) ∧ (n₂ : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn₂s).2
    have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := lt_trans hN h1.1
    have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := lt_trans hN h2.1
    have hneR : (n₁ : ℝ) ≠ (n₂ : ℝ) := by exact_mod_cast hne.symm
    set d : ℕ := (n₁ - n₂) + (n₂ - n₁)
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hd_cast : (d : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)| := by
      by_cases hle : n₂ ≤ n₁
      · have hd' : d = n₁ - n₂ := by dsimp [d]; omega
        rw [hd', Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
      · have hle' : n₁ ≤ n₂ := by omega
        have hd' : d = n₂ - n₁ := by dsimp [d]; omega
        rw [hd', Nat.cast_sub hle', abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle'))]
        ring
    have hzf : ‖∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))‖ ≤
        C_zf * N ^ ε * ((Nat.gcd d P.modulusC : ℕ) : ℝ) := by
      rw [norm_sum_deltaSet_sub_eq]
      exact hC_zf P P.paperSelector d N hcN.le
    have hBne : diFrequencyB n₁ n₂ θ P.modulusC ≠ 0 := by
      unfold diFrequencyB
      intro h0
      have hmul0 : 2 * (Real.sqrt (n₁ : ℝ) - Real.sqrt (n₂ : ℝ)) * θ = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hcRpos.ne'
      have hsqrt0 : Real.sqrt (n₁ : ℝ) - Real.sqrt (n₂ : ℝ) = 0 := by
        rcases mul_eq_zero.mp hmul0 with h20 | hθeq
        · rcases mul_eq_zero.mp h20 with htwo | hs0
          · norm_num at htwo
          · exact hs0
        · exact absurd hθeq hθ0.ne'
      have hsq : Real.sqrt (n₁ : ℝ) = Real.sqrt (n₂ : ℝ) := sub_eq_zero.mp hsqrt0
      have hneq : (n₁ : ℝ) = (n₂ : ℝ) := by
        rw [← Real.sq_sqrt hn₁pos.le, ← Real.sq_sqrt hn₂pos.le, hsq]
      exact hneR hneq
    have hdual1 : ‖diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ ≤
        K_dual * |diFrequencyB n₁ n₂ θ P.modulusC|⁻¹ * Real.sqrt N := by
      have h := hK_dual N (diFrequencyB n₁ n₂ θ P.modulusC) hN hBne
      simpa [diDualTerm] using h
    have hinv := diDual_inv_freq_le hN hcRpos hθ0 hn₁pos hn₂pos h1.2 h2.2 hneR
      (rfl : diFrequencyB n₁ n₂ θ P.modulusC = _)
    have hdual2 : ‖diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ ≤
        K_dual * (Real.sqrt 2 * (P.modulusC : ℝ) * N / (θ * (d : ℝ))) := by
      rw [hd_cast]
      calc ‖diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖
          ≤ K_dual * (|diFrequencyB n₁ n₂ θ P.modulusC|⁻¹ * Real.sqrt N) := by
            linarith [hdual1]
        _ ≤ K_dual * (Real.sqrt 2 * (P.modulusC : ℝ) * N / (θ * |(n₁ : ℝ) - (n₂ : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hinv hK_dual0
    have hprod_norm :
        ‖cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
            (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
            diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ =
          (‖b n₁‖ * ‖b n₂‖) *
            (‖∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))‖ *
              ‖diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖) := by
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_cutoffCoeff, norm_cutoffCoeff]
      ring
    rw [hprod_norm]
    have hinner_le :
        ‖∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))‖ *
          ‖diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ ≤
        (C_zf * N ^ ε * ((Nat.gcd d P.modulusC : ℕ) : ℝ)) *
          (K_dual * (Real.sqrt 2 * (P.modulusC : ℝ) * N / (θ * (d : ℝ)))) :=
      mul_le_mul hzf hdual2 (norm_nonneg _) (by positivity)
    have hrearr :
        (‖b n₁‖ * ‖b n₂‖) *
          ((C_zf * N ^ ε * ((Nat.gcd d P.modulusC : ℕ) : ℝ)) *
            (K_dual * (Real.sqrt 2 * (P.modulusC : ℝ) * N / (θ * (d : ℝ))))) =
        coeff * (‖b n₁‖ * ‖b n₂‖ * ((Nat.gcd d P.modulusC : ℝ) / (d : ℝ))) := by
      dsimp [coeff]
      rw [Real.rpow_neg_one, Real.rpow_add hN, Real.rpow_one]
      field_simp [hθ0.ne', hd_ne]
    exact (mul_le_mul_of_nonneg_left hinner_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
      hrearr
  have hsum_le : ‖cutoffMainOff P N θ b‖ ≤
      coeff * ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ (dyadicIndices N).erase n₁,
        ‖b n₁‖ * ‖b n₂‖ *
          ((Nat.gcd ((n₁ - n₂) + (n₂ - n₁)) P.modulusC : ℝ) /
            (((n₁ - n₂) + (n₂ - n₁) : ℕ) : ℝ)) := by
    unfold cutoffMainOff
    calc ‖∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ (dyadicIndices N).erase n₁,
            cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
              (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
              diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖
        ≤ ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ (dyadicIndices N).erase n₁,
            ‖cutoffCoeff P b n₁ * star (cutoffCoeff P b n₂) *
              (∑ δ ∈ P.deltaSet, phase (((n₁ : ℝ) - (n₂ : ℝ)) * (δ : ℝ) / (P.modulusC : ℝ))) *
              diDualTerm N 0 (diFrequencyB n₁ n₂ θ P.modulusC) 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ (dyadicIndices N).erase n₁,
            coeff * (‖b n₁‖ * ‖b n₂‖ *
              ((Nat.gcd ((n₁ - n₂) + (n₂ - n₁)) P.modulusC : ℝ) /
                (((n₁ - n₂) + (n₂ - n₁) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hterm n₁ hn₁ n₂ hn₂
      _ = _ := by simp_rw [← Finset.mul_sum]
  have hrow := hC_row N hN1 b P.modulusC hc1 hcN.le
  have hNpow : N ^ ((1 : ℝ) + ε) * N ^ ε = N ^ ((1 : ℝ) + 2 * ε) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  calc ‖cutoffMainOff P N θ b‖
      ≤ coeff * (C_row * N ^ ε * proposition3CoefficientEnergy N b) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hrow hcoeff0)
    _ = (C_zf * K_dual * Real.sqrt 2 * C_row) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) *
          (N ^ ((1 : ℝ) + ε) * N ^ ε) * proposition3CoefficientEnergy N b := by
        dsimp [coeff]; ring
    _ = (C_zf * K_dual * Real.sqrt 2 * C_row) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) *
          N ^ ((1 : ℝ) + 2 * ε) * proposition3CoefficientEnergy N b := by rw [hNpow]

private lemma norm_cutoffTailSum_le (P : CuspParameters) {p : ℕ}
    {N θ ε K_p : ℝ} (b : ℕ → ℂ)
    (hp2 : 2 ≤ p) (hε : 0 < ε) (hpε : (3 : ℝ) ≤ (p : ℝ) * ε)
    (hN1 : 1 ≤ N) (hc1 : 1 ≤ P.modulusC) (hcN : (P.modulusC : ℝ) < N)
    (hcLo : (P.modulusC : ℝ) < N ^ ((1 : ℝ) - ε))
    (hθ0 : 0 < θ) (hθ2 : θ < 2) (hK_p0 : 0 ≤ K_p)
    (hK_p : ∀ (N' ω B' c' : ℝ), 0 < N' → 0 < c' → 1 / c' ≤ |ω| →
      |B'| ≤ 4 * (Real.sqrt 2 - 1) * Real.sqrt N' / c' →
      ‖∫ t : ℝ, (paperEta (t / N') : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω * t + B' * Real.sqrt t : ℝ) : ℂ))‖ ≤
        K_p * N' * (|ω| * N') ^ (-(p : ℝ))) :
    ‖cutoffTailSum P N θ b‖ ≤
      (24 * K_p) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
        proposition3CoefficientEnergy N b := by
  have hN : 0 < N := by linarith
  have hcRpos : (0 : ℝ) < (P.modulusC : ℝ) := by exact_mod_cast (by omega : 0 < P.modulusC)
  have hE0 : 0 ≤ proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hθinv : (1 : ℝ) ≤ 2 * θ ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    have : θ * (2 * θ⁻¹) = 2 := by field_simp [hθ0.ne']
    nlinarith [inv_pos.mpr hθ0]
  let Tbound : ℝ := 6 * K_p * N * ((P.modulusC : ℝ) / N) ^ (p : ℝ)
  have hTbound0 : 0 ≤ Tbound := by
    dsimp [Tbound]
    have : 0 ≤ ((P.modulusC : ℝ) / N) ^ (p : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hDcard : (P.deltaSet.card : ℝ) ≤ (P.modulusC : ℝ) := by exact_mod_cast P.deltaSet_card_le
  have htail_norm : ‖cutoffTailSum P N θ b‖ ≤
      ((P.modulusC : ℝ) ^ 2 * Tbound) * (∑ n ∈ dyadicIndices N, ‖b n‖) ^ 2 := by
    have h1 : ‖cutoffTailSum P N θ b‖ ≤
        ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          (‖b n₁‖ * ‖b n₂‖) * ((P.deltaSet.card : ℝ) ^ 2 * Tbound) := by
      unfold cutoffTailSum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
      have hB : |diFrequencyB n₁ n₂ θ P.modulusC| ≤
          4 * (Real.sqrt 2 - 1) * Real.sqrt N / (P.modulusC : ℝ) :=
        abs_diFrequencyB_le hθ0 hθ2 P.modulusC_pos hn₁ hn₂
      rw [norm_mul, norm_mul, norm_star, norm_cutoffCoeff, norm_cutoffCoeff]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ‖∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑' u : ℤ,
                  if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
                  then (0 : ℂ)
                  else diDualTerm N
                    (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                    (diFrequencyB n₁ n₂ θ P.modulusC) u‖
          ≤ ∑ δ₁ ∈ P.deltaSet, ∑ δ₂ ∈ P.deltaSet,
              ‖phase (((n₁ : ℝ) * (δ₁ : ℝ) - (n₂ : ℝ) * (δ₂ : ℝ)) / (P.modulusC : ℝ)) *
                ∑' u : ℤ,
                  if (u : ℝ) = diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC
                  then (0 : ℂ)
                  else diDualTerm N
                    (diFrequencyA (P.paperSelector.alpha P δ₁ : ℤ)
                      (P.paperSelector.alpha P δ₂ : ℤ) P.modulusC)
                    (diFrequencyB n₁ n₂ θ P.modulusC) u‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _δ₁ ∈ P.deltaSet, ∑ _δ₂ ∈ P.deltaSet, Tbound := by
            refine Finset.sum_le_sum fun δ₁ _ => Finset.sum_le_sum fun δ₂ _ => ?_
            rw [norm_mul, norm_phase, one_mul]
            exact (diDualTail_summable_and_le hp2 hK_p0 hN hc1 hB hK_p).2.2
        _ = (P.deltaSet.card : ℝ) ^ 2 * Tbound := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have h2 : (∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
          (‖b n₁‖ * ‖b n₂‖) * ((P.deltaSet.card : ℝ) ^ 2 * Tbound)) =
        ((P.deltaSet.card : ℝ) ^ 2 * Tbound) * (∑ n ∈ dyadicIndices N, ‖b n‖) ^ 2 := by
      calc (∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N,
              (‖b n₁‖ * ‖b n₂‖) * ((P.deltaSet.card : ℝ) ^ 2 * Tbound))
          = ((P.deltaSet.card : ℝ) ^ 2 * Tbound) *
              ∑ n₁ ∈ dyadicIndices N, ∑ n₂ ∈ dyadicIndices N, ‖b n₁‖ * ‖b n₂‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂ _ => by ring
        _ = ((P.deltaSet.card : ℝ) ^ 2 * Tbound) *
              ((∑ n ∈ dyadicIndices N, ‖b n‖) * (∑ n ∈ dyadicIndices N, ‖b n‖)) := by
            rw [Finset.sum_mul_sum]
        _ = _ := by ring
    have hDsq : (P.deltaSet.card : ℝ) ^ 2 ≤ (P.modulusC : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDsq hTbound0) (sq_nonneg _))
  have hL1 : (∑ n ∈ dyadicIndices N, ‖b n‖) ^ 2 ≤
      (2 * N) * proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact (sum_norm_sq_le_card_mul_energy (dyadicIndices N) b).trans
      (mul_le_mul_of_nonneg_right (dyadicIndices_card_le hN)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hratio : (P.modulusC : ℝ) / N ≤ N ^ (-ε) := by
    have h1 : (P.modulusC : ℝ) / N ≤ N ^ ((1 : ℝ) - ε) / N :=
      div_le_div_of_nonneg_right hcLo.le hN.le
    have h2 : N ^ ((1 : ℝ) - ε) / N = N ^ (-ε) := by
      rw [Real.rpow_sub hN, Real.rpow_one, Real.rpow_neg hN.le]
      field_simp [hN.ne']
    linarith
  have hpow_le : ((P.modulusC : ℝ) / N) ^ (p : ℝ) ≤ N ^ (-(3 : ℝ)) := by
    calc ((P.modulusC : ℝ) / N) ^ (p : ℝ)
        ≤ (N ^ (-ε)) ^ (p : ℝ) :=
          Real.rpow_le_rpow (by positivity) hratio (Nat.cast_nonneg p)
      _ = N ^ (-((p : ℝ) * ε)) := by
          rw [← Real.rpow_mul hN.le]
          congr 1
          ring
      _ ≤ N ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hscale : (P.modulusC : ℝ) ^ 2 * N * (2 * N) * ((P.modulusC : ℝ) / N) ^ (p : ℝ) ≤
      2 * (P.modulusC : ℝ) := by
    have hc2 : (P.modulusC : ℝ) ^ 2 ≤ (P.modulusC : ℝ) * N := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hcN.le hcRpos.le
    have hN3 : N ^ (3 : ℝ) * N ^ (-(3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hN]
      norm_num
    have hN3' : N * N * N = N ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    calc (P.modulusC : ℝ) ^ 2 * N * (2 * N) * ((P.modulusC : ℝ) / N) ^ (p : ℝ)
        ≤ ((P.modulusC : ℝ) * N) * N * (2 * N) * N ^ (-(3 : ℝ)) := by
          have hA : (P.modulusC : ℝ) ^ 2 * N * (2 * N) ≤
              ((P.modulusC : ℝ) * N) * N * (2 * N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hN.le) (by positivity)
          exact mul_le_mul hA hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = 2 * (P.modulusC : ℝ) * ((N * N * N) * N ^ (-(3 : ℝ))) := by ring
      _ = 2 * (P.modulusC : ℝ) := by rw [hN3', hN3, mul_one]
  have h12 : (P.modulusC : ℝ) ^ 2 * Tbound * (2 * N) ≤
      12 * K_p * (P.modulusC : ℝ) := by
    calc (P.modulusC : ℝ) ^ 2 * Tbound * (2 * N)
        = 6 * K_p * ((P.modulusC : ℝ) ^ 2 * N * (2 * N) * ((P.modulusC : ℝ) / N) ^ (p : ℝ)) := by
          dsimp [Tbound]; ring
      _ ≤ 6 * K_p * (2 * (P.modulusC : ℝ)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 12 * K_p * (P.modulusC : ℝ) := by ring
  have hNbig : (1 : ℝ) ≤ N ^ ((1 : ℝ) + 2 * ε) :=
    Real.one_le_rpow hN1 (by linarith)
  calc ‖cutoffTailSum P N θ b‖
      ≤ ((P.modulusC : ℝ) ^ 2 * Tbound) * ((2 * N) * proposition3CoefficientEnergy N b) :=
        htail_norm.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
    _ = ((P.modulusC : ℝ) ^ 2 * Tbound * (2 * N)) * proposition3CoefficientEnergy N b := by ring
    _ ≤ (12 * K_p * (P.modulusC : ℝ)) * proposition3CoefficientEnergy N b :=
        mul_le_mul_of_nonneg_right h12 hE0
    _ ≤ (2 * θ ^ (-(1 : ℝ))) *
          (12 * K_p * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
            proposition3CoefficientEnergy N b) := by
        have hA : (12 * K_p * (P.modulusC : ℝ)) * proposition3CoefficientEnergy N b ≤
            12 * K_p * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
              proposition3CoefficientEnergy N b := by
          have h' : 12 * K_p * (P.modulusC : ℝ) ≤
              12 * K_p * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) :=
            le_mul_of_one_le_right (by positivity) hNbig
          exact mul_le_mul_of_nonneg_right h' hE0
        have hB : 0 ≤ 12 * K_p * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
            proposition3CoefficientEnergy N b := by
          have : 0 ≤ N ^ ((1 : ℝ) + 2 * ε) := Real.rpow_nonneg hN.le _
          positivity
        exact hA.trans (le_mul_of_one_le_left hB hθinv)
    _ = (24 * K_p) * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
          proposition3CoefficientEnergy N b := by ring

/-! ## Section 8: Lower modulus range `1 ≤ c < N^{1 - ε}` and complete proof of (1.27) -/

private lemma lower_range_estimate127 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ),
        0 < N → 1 ≤ P.modulusC → (P.modulusC : ℝ) < N →
        (P.modulusC : ℝ) < N ^ ((1 : ℝ) - ε) →
        0 < θ → θ < 2 →
        ‖proposition3B N θ (P.modulusC : ℝ) b
            (cuspKloostermanSum P P.paperSelector)‖ ≤
          C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) *
            proposition3CoefficientEnergy N b := by
  have ha0 : 0 < diPaperSupportLo := by unfold diPaperSupportLo; norm_num
  have ha3 : diPaperSupportLo ≤ diCutoffSupportHi := by
    unfold diPaperSupportLo diCutoffSupportHi; norm_num
  obtain ⟨K_triv, hK_triv0, hK_triv⟩ :=
    diDual_trivial_bound ha3 paperEta_contDiff (fun _ h => paperEta_supp_paper h)
  obtain ⟨K_dual, hK_dual0, hK_dual⟩ :=
    diDual_whole_line_bound ha0 ha3 paperEta_contDiff (fun _ h => paperEta_supp_paper h)
  obtain ⟨C_zf, hC_zf0, hC_zf⟩ := norm_cuspKloostermanSum_zero_le_eps_of_le ε hε
  obtain ⟨C_row, hC_row0, hC_row⟩ := DIProposition3RowSumEpsilon.dyadic_row_sum_le_rpow hε
  let p : ℕ := Nat.ceil (3 / ε) + 2
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hpε : (3 : ℝ) ≤ (p : ℝ) * ε := by
    have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil (3 / ε)
    have h2 : (Nat.ceil (3 / ε) : ℝ) ≤ (p : ℝ) := by
      dsimp [p]; push_cast; linarith
    have h3 : (3 / ε) * ε ≤ (p : ℝ) * ε := mul_le_mul_of_nonneg_right (h1.trans h2) hε.le
    rwa [div_mul_cancel₀ 3 hε.ne'] at h3
  obtain ⟨K_p, hK_p0, hK_p⟩ := exists_paperEta_ibp_uniform p
  let C_sq : ℝ := 2 * K_triv + C_zf * K_dual * Real.sqrt 2 * C_row + 24 * K_p + 1
  have hC_sq_pos : 0 < C_sq := by
    dsimp [C_sq]
    have : 0 ≤ C_zf * K_dual * Real.sqrt 2 * C_row := by positivity
    linarith
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos, ?_⟩
  intro P N θ b hN hc1 hcN hcLo hθ0 hθ2
  have hcRpos : (0 : ℝ) < (P.modulusC : ℝ) := by exact_mod_cast (by omega : 0 < P.modulusC)
  have hcR1 : (1 : ℝ) ≤ (P.modulusC : ℝ) := by exact_mod_cast hc1
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hE0 : 0 ≤ proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs0 :
      ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ^ 2 ≤
        proposition3CoefficientEnergy N b *
          ∑ m ∈ Finset.Icc 0 (Nat.floor (3 * N)),
            paperEta ((m : ℝ) / N) *
              ‖∑ n ∈ dyadicIndices N, star (b n) * cuspKloostermanSum P P.paperSelector m n *
                  diOscillatoryPhase θ (P.modulusC : ℝ) n m‖ ^ 2 := by
    rw [proposition3B_swap, ← proposition3CoefficientEnergy_star N b]
    exact DIProposition3CauchySchwarz.proposition3B_norm_sq_le_cutoff_row_energy_Icc
      N θ (P.modulusC : ℝ) hN (fun k => star (b k))
      (fun n m => cuspKloostermanSum P P.paperSelector m n)
      paperEta paperEta_nonneg (fun x hx1 hx2 => paperEta_one_of_Icc hx1.le hx2)
  set R : ℝ := ∑ m ∈ Finset.Icc 0 (Nat.floor (3 * N)),
    paperEta ((m : ℝ) / N) *
      ‖∑ n ∈ dyadicIndices N, star (b n) * cuspKloostermanSum P P.paperSelector m n *
          diOscillatoryPhase θ (P.modulusC : ℝ) m n‖ ^ 2
  have hcs :
      ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ^ 2 ≤
        proposition3CoefficientEnergy N b * R := by
    refine hcs0.trans_eq ?_
    refine congrArg (proposition3CoefficientEnergy N b * ·) ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    refine congrArg (fun z : ℂ => paperEta ((m : ℝ) / N) * ‖z‖ ^ 2) ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [diOscillatoryPhase_comm θ (P.modulusC : ℝ) n m]
  have hR0 : 0 ≤ R :=
    Finset.sum_nonneg fun m _ => mul_nonneg (paperEta_nonneg _) (sq_nonneg _)
  have hexpand : (R : ℂ) =
      cutoffMainDiag P N b + cutoffMainOff P N θ b + cutoffTailSum P N θ b :=
    cutoff_row_energy_expand P b hN hθ0 hθ2
  have hDiag := norm_cutoffMainDiag_le P b hε hN1 hθ0 hθ2 hK_triv0 hK_triv
  have hOff := norm_cutoffMainOff_le P b hN1 hc1 hcN hθ0 hK_dual0 hC_zf0 hK_dual hC_zf hC_row
  have hTail := norm_cutoffTailSum_le P b hp2 hε hpε hN1 hc1 hcN hcLo hθ0 hθ2 hK_p0 hK_p
  have hR_le : R ≤
      C_sq * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
        proposition3CoefficientEnergy N b := by
    have hRnorm : R = ‖(R : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
    have htri : ‖(R : ℂ)‖ ≤
        ‖cutoffMainDiag P N b‖ + ‖cutoffMainOff P N θ b‖ + ‖cutoffTailSum P N θ b‖ := by
      rw [hexpand]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hpos_rem : 0 ≤ θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
        proposition3CoefficientEnergy N b := by
      have h1 : 0 ≤ θ ^ (-(1 : ℝ)) := Real.rpow_nonneg hθ0.le _
      have h2 : 0 ≤ N ^ ((1 : ℝ) + 2 * ε) := Real.rpow_nonneg hN.le _
      positivity
    rw [hRnorm]
    calc ‖(R : ℂ)‖
        ≤ ‖cutoffMainDiag P N b‖ + ‖cutoffMainOff P N θ b‖ + ‖cutoffTailSum P N θ b‖ := htri
      _ ≤ (2 * K_triv + C_zf * K_dual * Real.sqrt 2 * C_row + 24 * K_p) *
            (θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
              proposition3CoefficientEnergy N b) := by
          linarith [hDiag, hOff, hTail]
      _ ≤ C_sq * (θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
            proposition3CoefficientEnergy N b) := by
          refine mul_le_mul_of_nonneg_right ?_ hpos_rem
          dsimp [C_sq]
          linarith
      _ = _ := by ring
  have hsq :
      ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ^ 2 ≤
        C_sq * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
          proposition3CoefficientEnergy N b ^ 2 := by
    calc ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ^ 2
        ≤ proposition3CoefficientEnergy N b * R := hcs
      _ ≤ proposition3CoefficientEnergy N b *
            (C_sq * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
              proposition3CoefficientEnergy N b) :=
          mul_le_mul_of_nonneg_left hR_le hE0
      _ = C_sq * θ ^ (-(1 : ℝ)) * (P.modulusC : ℝ) * N ^ ((1 : ℝ) + 2 * ε) *
            proposition3CoefficientEnergy N b ^ 2 := by ring
  exact diEpsilonBudget hC_sq_pos.le hθ0 hcRpos hN hE0 hsq

/-- **Deshouillers--Iwaniec (1982), Proposition 3, estimate (1.27)** holds unconditionally
for every `ε > 0`, `0 < θ < 2`, and `1 ≤ c < N`, with a positive constant depending only
on `ε`. -/
theorem proposition3Estimate127_holds : proposition3Estimate127 := by
  intro ε hε
  obtain ⟨C_lo, hC_lo_pos, hC_lo⟩ := lower_range_estimate127 ε hε
  let C : ℝ := max C_lo estimate127RangeConstant
  have hC_pos : 0 < C := lt_of_lt_of_le hC_lo_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro P N θ b hN hc1 hcN hθ0 hθ2
  have hE0 : 0 ≤ proposition3CoefficientEnergy N b := by
    rw [proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbracket0 : 0 ≤ θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
      N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b := by
    have h1 : 0 ≤ θ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hθ0.le _
    have h2 : 0 ≤ N ^ ((1 / 2 : ℝ) + ε) := Real.rpow_nonneg hN.le _
    positivity
  by_cases hrange : N ^ ((1 : ℝ) - ε) ≤ (P.modulusC : ℝ)
  · have hup := proposition3B_le_estimate127_upperRange P b hε hθ0 hθ2 hrange hcN
    calc ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖
        ≤ estimate127RangeConstant *
            (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
              N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b) := by
          linarith [hup]
      _ ≤ C * (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbracket0
      _ = C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b := by ring
  · have hcLo : (P.modulusC : ℝ) < N ^ ((1 : ℝ) - ε) := not_le.mp hrange
    have hlo := hC_lo P N θ b hN hc1 hcN hcLo hθ0 hθ2
    calc ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖
        ≤ C_lo * (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b) := by
          linarith [hlo]
      _ ≤ C * (θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hbracket0
      _ = C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + ε) * proposition3CoefficientEnergy N b := by ring

end DIProposition3Estimate127
end GoldbachCircleToolkit
