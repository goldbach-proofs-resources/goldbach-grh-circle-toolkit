/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

/-!
# BalancedMinorArcGramKit

Standalone pure-Mathlib bridge identities and structural obstruction
theorems for `k = 1`, balanced-box (`μ = 1/2`), polynomial-scale multiplier Gram
operators `G_tot`, `G_off`, `G_𝔐`, `G_𝔪`, and `G_diag` (reusing `eChar` and
`continuous_parseval_int` from `GoldbachCircleToolkit.ContinuousParsevalTrigKit`):

### Part I — Spectral, Frequency-Integral, Reciprocity, and Wide-Matrix Bridges
1. `gram_tot_eq_frequency_integral`: Rewrites `∑_q ‖S(q)‖²` as the `L²([0, 1])` integral
   of the frequency-shifted bilinear sum `V⁻¹ ∑_{a ∈ A} e(α N / a) T_a(α)`.
2. `wide_matrix_l2_lower_bound`: Wide-matrix `L²` lower bound showing any `Q × K` matrix
   admits `β` with `‖β‖₂² ≤ |K|` achieving `(K / Q) ‖F‖_F²` (explaining the `μ < ρ` wall).
3. `character_cofactor_spike_lower_bound`: Major-arc / Siegel-zero character alignment on
   cofactors `d ∣ q` when `ν = β = χ`.
4. `bilinear_form_le_l2_mul_frobenius` & `backtracking_fourth_moment_lower`: Frobenius
   domination of bilinear forms and positive backtracking lower bound for fourth moments.
5. `modular_reciprocity_exp`: Exact modular reciprocity phase identity
   `e(h m⁻¹_r / r) * e(h r⁻¹_m / m) = e(h / (m r))` for coprime `m, r > 0`.

### Part II — `K_{2,2}` Inclusion-Exclusion, 2-Frequency Parseval, and Cramer Rigidity
6. `off_diag_quad_inclusion_exclusion` & `off_diag_quad_re_le_tot_add_diag`: Exact
   `K_{2,2}` inclusion-exclusion identity and `Tr(G_off^2) ≤ Tr(G_tot^2) + Tr(G_diag^2)`.
7. `trace_gram_tot_eq_two_freq_integral`: Exact 2-frequency Parseval identity rewriting
   `∑_{q₁, q₂} ‖(F F*)_{q₁, q₂}‖²` as `∫₀¹ ∫₀¹ ‖S(α₁, α₂)‖² dα₂ dα₁`.
8. `same_pair_uniqueness_rigidity`: Exact `sameP_off = 0` rigidity whenever
   `|q₂ - q₁| < lcm n s`.
9. `cramer_determinant_uniqueness`: Exact Cramer determinant identities and uniqueness
   of `(n, s)` whenever `Δ = p₁ p₄ m₂ r₁ - p₂ p₃ m₁ r₂ ≠ 0`.
10. `divisor_conductor_minor_arc_migration`: Exact `f ∣ N` character-bias invariance
    `K_Q^(χ)(q₁, q₂) = χ(q₁) conj(χ(q₂)) K_Q^(1)(q₁, q₂)` and pointwise norm equality.

### Part III — Linear Frequency Split, Diagonal Multiplicity, and Minor-Arc Obstructions
11. `linear_frequency_split_gram` & `off_diag_quad_abs_le_major_minor_diag`: Exact linear
    split `v* G_tot v = v* G_𝔐 v + v* G_𝔪 v` and PSD sandwich/triangle bound
    `|v* G_off v| ≤ v* G_𝔐 v + v* G_𝔪 v + v* G_diag v`.
12. `cofactor_sum_eq_dirichlet_conv_prime_shift`: Exact Dirichlet-convolution prime-shift
    identity `∑_n F(q, n) v(n) = V⁻¹ ∑_{p ∈ P} (ν * v)(N - p q)`.
13. `tot_quad_le_card_mul_diag` & `diag_quad_le_multiplicity_conv_l2`: Exact Cauchy-Schwarz
    ceiling `v* G_tot v ≤ |P| · v* G_diag v` and unconditional divisor-multiplicity bound
    `v* G_diag v ≤ (B / V²) ∑_{u ≤ N} ‖a(u)‖²`.
14. `sparse_comb_kernel_lower_bound`: Exact sparse-comb obstruction showing any
    `ℓ²(u) → L²(𝔪)` bound forgetting `a = ν * v` cannot beat `meas(𝔪) · |P| / V²`.
15. `power_of_two_divisor_conductor_trap`: Exact `f = 2^j ∣ 2^k` biased-set migration
    trap showing prime equidistribution of `𝒫_Y` is essential even on `N = 2^k`.
16. `single_divisor_column_compression`: Exact `n ∣ N` column support restriction and
    `1/n`-periodicity `Φ_{e_n}(α + a/n) = Φ_{e_n}(α)` showing `(n, N) = 1` is mandatory.
17. `moebius_square_eq_liouville_sf` & `tot_quad_implies_level_of_distribution_l1`: Exact
    `(μ * μ)(u) = λ(u) τ^{sf}_{M, K}(u)` and `L² → L¹` balanced Type-II Elliott-Halberstam
    level-of-distribution reduction.

Attribution: `@yxydw98` (Apache-2.0); generated with Gemini 4 Neon / Antigravity.
-/

open scoped BigOperators
open Complex Real MeasureTheory
open GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkit.BalancedMinorArcGram

private lemma star_eChar (x : ℝ) : star (eChar x) = eChar (-x) := by
  rw [RCLike.star_def, conj_eChar]

private lemma eChar_continuous (c : ℝ) : Continuous (fun α : ℝ => eChar (α * c)) :=
  continuous_eChar.comp (continuous_id.mul continuous_const)

private lemma finite_parseval_int (Q : Finset ℤ) (S : ℤ → ℂ) :
    ∫ α in (0 : ℝ)..1, (‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2 : ℝ) =
      ∑ q ∈ Q, ‖S q‖ ^ 2 := by
  have hcomm : ∀ α : ℝ,
      (‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2 : ℝ) =
        ‖∑ q ∈ Q, S q * eChar ((q : ℝ) * α)‖ ^ 2 := by
    intro α
    have hsum :
        (∑ q ∈ Q, S q * eChar (α * (q : ℝ))) =
          ∑ q ∈ Q, S q * eChar ((q : ℝ) * α) :=
      Finset.sum_congr rfl fun q _ => by rw [mul_comm α (q : ℝ)]
    rw [hsum]
  simp_rw [hcomm]
  exact continuous_parseval_int Q S

private lemma continuous_trig_norm_sq (Q : Finset ℤ) (S : ℤ → ℂ) :
    Continuous (fun α : ℝ => (‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2 : ℝ)) := by
  have hcont : Continuous (fun α : ℝ => ∑ q ∈ Q, S q * eChar (α * (q : ℝ))) := by
    induction Q using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert q₀ s hq₀ ih =>
      have hterm : Continuous (fun α : ℝ => S q₀ * eChar (α * (q₀ : ℝ))) :=
        (eChar_continuous _).const_mul _
      simp_rw [Finset.sum_insert hq₀]
      exact hterm.add ih
  exact (hcont.norm).pow 2

/-! ### Part I: Spectral, Frequency-Integral, Reciprocity, and Wide-Matrix Bridges -/

/-- Exact frequency-integral representation of the cofactor second moment `Q_tot`. -/
theorem gram_tot_eq_frequency_integral
    (N : ℕ) (A Mbox Kbox : Finset ℕ) (Q : Finset ℤ)
    (ν β : ℕ → ℂ) (V : ℝ)
    (hA_pos : ∀ a ∈ A, 0 < a)
    (hQ_cov : ∀ a ∈ A, ∀ m ∈ Mbox, ∀ n ∈ Kbox,
      ((a : ℤ) ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ))) →
      (((N : ℤ) - (m : ℤ) * (n : ℤ)) / (a : ℤ)) ∈ Q) :
    let S : ℤ → ℂ := fun q =>
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
        if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0;
    let T : ℕ → ℝ → ℂ := fun a α =>
      ∑ m ∈ Mbox, ∑ n ∈ Kbox,
        if ((a : ℤ) ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ))) then
          ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
        else 0;
    let F : ℝ → ℂ := fun α =>
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, eChar (α * ((N : ℝ) / (a : ℝ))) * T a α;
    ∑ q ∈ Q, ‖S q‖ ^ 2 = ∫ α in (0 : ℝ)..1, (‖F α‖ ^ 2 : ℝ) := by
  intro S T F
  have hF_eq : ∀ α : ℝ, F α = ∑ q ∈ Q, S q * eChar (α * (q : ℝ)) := by
    intro α
    dsimp only [F, T, S]
    have hRHS :
        ∑ q ∈ Q, ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          ((V⁻¹ : ℝ) : ℂ) *
            (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
            eChar (α * (q : ℝ)) =
        ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox, ∑ q ∈ Q,
          ((V⁻¹ : ℝ) : ℂ) *
            (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
            eChar (α * (q : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Finset.sum_comm]
    have hLHS :
        ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          ((V⁻¹ : ℝ) : ℂ) * (eChar (α * ((N : ℝ) / (a : ℝ))) *
            (if (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) then
              ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
            else 0)) =
        ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox, ∑ q ∈ Q,
          ((V⁻¹ : ℝ) : ℂ) *
            (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
            eChar (α * (q : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      have ha_pos : 0 < a := hA_pos a ha
      have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have ha_rne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      refine Finset.sum_congr rfl ?_
      intro m hm
      refine Finset.sum_congr rfl ?_
      intro n hn
      by_cases hdvd : (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ)
      · set q0 : ℤ := ((N : ℤ) - (m : ℤ) * (n : ℤ)) / (a : ℤ)
        have hq0_mem : q0 ∈ Q := hQ_cov a ha m hm n hn hdvd
        have hq0_mul : (a : ℤ) * q0 = (N : ℤ) - (m : ℤ) * (n : ℤ) :=
          Int.mul_ediv_cancel' hdvd
        have hcond : ∀ q : ℤ,
            ((m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ)) ↔ q = q0 := by
          intro q
          constructor
          · intro h
            have h1 : (a : ℤ) * q = (a : ℤ) * q0 := by linarith
            exact mul_left_cancel₀ ha_ne h1
          · intro h; subst h; linarith
        have hq0_real : (q0 : ℝ) = ((N : ℝ) - (m : ℝ) * (n : ℝ)) / (a : ℝ) := by
          have h1 : ((a : ℤ) * q0 : ℤ) = (N : ℤ) - (m : ℤ) * (n : ℤ) := hq0_mul
          have h2 : ((a : ℝ) * (q0 : ℝ)) = (N : ℝ) - (m : ℝ) * (n : ℝ) := by
            exact_mod_cast h1
          field_simp [ha_rne]
          linarith
        have hphase : eChar (α * ((N : ℝ) / (a : ℝ))) *
            eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ))) = eChar (α * (q0 : ℝ)) := by
          rw [← eChar_add, hq0_real]
          congr 1
          ring
        simp only [hdvd, ↓reduceIte]
        have hsum_q :
            ∑ q ∈ Q, ((V⁻¹ : ℝ) : ℂ) *
              (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
              eChar (α * (q : ℝ)) =
            ((V⁻¹ : ℝ) : ℂ) * (ν m * β n) * eChar (α * (q0 : ℝ)) := by
          have hrew : ∀ q ∈ Q,
              ((V⁻¹ : ℝ) : ℂ) *
                (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
                eChar (α * (q : ℝ)) =
              if q = q0 then ((V⁻¹ : ℝ) : ℂ) * (ν m * β n) * eChar (α * (q0 : ℝ)) else 0 := by
            intro q _
            by_cases hq : q = q0
            · subst hq; simp [(hcond q0).mpr rfl]
            · simp [hq, mt (hcond q).mp hq]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' Q q0]
          simp [hq0_mem]
        rw [hsum_q, ← hphase]
        ring
      · simp only [hdvd, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero ?_
        intro q _
        have hne : (m : ℤ) * (n : ℤ) + (a : ℤ) * q ≠ (N : ℤ) := by
          intro h
          apply hdvd
          refine ⟨q, ?_⟩
          linarith
        simp [hne]
    have hL0 :
        ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, eChar (α * ((N : ℝ) / (a : ℝ))) *
          ∑ m ∈ Mbox, ∑ n ∈ Kbox,
            (if (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) then
              ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
            else 0) =
        ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          ((V⁻¹ : ℝ) : ℂ) * (eChar (α * ((N : ℝ) / (a : ℝ))) *
            (if (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) then
              ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
            else 0)) := by
      simp_rw [Finset.mul_sum]
    have hR0 :
        ∑ q ∈ Q, ((V⁻¹ : ℝ) : ℂ) *
          (∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
            if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
          eChar (α * (q : ℝ)) =
        ∑ q ∈ Q, ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          ((V⁻¹ : ℝ) : ℂ) *
            (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
            eChar (α * (q : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, eChar (α * ((N : ℝ) / (a : ℝ))) *
        ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          (if (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) then
            ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
          else 0)
        = ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
            ((V⁻¹ : ℝ) : ℂ) * (eChar (α * ((N : ℝ) / (a : ℝ))) *
              (if (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) then
                ν m * β n * eChar (-α * (((m : ℝ) * (n : ℝ)) / (a : ℝ)))
              else 0)) := hL0
      _ = ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox, ∑ q ∈ Q,
            ((V⁻¹ : ℝ) : ℂ) *
              (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
              eChar (α * (q : ℝ)) := hLHS
      _ = ∑ q ∈ Q, ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
            ((V⁻¹ : ℝ) : ℂ) *
              (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
              eChar (α * (q : ℝ)) := hRHS.symm
      _ = ∑ q ∈ Q, ((V⁻¹ : ℝ) : ℂ) *
            (∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
              if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then ν m * β n else 0) *
            eChar (α * (q : ℝ)) := hR0.symm
  simp_rw [hF_eq]
  exact (finite_parseval_int Q S).symm

/-- Wide-matrix `L²` lower-bound obstruction (`μ < ρ` implies `|K| / |Q| = N^{ρ - μ}`). -/
theorem wide_matrix_l2_lower_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (Q : Finset ι) (K : Finset κ) (F : ι → κ → ℂ) (hQ : Q.Nonempty) :
    ∃ β : κ → ℂ,
      (∑ n ∈ K, ‖β n‖ ^ 2 ≤ (K.card : ℝ)) ∧
      ((K.card : ℝ) / (Q.card : ℝ)) * (∑ q ∈ Q, ∑ n ∈ K, ‖F q n‖ ^ 2) ≤
        ∑ q ∈ Q, ‖∑ n ∈ K, F q n * β n‖ ^ 2 := by
  let rowSq : ι → ℝ := fun q => ∑ n ∈ K, ‖F q n‖ ^ 2
  obtain ⟨q0, hq0_mem, hq0_max⟩ := Finset.exists_max_image Q rowSq hQ
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  have havg : (∑ q ∈ Q, rowSq q) / (Q.card : ℝ) ≤ rowSq q0 := by
    rw [div_le_iff₀ hQ_pos]
    calc ∑ q ∈ Q, rowSq q
        ≤ ∑ _q ∈ Q, rowSq q0 := Finset.sum_le_sum (fun q hq => hq0_max q hq)
      _ = (Q.card : ℝ) * rowSq q0 := by simp [Finset.sum_const]
      _ = rowSq q0 * (Q.card : ℝ) := mul_comm _ _
  by_cases hzero : rowSq q0 = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · have hsum0 : ∑ q ∈ Q, rowSq q ≤ 0 := by
        calc ∑ q ∈ Q, rowSq q ≤ ∑ _q ∈ Q, rowSq q0 :=
              Finset.sum_le_sum (fun q hq => hq0_max q hq)
          _ = 0 := by simp [hzero]
      have hsum_nn : 0 ≤ ∑ q ∈ Q, rowSq q :=
        Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun n _ => sq_nonneg _))
      have hEq : ∑ q ∈ Q, rowSq q = 0 := le_antisymm hsum0 hsum_nn
      simp [rowSq] at hEq
      simp [hEq]
  · have hr_pos : 0 < rowSq q0 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun n _ => sq_nonneg _)) (Ne.symm hzero)
    let c : ℝ := Real.sqrt ((K.card : ℝ) / rowSq q0)
    let β : κ → ℂ := fun n => (c : ℂ) * star (F q0 n)
    refine ⟨β, ?_, ?_⟩
    · have hβnorm : ∑ n ∈ K, ‖β n‖ ^ 2 = (K.card : ℝ) := by
        have h1 : ∀ n ∈ K, ‖β n‖ ^ 2 = c ^ 2 * ‖F q0 n‖ ^ 2 := by
          intro n _
          simp only [β, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
            mul_pow, sq_abs]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have hc2 : c ^ 2 = (K.card : ℝ) / rowSq q0 :=
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hr_pos.le)
        rw [hc2]
        exact div_mul_cancel₀ _ hr_pos.ne'
      exact hβnorm.le
    · have hsingle :
          (K.card : ℝ) * rowSq q0 ≤ ‖∑ n ∈ K, F q0 n * β n‖ ^ 2 := by
        have hinner : ∑ n ∈ K, F q0 n * β n = ((c * rowSq q0 : ℝ) : ℂ) := by
          have h1 : ∀ n ∈ K, F q0 n * β n = (c : ℂ) * ((‖F q0 n‖ ^ 2 : ℝ) : ℂ) := by
            intro n _
            simp only [β]
            have hmc : F q0 n * star (F q0 n) = ((‖F q0 n‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.mul_conj']
              push_cast
              rfl
            calc F q0 n * ((c : ℂ) * star (F q0 n))
                = (c : ℂ) * (F q0 n * star (F q0 n)) := by ring
              _ = (c : ℂ) * ((‖F q0 n‖ ^ 2 : ℝ) : ℂ) := by rw [hmc]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
          simp [rowSq]
        rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        have hc2 : c ^ 2 = (K.card : ℝ) / rowSq q0 :=
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hr_pos.le)
        rw [hc2]
        have : (K.card : ℝ) / rowSq q0 * rowSq q0 ^ 2 = (K.card : ℝ) * rowSq q0 := by
          field_simp [hr_pos.ne']
        exact this.ge
      have hterm : ‖∑ n ∈ K, F q0 n * β n‖ ^ 2 ≤ ∑ q ∈ Q, ‖∑ n ∈ K, F q n * β n‖ ^ 2 :=
        Finset.single_le_sum (f := fun q => ‖∑ n ∈ K, F q n * β n‖ ^ 2)
          (fun q _ => sq_nonneg _) hq0_mem
      calc ((K.card : ℝ) / (Q.card : ℝ)) * (∑ q ∈ Q, ∑ n ∈ K, ‖F q n‖ ^ 2)
          = (K.card : ℝ) * ((∑ q ∈ Q, rowSq q) / (Q.card : ℝ)) := by ring
        _ ≤ (K.card : ℝ) * rowSq q0 :=
            mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
        _ ≤ ‖∑ n ∈ K, F q0 n * β n‖ ^ 2 := hsingle
        _ ≤ ∑ q ∈ Q, ‖∑ n ∈ K, F q n * β n‖ ^ 2 := hterm

/-- Major-arc / Siegel-zero character-spike obstruction on cofactors `d ∣ q`. -/
theorem character_cofactor_spike_lower_bound
    (N : ℕ) (d : ℤ) (χ : ℤ → ℂ)
    (hχ_mul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hχ_per : ∀ x k : ℤ, χ (x - d * k) = χ x)
    (hχ_N : ‖χ (N : ℤ)‖ = 1)
    (A Mbox Kbox : Finset ℕ) (Q : Finset ℤ) (V : ℝ) :
    let Sχ : ℤ → ℂ := fun q =>
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
        if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then χ m * χ n else 0;
    let Sctrl : ℤ → ℝ := fun q =>
      V⁻¹ * ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
        if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then (1 : ℝ) else 0;
    ∑ q ∈ Q.filter (fun q => d ∣ q), (Sctrl q) ^ 2 ≤ ∑ q ∈ Q, ‖Sχ q‖ ^ 2 := by
  intro Sχ Sctrl
  have hpoint : ∀ q ∈ Q.filter (fun q => d ∣ q), (Sctrl q) ^ 2 = ‖Sχ q‖ ^ 2 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨k, rfl⟩
    have hsum :
        ∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          (if (m : ℤ) * (n : ℤ) + (a : ℤ) * (d * k) = (N : ℤ) then χ m * χ n else 0) =
        χ (N : ℤ) * ((∑ a ∈ A, ∑ m ∈ Mbox, ∑ n ∈ Kbox,
          if (m : ℤ) * (n : ℤ) + (a : ℤ) * (d * k) = (N : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases h : (m : ℤ) * (n : ℤ) + (a : ℤ) * (d * k) = (N : ℤ)
      · simp only [h, ↓reduceIte, Complex.ofReal_one, mul_one]
        have hmn : (m : ℤ) * (n : ℤ) = (N : ℤ) - d * ((a : ℤ) * k) := by linarith
        rw [← hχ_mul, hmn, hχ_per]
      · simp [h]
    dsimp only [Sχ, Sctrl]
    rw [hsum]
    rw [norm_mul, norm_mul, hχ_N, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, sq_abs]
  calc ∑ q ∈ Q.filter (fun q => d ∣ q), (Sctrl q) ^ 2
      = ∑ q ∈ Q.filter (fun q => d ∣ q), ‖Sχ q‖ ^ 2 := Finset.sum_congr rfl hpoint
    _ ≤ ∑ q ∈ Q, ‖Sχ q‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)

/-- Frobenius domination of complex bilinear forms: `|β* G β| ≤ ‖β‖₂² · ‖G‖_F`. -/
theorem bilinear_form_le_l2_mul_frobenius {κ : Type*} [DecidableEq κ]
    (K : Finset κ) (G : κ → κ → ℂ) (β : κ → ℂ) :
    ‖∑ n ∈ K, ∑ s ∈ K, star (β n) * G n s * β s‖ ≤
      (∑ n ∈ K, ‖β n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ∑ s ∈ K, ‖G n s‖ ^ 2) := by
  have htri :
      ‖∑ n ∈ K, ∑ s ∈ K, star (β n) * G n s * β s‖ ≤
        ∑ p ∈ K ×ˢ K, (‖β p.1‖ * ‖β p.2‖) * ‖G p.1 p.2‖ := by
    rw [← Finset.sum_product']
    calc ‖∑ p ∈ K ×ˢ K, star (β p.1) * G p.1 p.2 * β p.2‖
        ≤ ∑ p ∈ K ×ˢ K, ‖star (β p.1) * G p.1 p.2 * β p.2‖ := norm_sum_le _ _
      _ = ∑ p ∈ K ×ˢ K, (‖β p.1‖ * ‖β p.2‖) * ‖G p.1 p.2‖ := by
          refine Finset.sum_congr rfl ?_
          intro p _
          simp only [norm_mul, norm_star]
          ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (K ×ˢ K)
    (fun p : κ × κ => ‖β p.1‖ * ‖β p.2‖) (fun p : κ × κ => ‖G p.1 p.2‖)
  have hβprod : ∑ p ∈ K ×ˢ K, (‖β p.1‖ * ‖β p.2‖) ^ 2 = (∑ n ∈ K, ‖β n‖ ^ 2) ^ 2 := by
    rw [Finset.sum_product]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hGprod : ∑ p ∈ K ×ˢ K, ‖G p.1 p.2‖ ^ 2 = ∑ n ∈ K, ∑ s ∈ K, ‖G n s‖ ^ 2 := by
    rw [Finset.sum_product]
  rw [hβprod, hGprod] at hcs
  have hnonneg : 0 ≤ ∑ p ∈ K ×ˢ K, (‖β p.1‖ * ‖β p.2‖) * ‖G p.1 p.2‖ :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have hβnn : 0 ≤ ∑ n ∈ K, ‖β n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hsqrt :
      ∑ p ∈ K ×ˢ K, (‖β p.1‖ * ‖β p.2‖) * ‖G p.1 p.2‖ ≤
        (∑ n ∈ K, ‖β n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ∑ s ∈ K, ‖G n s‖ ^ 2) := by
    rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hβnn, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  exact htri.trans hsqrt

/-- Positive backtracking lower bound for the fourth moment `Tr((A A*)^2)`. -/
theorem backtracking_fourth_moment_lower {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (A : ι → ι → ℂ) :
    (∑ u ∈ S, ∑ v ∈ S, ‖A u v‖ ^ 2) ^ 2 ≤
      (S.card : ℝ) * ∑ u ∈ S, ∑ w ∈ S, ‖∑ v ∈ S, A u v * star (A w v)‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun u => ∑ v ∈ S, ‖A u v‖ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hdiag : ∀ u ∈ S,
      (∑ v ∈ S, ‖A u v‖ ^ 2) ^ 2 ≤ ∑ w ∈ S, ‖∑ v ∈ S, A u v * star (A w v)‖ ^ 2 := by
    intro u hu
    have hself : ‖∑ v ∈ S, A u v * star (A u v)‖ ^ 2 = (∑ v ∈ S, ‖A u v‖ ^ 2) ^ 2 := by
      have h1 : ∑ v ∈ S, A u v * star (A u v) = ((∑ v ∈ S, ‖A u v‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [RCLike.star_def, Complex.mul_conj']
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hself]
    exact Finset.single_le_sum (f := fun w => ‖∑ v ∈ S, A u v * star (A w v)‖ ^ 2)
      (fun w _ => sq_nonneg _) hu
  calc (∑ u ∈ S, ∑ v ∈ S, ‖A u v‖ ^ 2) ^ 2
      ≤ (S.card : ℝ) * ∑ u ∈ S, (∑ v ∈ S, ‖A u v‖ ^ 2) ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ u ∈ S, ∑ w ∈ S, ‖∑ v ∈ S, A u v * star (A w v)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiag) (Nat.cast_nonneg _)

/-- Exact modular reciprocity phase identity for coprime positive integers `m, r`. -/
theorem modular_reciprocity_exp (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) (m_inv r_inv h : ℤ)
    (hm_inv : (r : ℤ) ∣ (m : ℤ) * m_inv - 1)
    (hr_inv : (m : ℤ) ∣ (r : ℤ) * r_inv - 1) :
    eChar ((h : ℝ) * (m_inv : ℝ) / (r : ℝ)) *
      eChar ((h : ℝ) * (r_inv : ℝ) / (m : ℝ)) =
      eChar ((h : ℝ) / ((m : ℝ) * (r : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdiv_r : (r : ℤ) ∣ (m : ℤ) * m_inv + (r : ℤ) * r_inv - 1 := by
    have : (m : ℤ) * m_inv + (r : ℤ) * r_inv - 1 =
        ((m : ℤ) * m_inv - 1) + (r : ℤ) * r_inv := by ring
    rw [this]
    exact dvd_add hm_inv (dvd_mul_right _ _)
  have hdiv_m : (m : ℤ) ∣ (m : ℤ) * m_inv + (r : ℤ) * r_inv - 1 := by
    have : (m : ℤ) * m_inv + (r : ℤ) * r_inv - 1 =
        (m : ℤ) * m_inv + ((r : ℤ) * r_inv - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_right _ _) hr_inv
  have hcop_z : IsCoprime (m : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdiv_mr : (m : ℤ) * (r : ℤ) ∣ (m : ℤ) * m_inv + (r : ℤ) * r_inv - 1 :=
    hcop_z.mul_dvd hdiv_m hdiv_r
  rcases hdiv_mr with ⟨k, hk⟩
  have hk_real :
      (h : ℝ) * (m_inv : ℝ) / (r : ℝ) + (h : ℝ) * (r_inv : ℝ) / (m : ℝ) =
        (h : ℝ) / ((m : ℝ) * (r : ℝ)) + ((h * k : ℤ) : ℝ) := by
    have hk_r : ((m : ℝ) * (m_inv : ℝ) + (r : ℝ) * (r_inv : ℝ) - 1) =
        (m : ℝ) * (r : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    push_cast
    field_simp [hm_ne, hr_ne]
    linear_combination (h : ℝ) * hk_r
  rw [← eChar_add, hk_real, eChar_add, eChar_int, mul_one]

/-! ### Part II: `K_{2,2}` Inclusion-Exclusion, 2-Frequency Parseval, and Cramer Rigidity -/

/-- Exact `K_{2,2}` inclusion-exclusion identity for `a₁ ≠ a₂, a₃ ≠ a₄` fourth moments. -/
theorem off_diag_quad_inclusion_exclusion {α : Type*} [DecidableEq α]
    (A : Finset α) (M : α → α → ℂ) :
    ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
      (if a₁ ≠ a₂ ∧ a₃ ≠ a₄ then M a₁ a₃ * star (M a₂ a₄) else 0) =
    (((‖∑ a₁ ∈ A, ∑ a₃ ∈ A, M a₁ a₃‖ ^ 2
        - ∑ a₁ ∈ A, ‖∑ a₃ ∈ A, M a₁ a₃‖ ^ 2
        - ∑ a₃ ∈ A, ‖∑ a₁ ∈ A, M a₁ a₃‖ ^ 2
        + ∑ a₁ ∈ A, ∑ a₃ ∈ A, ‖M a₁ a₃‖ ^ 2 : ℝ) : ℂ)) := by
  have hnormsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := by
    intro z
    rw [← Complex.mul_conj', RCLike.star_def]
  have h1 : ((‖∑ a₁ ∈ A, ∑ a₃ ∈ A, M a₁ a₃‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A, M a₁ a₃ * star (M a₂ a₄) := by
    rw [Complex.ofReal_pow, hnormsq, star_sum]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a₁ _
    rw [Finset.sum_comm]
  have h2 : ((∑ a₁ ∈ A, ‖∑ a₃ ∈ A, M a₁ a₃‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
        if a₁ = a₂ then M a₁ a₃ * star (M a₂ a₄) else 0 := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro a₁ ha₁
    rw [hnormsq, star_sum, Finset.sum_mul]
    have hcollapse :
        ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A, (if a₁ = a₂ then M a₁ a₃ * star (M a₂ a₄) else 0) =
          ∑ a₃ ∈ A, ∑ a₄ ∈ A, M a₁ a₃ * star (M a₁ a₄) := by
      have hrew : ∀ a₂ ∈ A,
          (∑ a₃ ∈ A, ∑ a₄ ∈ A, if a₁ = a₂ then M a₁ a₃ * star (M a₂ a₄) else 0) =
            if a₁ = a₂ then ∑ a₃ ∈ A, ∑ a₄ ∈ A, M a₁ a₃ * star (M a₂ a₄) else 0 := by
        intro a₂ _
        by_cases h : a₁ = a₂ <;> simp [h]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq A a₁]
      simp [ha₁]
    rw [hcollapse]
    refine Finset.sum_congr rfl ?_
    intro a₃ _
    rw [Finset.mul_sum]
  have h3 : ((∑ a₃ ∈ A, ‖∑ a₁ ∈ A, M a₁ a₃‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
        if a₃ = a₄ then M a₁ a₃ * star (M a₂ a₄) else 0 := by
    have hL :
        ((∑ a₃ ∈ A, ‖∑ a₁ ∈ A, M a₁ a₃‖ ^ 2 : ℝ) : ℂ) =
          ∑ a₃ ∈ A, ∑ a₁ ∈ A, ∑ a₂ ∈ A, M a₁ a₃ * star (M a₂ a₃) := by
      push_cast
      refine Finset.sum_congr rfl ?_
      intro a₃ _
      rw [hnormsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a₁ _
      rw [Finset.mul_sum]
    have hR :
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
          (if a₃ = a₄ then M a₁ a₃ * star (M a₂ a₄) else 0) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, M a₁ a₃ * star (M a₂ a₃) := by
      refine Finset.sum_congr rfl ?_
      intro a₁ _
      refine Finset.sum_congr rfl ?_
      intro a₂ _
      refine Finset.sum_congr rfl ?_
      intro a₃ ha₃
      rw [Finset.sum_ite_eq A a₃]
      simp [ha₃]
    rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a₁ _
    rw [Finset.sum_comm]
  have h4 : ((∑ a₁ ∈ A, ∑ a₃ ∈ A, ‖M a₁ a₃‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
        if a₁ = a₂ ∧ a₃ = a₄ then M a₁ a₃ * star (M a₂ a₄) else 0 := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro a₁ ha₁
    have hrew : ∀ a₂ ∈ A,
        (∑ a₃ ∈ A, ∑ a₄ ∈ A, if a₁ = a₂ ∧ a₃ = a₄ then M a₁ a₃ * star (M a₂ a₄) else 0) =
          if a₁ = a₂ then ∑ a₃ ∈ A, M a₁ a₃ * star (M a₂ a₃) else 0 := by
      intro a₂ _
      by_cases h : a₁ = a₂
      · subst h
        simp only [true_and, ↓reduceIte]
        refine Finset.sum_congr rfl ?_
        intro a₃ ha₃
        rw [Finset.sum_ite_eq A a₃]
        simp [ha₃]
      · simp [h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq A a₁]
    simp only [ha₁, ↓reduceIte]
    refine Finset.sum_congr rfl ?_
    intro a₃ _
    exact hnormsq (M a₁ a₃)
  simp only [Complex.ofReal_add, Complex.ofReal_sub]
  rw [h1, h2, h3, h4]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a₁ _
  refine Finset.sum_congr rfl ?_
  intro a₂ _
  refine Finset.sum_congr rfl ?_
  intro a₃ _
  refine Finset.sum_congr rfl ?_
  intro a₄ _
  by_cases h12 : a₁ = a₂ <;> by_cases h34 : a₃ = a₄ <;> simp [h12, h34]

/-- Immediate consequence of `K_{2,2}` inclusion-exclusion: `Tr(G_off^2) ≤ Tr(G_tot^2) + Tr(G_diag^2)`. -/
theorem off_diag_quad_re_le_tot_add_diag {α : Type*} [DecidableEq α]
    (A : Finset α) (M : α → α → ℂ) :
    (∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
      (if a₁ ≠ a₂ ∧ a₃ ≠ a₄ then M a₁ a₃ * star (M a₂ a₄) else 0)).re ≤
      ‖∑ a₁ ∈ A, ∑ a₃ ∈ A, M a₁ a₃‖ ^ 2 + ∑ a₁ ∈ A, ∑ a₃ ∈ A, ‖M a₁ a₃‖ ^ 2 := by
  rw [off_diag_quad_inclusion_exclusion, Complex.ofReal_re]
  have h2 : 0 ≤ ∑ a₁ ∈ A, ‖∑ a₃ ∈ A, M a₁ a₃‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ ∑ a₃ ∈ A, ‖∑ a₁ ∈ A, M a₁ a₃‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- Exact 2-frequency Parseval identity for `Tr(G_tot^2)`. -/
theorem trace_gram_tot_eq_two_freq_integral
    (Q : Finset ℤ) (K : Finset ℕ) (F : ℤ → ℕ → ℂ) :
    let Fhat : ℕ → ℝ → ℂ := fun n α => ∑ q ∈ Q, F q n * eChar (α * (q : ℝ));
    let S : ℝ → ℝ → ℂ := fun α₁ α₂ => ∑ n ∈ K, Fhat n α₁ * star (Fhat n α₂);
    ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ‖∑ n ∈ K, F q₁ n * star (F q₂ n)‖ ^ 2 =
      ∫ α₁ in (0 : ℝ)..1, (∫ α₂ in (0 : ℝ)..1, (‖S α₁ α₂‖ ^ 2 : ℝ)) := by
  intro Fhat S
  have hinner : ∀ α₁ : ℝ,
      ∫ α₂ in (0 : ℝ)..1, (‖S α₁ α₂‖ ^ 2 : ℝ) =
        ∑ q₂ ∈ Q, ‖∑ q₁ ∈ Q, (∑ n ∈ K, F q₁ n * star (F q₂ n)) * eChar (α₁ * (q₁ : ℝ))‖ ^ 2 := by
    intro α₁
    let c : ℤ → ℂ := fun q₂ =>
      ∑ q₁ ∈ Q, (∑ n ∈ K, F q₁ n * star (F q₂ n)) * eChar (α₁ * (q₁ : ℝ))
    have hS_conj : ∀ α₂ : ℝ,
        star (S α₁ α₂) = ∑ q₂ ∈ Q, star (c q₂) * eChar (α₂ * (q₂ : ℝ)) := by
      intro α₂
      have hS_eq : S α₁ α₂ = ∑ q₂ ∈ Q, c q₂ * eChar (-(α₂ * (q₂ : ℝ))) := by
        dsimp only [S, Fhat, c]
        have h1 : ∀ n ∈ K,
            (∑ q₁ ∈ Q, F q₁ n * eChar (α₁ * (q₁ : ℝ))) *
              star (∑ q₂ ∈ Q, F q₂ n * eChar (α₂ * (q₂ : ℝ))) =
            ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
              (F q₁ n * star (F q₂ n)) * eChar (α₁ * (q₁ : ℝ)) * eChar (-(α₂ * (q₂ : ℝ))) := by
          intro n _
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro q₁ _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro q₂ _
          rw [star_mul', star_eChar]
          ring
        rw [Finset.sum_congr rfl h1]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := K) (t := Q)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro q₂ _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro q₁ _
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hS_eq, star_sum]
      refine Finset.sum_congr rfl ?_
      intro q₂ _
      rw [star_mul', star_eChar, neg_neg]
    have hnorm_eq : ∀ α₂ : ℝ,
        (‖S α₁ α₂‖ ^ 2 : ℝ) = ‖∑ q₂ ∈ Q, star (c q₂) * eChar (α₂ * (q₂ : ℝ))‖ ^ 2 := by
      intro α₂
      rw [← hS_conj α₂, norm_star]
    simp_rw [hnorm_eq]
    rw [finite_parseval_int Q (fun q₂ => star (c q₂))]
    refine Finset.sum_congr rfl ?_
    intro q₂ _
    rw [norm_star]
  simp_rw [hinner]
  have hsum_int_gen : ∀ (R : Finset ℤ) (g : ℤ → ℝ → ℝ),
      (∀ q₂ ∈ R, IntervalIntegrable (g q₂) MeasureTheory.volume 0 1) →
      ∫ α₁ in (0 : ℝ)..1, (∑ q₂ ∈ R, g q₂ α₁) = ∑ q₂ ∈ R, ∫ α₁ in (0 : ℝ)..1, g q₂ α₁ := by
    intro R g hg
    induction R using Finset.induction_on with
    | empty => simp
    | @insert j t hjt ih =>
      have hj := hg j (Finset.mem_insert_self j t)
      have ht : ∀ q₂ ∈ t, IntervalIntegrable (g q₂) MeasureTheory.volume 0 1 :=
        fun q₂ hq₂ => hg q₂ (Finset.mem_insert_of_mem hq₂)
      have htsum : IntervalIntegrable (fun x => ∑ q₂ ∈ t, g q₂ x) MeasureTheory.volume 0 1 := by
        have h1 := IntervalIntegrable.sum t ht
        have hfun : (∑ q₂ ∈ t, g q₂) = fun x => ∑ q₂ ∈ t, g q₂ x := by
          funext x; simp [Finset.sum_apply]
        rwa [hfun] at h1
      simp_rw [Finset.sum_insert hjt]
      rw [intervalIntegral.integral_add hj htsum, ih ht]
  rw [hsum_int_gen Q]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro q₂ _
    exact (finite_parseval_int Q (fun q₁ => ∑ n ∈ K, F q₁ n * star (F q₂ n))).symm
  · intro q₂ _
    exact (continuous_trig_norm_sq Q (fun q₁ => ∑ n ∈ K, F q₁ n * star (F q₂ n))).intervalIntegrable 0 1

/-- Same-pair uniqueness rigidity (`sameP_off = 0` when `|q₂ - q₁| < lcm n s`). -/
theorem same_pair_uniqueness_rigidity
    (N p₁ p₂ n s : ℕ) (m₁ r₁ m₂ r₂ q₁ q₂ : ℤ)
    (hcop1 : Nat.Coprime n p₁) (hcop2 : Nat.Coprime s p₂)
    (heq1 : m₁ * (n : ℤ) + (p₁ : ℤ) * q₁ = (N : ℤ))
    (heq2 : r₁ * (s : ℤ) + (p₂ : ℤ) * q₁ = (N : ℤ))
    (heq3 : m₂ * (n : ℤ) + (p₁ : ℤ) * q₂ = (N : ℤ))
    (heq4 : r₂ * (s : ℤ) + (p₂ : ℤ) * q₂ = (N : ℤ))
    (hlt : |q₂ - q₁| < ((Nat.lcm n s : ℕ) : ℤ)) :
    q₁ = q₂ ∧ (0 < n → m₁ = m₂) ∧ (0 < s → r₁ = r₂) := by
  have hdvd_n : (n : ℤ) ∣ q₂ - q₁ := by
    have hmul : (n : ℤ) ∣ (p₁ : ℤ) * (q₂ - q₁) := by
      refine ⟨m₁ - m₂, ?_⟩
      linarith
    exact (Nat.isCoprime_iff_coprime.mpr hcop1).dvd_of_dvd_mul_left hmul
  have hdvd_s : (s : ℤ) ∣ q₂ - q₁ := by
    have hmul : (s : ℤ) ∣ (p₂ : ℤ) * (q₂ - q₁) := by
      refine ⟨r₁ - r₂, ?_⟩
      linarith
    exact (Nat.isCoprime_iff_coprime.mpr hcop2).dvd_of_dvd_mul_left hmul
  have hdvd_lcm_nat : Nat.lcm n s ∣ (q₂ - q₁).natAbs := by
    have h1 : n ∣ (q₂ - q₁).natAbs := Int.natCast_dvd.mp hdvd_n
    have h2 : s ∣ (q₂ - q₁).natAbs := Int.natCast_dvd.mp hdvd_s
    exact Nat.lcm_dvd h1 h2
  have hq_eq : q₁ = q₂ := by
    by_contra hne
    have hdiff_ne : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hle_nat : Nat.lcm n s ≤ (q₂ - q₁).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hdvd_lcm_nat
    have hle : ((Nat.lcm n s : ℕ) : ℤ) ≤ |q₂ - q₁| := by
      have h1 : ((Nat.lcm n s : ℕ) : ℤ) ≤ ((q₂ - q₁).natAbs : ℤ) := by exact_mod_cast hle_nat
      rwa [Int.natCast_natAbs] at h1
    linarith
  refine ⟨hq_eq, ?_, ?_⟩
  · intro hn
    subst hq_eq
    have hn_ne : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul : (m₁ - m₂) * (n : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact absurd h0 hn_ne
  · intro hs
    subst hq_eq
    have hs_ne : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
    have hmul : (r₁ - r₂) * (s : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact absurd h0 hs_ne

/-- Exact 8-variable Cramer determinant uniqueness for `2 × 2` off-diagonal systems. -/
theorem cramer_determinant_uniqueness
    (N p₁ p₂ p₃ p₄ m₁ r₁ m₂ r₂ n s n' s' : ℤ)
    (h1 : p₂ * m₁ * n - p₁ * r₁ * s = (p₂ - p₁) * N)
    (h2 : p₄ * m₂ * n - p₃ * r₂ * s = (p₄ - p₃) * N)
    (h1' : p₂ * m₁ * n' - p₁ * r₁ * s' = (p₂ - p₁) * N)
    (h2' : p₄ * m₂ * n' - p₃ * r₂ * s' = (p₄ - p₃) * N) :
    let Δ : ℤ := p₁ * p₄ * m₂ * r₁ - p₂ * p₃ * m₁ * r₂;
    Δ * n = N * (p₁ * r₁ * (p₄ - p₃) - p₃ * r₂ * (p₂ - p₁)) ∧
    Δ * s = N * (p₂ * m₁ * (p₄ - p₃) - p₄ * m₂ * (p₂ - p₁)) ∧
    (Δ ≠ 0 → n = n' ∧ s = s') := by
  intro Δ
  have hn : Δ * n = N * (p₁ * r₁ * (p₄ - p₃) - p₃ * r₂ * (p₂ - p₁)) := by
    dsimp only [Δ]; linear_combination p₁ * r₁ * h2 - p₃ * r₂ * h1
  have hs : Δ * s = N * (p₂ * m₁ * (p₄ - p₃) - p₄ * m₂ * (p₂ - p₁)) := by
    dsimp only [Δ]; linear_combination p₂ * m₁ * h2 - p₄ * m₂ * h1
  refine ⟨hn, hs, ?_⟩
  intro hΔ
  have hn' : Δ * n' = N * (p₁ * r₁ * (p₄ - p₃) - p₃ * r₂ * (p₂ - p₁)) := by
    dsimp only [Δ]; linear_combination p₁ * r₁ * h2' - p₃ * r₂ * h1'
  have hs' : Δ * s' = N * (p₂ * m₁ * (p₄ - p₃) - p₄ * m₂ * (p₂ - p₁)) := by
    dsimp only [Δ]; linear_combination p₂ * m₁ * h2' - p₄ * m₂ * h1'
  exact ⟨mul_left_cancel₀ hΔ (hn.trans hn'.symm), mul_left_cancel₀ hΔ (hs.trans hs'.symm)⟩

/-- Divisor-conductor (`f ∣ N`) minor-arc migration invariance obstruction. -/
theorem divisor_conductor_minor_arc_migration
    (N : ℕ) (f : ℤ) (hfN : f ∣ (N : ℤ))
    (χ : ℤ → ℂ) (ω : ℂ)
    (hχ_mul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hχ_per : ∀ x k : ℤ, χ (x + f * k) = χ x)
    (hω_norm : ‖ω‖ = 1)
    (hneg_norm : ‖χ (-1)‖ = 1)
    (A Mbox Kbox : Finset ℕ) (V : ℝ)
    (hχ_A : ∀ a ∈ A, χ (a : ℤ) = ω)
    (hχ_K : ∀ n ∈ Kbox, ‖χ (n : ℤ)‖ = 1)
    (q₁ q₂ : ℤ) (hq₁ : ‖χ q₁‖ = 1) (hq₂ : ‖χ q₂‖ = 1) :
    let Fχ : ℤ → ℕ → ℂ := fun q n =>
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, ∑ m ∈ Mbox,
        if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then χ (m : ℤ) else 0;
    let F1 : ℤ → ℕ → ℂ := fun q n =>
      ((V⁻¹ : ℝ) : ℂ) * ∑ a ∈ A, ∑ m ∈ Mbox,
        if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then (1 : ℂ) else 0;
    (∑ n ∈ Kbox, Fχ q₁ n * star (Fχ q₂ n)) =
      (χ q₁ * star (χ q₂)) * (∑ n ∈ Kbox, F1 q₁ n * star (F1 q₂ n)) ∧
    ‖∑ n ∈ Kbox, Fχ q₁ n * star (Fχ q₂ n)‖ ^ 2 =
      ‖∑ n ∈ Kbox, F1 q₁ n * star (F1 q₂ n)‖ ^ 2 := by
  intro Fχ F1
  rcases hfN with ⟨tN, htN⟩
  have hunit_mul_star : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := by
    intro z hz
    rw [RCLike.star_def, Complex.mul_conj', hz]
    simp
  have hF_fac : ∀ (q : ℤ) (n : ℕ), n ∈ Kbox →
      Fχ q n = (χ (-1) * ω * χ q * star (χ (n : ℤ))) * F1 q n := by
    intro q n hn
    have hnn : χ (n : ℤ) * star (χ (n : ℤ)) = 1 := hunit_mul_star _ (hχ_K n hn)
    dsimp only [Fχ, F1]
    have hinner :
        ∑ a ∈ A, ∑ m ∈ Mbox,
          (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then χ (m : ℤ) else 0) =
        (χ (-1) * ω * χ q * star (χ (n : ℤ))) *
          ∑ a ∈ A, ∑ m ∈ Mbox,
            (if (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ) then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      by_cases h : (m : ℤ) * (n : ℤ) + (a : ℤ) * q = (N : ℤ)
      · simp only [h, ↓reduceIte, mul_one]
        have hmn : (m : ℤ) * (n : ℤ) = (-1) * ((a : ℤ) * q) + f * tN := by linarith
        have hχmn : χ (m : ℤ) * χ (n : ℤ) = χ (-1) * ω * χ q := by
          rw [← hχ_mul, hmn, hχ_per, hχ_mul, hχ_mul, hχ_A a ha, mul_assoc]
        calc χ (m : ℤ)
            = χ (m : ℤ) * (χ (n : ℤ) * star (χ (n : ℤ))) := by rw [hnn, mul_one]
          _ = (χ (m : ℤ) * χ (n : ℤ)) * star (χ (n : ℤ)) := by ring
          _ = (χ (-1) * ω * χ q) * star (χ (n : ℤ)) := by rw [hχmn]
          _ = χ (-1) * ω * χ q * star (χ (n : ℤ)) := by ring
      · simp [h]
    rw [hinner]
    ring
  have hprod :
      ∑ n ∈ Kbox, Fχ q₁ n * star (Fχ q₂ n) =
        (χ q₁ * star (χ q₂)) * ∑ n ∈ Kbox, F1 q₁ n * star (F1 q₂ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [hF_fac q₁ n hn, hF_fac q₂ n hn]
    have hneg1 : χ (-1) * star (χ (-1)) = 1 := hunit_mul_star _ hneg_norm
    have hω1 : ω * star ω = 1 := hunit_mul_star _ hω_norm
    have hn1 : star (χ (n : ℤ)) * χ (n : ℤ) = 1 := by
      rw [mul_comm]; exact hunit_mul_star _ (hχ_K n hn)
    simp only [star_mul, star_star]
    linear_combination
      (ω * star ω * (star (χ ↑n) * χ ↑n) * (χ q₁ * star (χ q₂) * (F1 q₁ n * star (F1 q₂ n)))) * hneg1 +
      ((star (χ ↑n) * χ ↑n) * (χ q₁ * star (χ q₂) * (F1 q₁ n * star (F1 q₂ n)))) * hω1 +
      (χ q₁ * star (χ q₂) * (F1 q₁ n * star (F1 q₂ n))) * hn1
  refine ⟨hprod, ?_⟩
  rw [hprod, norm_mul, norm_mul, hq₁, norm_star, hq₂]
  ring

/-! ### Part III: Linear Frequency Split, Diagonal Multiplicity, and Minor-Arc Obstructions -/

/-- Exact linear frequency split of the total Gram quadratic form into major and minor arcs. -/
theorem linear_frequency_split_gram {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Finset ι) (K : Finset κ) (Q : Finset ℤ)
    (Fp : ι → ℤ → κ → ℂ) (v : κ → ℂ) (wMaj : ℝ → ℝ)
    (hMajInt : IntervalIntegrable
      (fun α : ℝ => wMaj α * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 1) :
    (∑ q ∈ Q, ‖∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n‖ ^ 2) =
      (∫ α in (0 : ℝ)..1,
        wMaj α * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2) +
      (∫ α in (0 : ℝ)..1,
        (1 - wMaj α) * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2) := by
  let S : ℤ → ℂ := fun q => ∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n
  have hTotInt : IntervalIntegrable
      (fun α : ℝ => ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_trig_norm_sq Q S).intervalIntegrable 0 1
  have hMinInt : IntervalIntegrable
      (fun α : ℝ => (1 - wMaj α) * ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 1 := by
    have hsub : (fun α : ℝ => (1 - wMaj α) * ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2) =
        (fun α : ℝ => ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2 -
          wMaj α * ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2) := by
      funext α; ring
    rw [hsub]
    exact hTotInt.sub hMajInt
  rw [← intervalIntegral.integral_add hMajInt hMinInt]
  have hadd : (fun α : ℝ =>
        wMaj α * ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2 +
        (1 - wMaj α) * ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2) =
      (fun α : ℝ => ‖∑ q ∈ Q, S q * eChar (α * (q : ℝ))‖ ^ 2) := by
    funext α; ring
  rw [hadd]
  exact (finite_parseval_int Q S).symm

/-- Exact two-sided PSD sandwich and triangle bound `|v* G_off v| ≤ v* G_𝔐 v + v* G_𝔪 v + v* G_diag v`. -/
theorem off_diag_quad_abs_le_major_minor_diag {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Finset ι) (K : Finset κ) (Q : Finset ℤ)
    (Fp : ι → ℤ → κ → ℂ) (v : κ → ℂ) (wMaj : ℝ → ℝ)
    (hw0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wMaj α)
    (hw1 : ∀ α ∈ Set.Icc (0 : ℝ) 1, wMaj α ≤ 1)
    (hMajInt : IntervalIntegrable
      (fun α : ℝ => wMaj α * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 1) :
    let tot := ∑ q ∈ Q, ‖∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n‖ ^ 2;
    let diag := ∑ p ∈ P, ∑ q ∈ Q, ‖∑ n ∈ K, Fp p q n * v n‖ ^ 2;
    let maj := ∫ α in (0 : ℝ)..1,
      wMaj α * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2;
    let mn := ∫ α in (0 : ℝ)..1,
      (1 - wMaj α) * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2;
    -diag ≤ tot - diag ∧ tot - diag ≤ maj + mn ∧ |tot - diag| ≤ maj + mn + diag := by
  intro tot diag maj mn
  have hsplit : tot = maj + mn :=
    linear_frequency_split_gram P K Q Fp v wMaj hMajInt
  have htot_nn : 0 ≤ tot :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdiag_nn : 0 ≤ diag :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hmaj_nn : 0 ≤ maj := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro α hα
    exact mul_nonneg (hw0 α hα) (sq_nonneg _)
  have hmin_nn : 0 ≤ mn := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro α hα
    exact mul_nonneg (sub_nonneg.mpr (hw1 α hα)) (sq_nonneg _)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- Restricted Dirichlet convolution `(ν * v)(u) = ∑_{m ∈ M, n ∈ K, m n = u} ν(m) v(n)`. -/
def dirConv (M K : Finset ℕ) (ν v : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ m ∈ M, ∑ n ∈ K, if m * n = u then ν m * v n else 0

/-- Exact Dirichlet-convolution prime-shift identity `∑_n F(q, n) v(n) = V⁻¹ ∑_{p ∈ P} (ν * v)(N - p q)`. -/
theorem cofactor_sum_eq_dirichlet_conv_prime_shift
    (M K P : Finset ℕ) (N q : ℕ) (ν v : ℕ → ℂ) (V : ℂ)
    (hbound : ∀ p ∈ P, p * q ≤ N) :
    (∑ n ∈ K, (V⁻¹ * ∑ p ∈ P, ∑ m ∈ M, if m * n + p * q = N then ν m else 0) * v n) =
      V⁻¹ * ∑ p ∈ P, dirConv M K ν v (N - p * q) := by
  have h1 : ∀ n ∈ K,
      (V⁻¹ * ∑ p ∈ P, ∑ m ∈ M, if m * n + p * q = N then ν m else 0) * v n =
      V⁻¹ * ∑ p ∈ P, ∑ m ∈ M, if m * n = N - p * q then ν m * v n else 0 := by
    intro n _
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    have hpq : p * q ≤ N := hbound p hp
    have hiff : m * n + p * q = N ↔ m * n = N - p * q := by omega
    by_cases h : m * n = N - p * q
    · have h' : m * n + p * q = N := hiff.mpr h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' : ¬(m * n + p * q = N) := fun hc => h (hiff.mp hc)
      simp only [h', ↓reduceIte, zero_mul]
      simp only [h, ↓reduceIte]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold dirConv
  rw [Finset.sum_comm]

/-- Cauchy-Schwarz ceiling `v* G_tot v ≤ |P| · v* G_diag v`. -/
theorem tot_quad_le_card_mul_diag {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (Q : Finset ℤ) (g : ι → ℤ → ℂ) :
    (∑ q ∈ Q, ‖∑ p ∈ P, g p q‖ ^ 2) ≤
      (P.card : ℝ) * ∑ p ∈ P, ∑ q ∈ Q, ‖g p q‖ ^ 2 := by
  have hpoint : ∀ q ∈ Q,
      ‖∑ p ∈ P, g p q‖ ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, ‖g p q‖ ^ 2 := by
    intro q _
    have htri : ‖∑ p ∈ P, g p q‖ ≤ ∑ p ∈ P, ‖g p q‖ := norm_sum_le P (fun p => g p q)
    have hsq : ‖∑ p ∈ P, g p q‖ ^ 2 ≤ (∑ p ∈ P, ‖g p q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ p ∈ P, (1 : ℝ) * ‖g p q‖) ^ 2 ≤
        (∑ _p ∈ P, (1 : ℝ) ^ 2) * (∑ p ∈ P, ‖g p q‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => ‖g p q‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hsq.trans hcs
  calc (∑ q ∈ Q, ‖∑ p ∈ P, g p q‖ ^ 2)
      ≤ ∑ q ∈ Q, ((P.card : ℝ) * ∑ p ∈ P, ‖g p q‖ ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = (P.card : ℝ) * ∑ q ∈ Q, ∑ p ∈ P, ‖g p q‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (P.card : ℝ) * ∑ p ∈ P, ∑ q ∈ Q, ‖g p q‖ ^ 2 := by
        rw [Finset.sum_comm]

/-- Exact unconditional diagonal bound via divisor multiplicity `B = ⌊1/ρ⌋`. -/
theorem diag_quad_le_multiplicity_conv_l2
    (P Q : Finset ℕ) (N B : ℕ) (a : ℕ → ℂ) (V : ℝ)
    (hV : 0 < V)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hpq : ∀ p ∈ P, ∀ q ∈ Q, p * q ≤ N)
    (hmult : ∀ u ∈ Finset.range (N + 1), (P.filter (fun p => p ∣ N - u)).card ≤ B) :
    (∑ p ∈ P, ∑ q ∈ Q, ‖((V : ℂ)⁻¹) * a (N - p * q)‖ ^ 2) ≤
      ((B : ℝ) / V ^ 2) * ∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2 := by
  have hnorm : ∀ p ∈ P, ∀ q ∈ Q,
      ‖((V : ℂ)⁻¹) * a (N - p * q)‖ ^ 2 = (1 / V ^ 2) * ‖a (N - p * q)‖ ^ 2 := by
    intro p _ q _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le, mul_pow, inv_pow, one_div]
  have hstep1 :
      (∑ p ∈ P, ∑ q ∈ Q, ‖((V : ℂ)⁻¹) * a (N - p * q)‖ ^ 2) =
        (1 / V ^ 2) * ∑ p ∈ P, ∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q hq
    exact hnorm p hp q hq
  rw [hstep1]
  have hinner : ∀ p ∈ P,
      (∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2) ≤
        ∑ u ∈ Finset.range (N + 1), if p ∣ N - u then ‖a u‖ ^ 2 else 0 := by
    intro p hp
    have hinj : Set.InjOn (fun q => N - p * q) (Q : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 : p * q₁ ≤ N := hpq p hp q₁ hq₁
      have h2 : p * q₂ ≤ N := hpq p hp q₂ hq₂
      have hmul : p * q₁ = p * q₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (hPpos p hp) hmul
    have hmap : (∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2) =
        ∑ u ∈ Q.image (fun q => N - p * q), ‖a u‖ ^ 2 := by
      rw [Finset.sum_image hinj]
    rw [hmap]
    have hsub : Q.image (fun q => N - p * q) ⊆
        (Finset.range (N + 1)).filter (fun u => p ∣ N - u) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
      have hle : p * q ≤ N := hpq p hp q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hsubeq : N - (N - p * q) = p * q := by omega
      rw [hsubeq]
      exact ⟨q, rfl⟩
    calc ∑ u ∈ Q.image (fun q => N - p * q), ‖a u‖ ^ 2
        ≤ ∑ u ∈ (Finset.range (N + 1)).filter (fun u => p ∣ N - u), ‖a u‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ u ∈ Finset.range (N + 1), if p ∣ N - u then ‖a u‖ ^ 2 else 0 := by
          rw [Finset.sum_filter]
  have hsum_le :
      (∑ p ∈ P, ∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2) ≤
        (B : ℝ) * ∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2 := by
    calc (∑ p ∈ P, ∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2)
        ≤ ∑ p ∈ P, ∑ u ∈ Finset.range (N + 1), if p ∣ N - u then ‖a u‖ ^ 2 else 0 :=
          Finset.sum_le_sum hinner
      _ = ∑ u ∈ Finset.range (N + 1), ∑ p ∈ P, if p ∣ N - u then ‖a u‖ ^ 2 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ u ∈ Finset.range (N + 1), ((P.filter (fun p => p ∣ N - u)).card : ℝ) * ‖a u‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.range (N + 1), (B : ℝ) * ‖a u‖ ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro u hu
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult u hu) (sq_nonneg _)
      _ = (B : ℝ) * ∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2 := by
          rw [← Finset.mul_sum]
  have hinv_nn : 0 ≤ (1 / V ^ 2 : ℝ) := by positivity
  calc (1 / V ^ 2) * ∑ p ∈ P, ∑ q ∈ Q, ‖a (N - p * q)‖ ^ 2
      ≤ (1 / V ^ 2) * ((B : ℝ) * ∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hinv_nn
    _ = ((B : ℝ) / V ^ 2) * ∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2 := by ring

/-- Sparse-comb obstruction proving `‖T_𝔪‖²_{ℓ²(u) → L²(𝔪)} ≥ meas(𝔪) · |P| / V²`. -/
theorem sparse_comb_kernel_lower_bound
    (P : Finset ℕ) (N q₀ : ℕ) (V : ℝ)
    (hV : 0 < V)
    (hq₀ : 0 < q₀)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hpq : ∀ p ∈ P, p * q₀ ≤ N)
    (hnocross : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ∣ p₂ * q₀ → p₁ = p₂) :
    let a : ℕ → ℂ := fun u => if u ∈ P.image (fun p => N - p * q₀) then 1 else 0;
    let K : ℝ → ℕ → ℂ := fun α u =>
      (V : ℂ)⁻¹ * ∑ p ∈ P, if p ∣ N - u then eChar (α * (((N - u) / p : ℕ) : ℝ)) else 0;
    (∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2) = (P.card : ℝ) ∧
    (∀ α : ℝ, ∑ u ∈ Finset.range (N + 1), a u * K α u =
      ((P.card : ℂ) / (V : ℂ)) * eChar (α * (q₀ : ℝ))) ∧
    (∀ α : ℝ, ‖∑ u ∈ Finset.range (N + 1), a u * K α u‖ ^ 2 =
      ((P.card : ℝ) / V ^ 2) * (∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2)) := by
  intro a K
  have hinj : Set.InjOn (fun p => N - p * q₀) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : p₁ * q₀ ≤ N := hpq p₁ hp₁
    have h2 : p₂ * q₀ ≤ N := hpq p₂ hp₂
    have hmul : p₁ * q₀ = p₂ * q₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right hq₀ hmul
  have hsub : P.image (fun p => N - p * q₀) ⊆ Finset.range (N + 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    have h1 : p * q₀ ≤ N := hpq p hp
    exact Finset.mem_range.mpr (by omega)
  have hnorm_a : (∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2) = (P.card : ℝ) := by
    have h1 : (∑ u ∈ Finset.range (N + 1), ‖a u‖ ^ 2) =
        ∑ u ∈ Finset.range (N + 1), if u ∈ P.image (fun p => N - p * q₀) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases hu : u ∈ P.image (fun p => N - p * q₀)
      · simp only [a, hu, ↓reduceIte, norm_one, one_pow]
      · simp only [a, hu, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
    rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun u => u ∈ P.image (fun p => N - p * q₀)) =
        P.image (fun p => N - p * q₀) := by
      ext u
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hu => hsub hu
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injOn hinj]
  have hTa : ∀ α : ℝ, ∑ u ∈ Finset.range (N + 1), a u * K α u =
      ((P.card : ℂ) / (V : ℂ)) * eChar (α * (q₀ : ℝ)) := by
    intro α
    have h1 : (∑ u ∈ Finset.range (N + 1), a u * K α u) =
        ∑ u ∈ Finset.range (N + 1), if u ∈ P.image (fun p => N - p * q₀) then K α u else 0 := by
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases hu : u ∈ P.image (fun p => N - p * q₀)
      · simp only [a, hu, ↓reduceIte, one_mul]
      · simp only [a, hu, ↓reduceIte, zero_mul]
    rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun u => u ∈ P.image (fun p => N - p * q₀)) =
        P.image (fun p => N - p * q₀) := by
      ext u
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hu => hsub hu
    rw [hfilt, Finset.sum_image hinj]
    have hterm : ∀ p₂ ∈ P, K α (N - p₂ * q₀) = (V : ℂ)⁻¹ * eChar (α * (q₀ : ℝ)) := by
      intro p₂ hp₂
      dsimp only [K]
      congr 1
      have hsubeq : N - (N - p₂ * q₀) = p₂ * q₀ := by
        have := hpq p₂ hp₂; omega
      rw [hsubeq]
      have hinner : ∀ p₁ ∈ P,
          (if p₁ ∣ p₂ * q₀ then eChar (α * ((p₂ * q₀ / p₁ : ℕ) : ℝ)) else 0) =
          (if p₁ = p₂ then eChar (α * (q₀ : ℝ)) else 0) := by
        intro p₁ hp₁
        by_cases heq : p₁ = p₂
        · subst heq
          have hdvd : p₁ ∣ p₁ * q₀ := ⟨q₀, rfl⟩
          have hdiv : p₁ * q₀ / p₁ = q₀ := Nat.mul_div_cancel_left q₀ (hPpos p₁ hp₁)
          simp [hdvd, hdiv]
        · have hndvd : ¬(p₁ ∣ p₂ * q₀) := fun hd => heq (hnocross p₁ hp₁ p₂ hp₂ hd)
          simp [heq, hndvd]
      rw [Finset.sum_congr rfl hinner]
      simp [hp₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  refine ⟨hnorm_a, hTa, ?_⟩
  intro α
  rw [hTa α, hnorm_a, norm_mul, norm_eChar, mul_one, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hV.le, div_pow]
  ring

/-- The `f = 2^j ∣ 2^k` biased-set minor-arc migration trap on `N = 2^k`. -/
theorem power_of_two_divisor_conductor_trap
    (k j : ℕ) (hjk : j ≤ k)
    (χ : ℤ → ℂ) (ω : ℂ)
    (hmul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hper : ∀ x y : ℤ, ((2 ^ j : ℕ) : ℤ) ∣ (x - y) → χ x = χ y)
    (hunit_neg : ‖χ (-1)‖ = 1)
    (hunit_ω : ‖ω‖ = 1)
    (hunit_odd : ∀ x : ℤ, ¬((2 : ℤ) ∣ x) → ‖χ x‖ = 1)
    (A M K : Finset ℤ) (v₁ : ℤ → ℂ)
    (hA : ∀ p ∈ A, χ p = ω)
    (q : ℤ) (hq_odd : ¬((2 : ℤ) ∣ q)) :
    let cχ := ∑ p ∈ A, ∑ m ∈ M, ∑ n ∈ K,
      if m * n + p * q = ((2 ^ k : ℕ) : ℤ) then χ m * (χ n * v₁ n) else 0;
    let c1 := ∑ p ∈ A, ∑ m ∈ M, ∑ n ∈ K,
      if m * n + p * q = ((2 ^ k : ℕ) : ℤ) then v₁ n else 0;
    cχ = (χ (-1) * ω * χ q) * c1 ∧ ‖cχ‖ ^ 2 = ‖c1‖ ^ 2 := by
  intro cχ c1
  have h2dvd : ((2 ^ j : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hjk
  have hfac : cχ = (χ (-1) * ω * χ q) * c1 := by
    dsimp only [cχ, c1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases heq : m * n + p * q = ((2 ^ k : ℕ) : ℤ)
    · simp only [heq, ↓reduceIte]
      have hdiff : ((2 ^ j : ℕ) : ℤ) ∣ (m * n - (-1) * (p * q)) := by
        have hrew : m * n - (-1) * (p * q) = ((2 ^ k : ℕ) : ℤ) := by linarith
        rw [hrew]
        exact h2dvd
      have hχeq : χ (m * n) = χ ((-1) * (p * q)) := hper _ _ hdiff
      rw [hmul, hmul, hmul, hA p hp] at hχeq
      calc χ m * (χ n * v₁ n)
          = (χ m * χ n) * v₁ n := by ring
        _ = (χ (-1) * (ω * χ q)) * v₁ n := by rw [hχeq]
        _ = (χ (-1) * ω * χ q) * v₁ n := by ring
    · simp only [heq, ↓reduceIte, mul_zero]
  refine ⟨hfac, ?_⟩
  rw [hfac, norm_mul, norm_mul, norm_mul, hunit_neg, hunit_ω, hunit_odd q hq_odd]
  ring

/-- Single-divisor `n ∣ N` column compression and exact `1/n`-periodicity in frequency. -/
theorem single_divisor_column_compression
    (N n : ℕ) (hn : 0 < n) (hnN : n ∣ N)
    (P M : Finset ℕ) (ν : ℕ → ℂ) (Q : Finset ℤ)
    (hcop : ∀ p ∈ P, Nat.Coprime p n) :
    let Fn : ℤ → ℂ := fun q =>
      ∑ p ∈ P, ∑ m ∈ M, if (m : ℤ) * (n : ℤ) + (p : ℤ) * q = (N : ℤ) then ν m else 0;
    (∀ q : ℤ, ¬((n : ℤ) ∣ q) → Fn q = 0) ∧
    (∀ α : ℝ, ∀ a : ℤ,
      (∑ q ∈ Q, Fn q * eChar ((α + (a : ℝ) / (n : ℝ)) * (q : ℝ))) =
        ∑ q ∈ Q, Fn q * eChar (α * (q : ℝ))) := by
  intro Fn
  have hsupp : ∀ q : ℤ, ¬((n : ℤ) ∣ q) → Fn q = 0 := by
    intro q hndvd
    dsimp only [Fn]
    refine Finset.sum_eq_zero ?_
    intro p hp
    refine Finset.sum_eq_zero ?_
    intro m _
    have hne : (m : ℤ) * (n : ℤ) + (p : ℤ) * q ≠ (N : ℤ) := by
      intro heq
      have hnN_z : (n : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hnN
      have hpq_dvd : (n : ℤ) ∣ (p : ℤ) * q := by
        have hrew : (p : ℤ) * q = (N : ℤ) - (m : ℤ) * (n : ℤ) := by linarith
        rw [hrew]
        exact dvd_sub hnN_z ⟨(m : ℤ), by ring⟩
      have hcop_z : IsCoprime (n : ℤ) (p : ℤ) :=
        ((hcop p hp).symm).isCoprime
      exact hndvd (hcop_z.dvd_of_dvd_mul_left hpq_dvd)
    simp [hne]
  refine ⟨hsupp, ?_⟩
  intro α a
  refine Finset.sum_congr rfl ?_
  intro q _
  by_cases hdvd : (n : ℤ) ∣ q
  · rcases hdvd with ⟨k, rfl⟩
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have harg : (α + (a : ℝ) / (n : ℝ)) * (((n : ℤ) * k : ℤ) : ℝ) =
        α * (((n : ℤ) * k : ℤ) : ℝ) + ((a * k : ℤ) : ℝ) := by
      push_cast
      field_simp [hn_ne]
    rw [harg, eChar_add, eChar_int, mul_one]
  · rw [hsupp q hdvd, zero_mul, zero_mul]

/-- Exact balanced Type-II convolution identity `(μ * μ)(u) = λ(u) · τ^{sf}_{M, K}(u)`. -/
theorem moebius_square_eq_liouville_sf
    (M K : Finset ℕ) (moeb liouv : ℕ → ℂ)
    (hliouv : ∀ a b : ℕ, liouv (a * b) = liouv a * liouv b)
    (hmoeb : ∀ x : ℕ, moeb x = 0 ∨ moeb x = liouv x)
    (u : ℕ) :
    dirConv M K moeb moeb u =
      liouv u * (((M ×ˢ K).filter (fun p => p.1 * p.2 = u ∧ moeb p.1 ≠ 0 ∧ moeb p.2 ≠ 0)).card : ℂ) := by
  unfold dirConv
  rw [← Finset.sum_product']
  have hterm : ∀ p ∈ M ×ˢ K,
      (if p.1 * p.2 = u then moeb p.1 * moeb p.2 else 0) =
      (if p.1 * p.2 = u ∧ moeb p.1 ≠ 0 ∧ moeb p.2 ≠ 0 then liouv u else 0) := by
    intro p _
    by_cases heq : p.1 * p.2 = u
    · rcases hmoeb p.1 with h1 | h1 <;> rcases hmoeb p.2 with h2 | h2
      · simp [heq, h1, h2]
      · simp [heq, h1]
      · simp [heq, h2]
      · by_cases hn1 : moeb p.1 = 0
        · simp [heq, hn1]
        · by_cases hn2 : moeb p.2 = 0
          · simp [heq, hn2]
          · have hcond : p.1 * p.2 = u ∧ moeb p.1 ≠ 0 ∧ moeb p.2 ≠ 0 := ⟨heq, hn1, hn2⟩
            rw [ite_eq_left_iff.mpr (fun hc => absurd heq hc),
                ite_eq_left_iff.mpr (fun hc => absurd hcond hc), h1, h2, ← hliouv, heq]
    · simp [heq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `L²` Gram bound implies `L¹` level-of-distribution bound via Cauchy-Schwarz. -/
theorem tot_quad_implies_level_of_distribution_l1
    (Q : Finset ℤ) (c : ℤ → ℂ) :
    (∑ q ∈ Q, ‖c q‖) ≤ Real.sqrt (Q.card : ℝ) * Real.sqrt (∑ q ∈ Q, ‖c q‖ ^ 2) := by
  have hcs : (∑ q ∈ Q, (1 : ℝ) * ‖c q‖) ^ 2 ≤
      (∑ _q ∈ Q, (1 : ℝ) ^ 2) * (∑ q ∈ Q, ‖c q‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℝ)) (fun q => ‖c q‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg Q.card)]
  exact Real.le_sqrt_of_sq_le hcs

end GoldbachCircleToolkit.BalancedMinorArcGram
