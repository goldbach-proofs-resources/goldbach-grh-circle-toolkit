/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BalancedMinorArcGramKit

open scoped BigOperators
open Complex Real MeasureTheory
open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.BalancedMinorArcGram

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the linear frequency split, PSD sandwich, and `L² → L¹`
level-of-distribution implication on a general multiplier Gram form. -/
theorem balancedMinorArcLinearSplitDemo {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Finset ι) (K : Finset κ) (Q : Finset ℤ)
    (Fp : ι → ℤ → κ → ℂ) (v : κ → ℂ) (wMaj : ℝ → ℝ)
    (hw0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wMaj α)
    (hw1 : ∀ α ∈ Set.Icc (0 : ℝ) 1, wMaj α ≤ 1)
    (hMajInt : IntervalIntegrable
      (fun α : ℝ => wMaj α * ‖∑ q ∈ Q, (∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n) * eChar (α * (q : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 1) :
    let c : ℤ → ℂ := fun q => ∑ p ∈ P, ∑ n ∈ K, Fp p q n * v n;
    let tot := ∑ q ∈ Q, ‖c q‖ ^ 2;
    let diag := ∑ p ∈ P, ∑ q ∈ Q, ‖∑ n ∈ K, Fp p q n * v n‖ ^ 2;
    let maj := ∫ α in (0 : ℝ)..1, wMaj α * ‖∑ q ∈ Q, c q * eChar (α * (q : ℝ))‖ ^ 2;
    let mn := ∫ α in (0 : ℝ)..1, (1 - wMaj α) * ‖∑ q ∈ Q, c q * eChar (α * (q : ℝ))‖ ^ 2;
    |tot - diag| ≤ maj + mn + diag ∧
    (∑ q ∈ Q, ‖c q‖) ≤ Real.sqrt (Q.card : ℝ) * Real.sqrt (maj + mn) := by
  intro c tot diag maj mn
  have h1 := off_diag_quad_abs_le_major_minor_diag P K Q Fp v wMaj hw0 hw1 hMajInt
  have hsplit := linear_frequency_split_gram P K Q Fp v wMaj hMajInt
  have hl1 := tot_quad_implies_level_of_distribution_l1 Q c
  refine ⟨h1.2.2, ?_⟩
  simpa only [c, hsplit] using hl1

/-- End-to-end demo combining the `K_{2,2}` inclusion-exclusion bound, 2-frequency Parseval
identity, and Frobenius domination of bilinear forms. -/
theorem balancedMinorArcCramerAndFrobeniusDemo
    (A : Finset ℕ) (M : ℕ → ℕ → ℂ) (Q : Finset ℤ) (K : Finset ℕ)
    (F : ℤ → ℕ → ℂ) (G : ℕ → ℕ → ℂ) (β : ℕ → ℂ) :
    (∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ a₃ ∈ A, ∑ a₄ ∈ A,
      (if a₁ ≠ a₂ ∧ a₃ ≠ a₄ then M a₁ a₃ * star (M a₂ a₄) else 0)).re ≤
      ‖∑ a₁ ∈ A, ∑ a₃ ∈ A, M a₁ a₃‖ ^ 2 + ∑ a₁ ∈ A, ∑ a₃ ∈ A, ‖M a₁ a₃‖ ^ 2 ∧
    ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ‖∑ n ∈ K, F q₁ n * star (F q₂ n)‖ ^ 2 =
      ∫ α₁ in (0 : ℝ)..1,
        (∫ α₂ in (0 : ℝ)..1,
          (‖∑ n ∈ K, (∑ q ∈ Q, F q n * eChar (α₁ * (q : ℝ))) *
            star (∑ q ∈ Q, F q n * eChar (α₂ * (q : ℝ)))‖ ^ 2 : ℝ)) ∧
    ‖∑ n ∈ K, ∑ s ∈ K, star (β n) * G n s * β s‖ ≤
      (∑ n ∈ K, ‖β n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ∑ s ∈ K, ‖G n s‖ ^ 2) :=
  ⟨off_diag_quad_re_le_tot_add_diag A M,
   trace_gram_tot_eq_two_freq_integral Q K F,
   bilinear_form_le_l2_mul_frobenius K G β⟩

/-- End-to-end demo combining the sparse-comb kernel obstruction, the `f = 2^j ∣ 2^k`
minor-arc migration trap, and the single-divisor `n ∣ N` periodicity obstruction. -/
theorem balancedMinorArcObstructionsDemo
    (P M : Finset ℕ) (N q₀ n : ℕ) (V : ℝ) (ν : ℕ → ℂ) (Q : Finset ℤ)
    (hV : 0 < V) (hq₀ : 0 < q₀) (hn : 0 < n) (hnN : n ∣ N)
    (hPpos : ∀ p ∈ P, 0 < p)
    (hpq : ∀ p ∈ P, p * q₀ ≤ N)
    (hnocross : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ∣ p₂ * q₀ → p₁ = p₂)
    (hcop : ∀ p ∈ P, Nat.Coprime p n)
    (α : ℝ) (a : ℤ) :
    let comb : ℕ → ℂ := fun u => if u ∈ P.image (fun p => N - p * q₀) then 1 else 0;
    let ker : ℝ → ℕ → ℂ := fun t u =>
      (V : ℂ)⁻¹ * ∑ p ∈ P, if p ∣ N - u then eChar (t * (((N - u) / p : ℕ) : ℝ)) else 0;
    let Fn : ℤ → ℂ := fun q =>
      ∑ p ∈ P, ∑ m ∈ M, if (m : ℤ) * (n : ℤ) + (p : ℤ) * q = (N : ℤ) then ν m else 0;
    ‖∑ u ∈ Finset.range (N + 1), comb u * ker α u‖ ^ 2 =
      ((P.card : ℝ) / V ^ 2) * (∑ u ∈ Finset.range (N + 1), ‖comb u‖ ^ 2) ∧
    (∑ q ∈ Q, Fn q * eChar ((α + (a : ℝ) / (n : ℝ)) * (q : ℝ))) =
      ∑ q ∈ Q, Fn q * eChar (α * (q : ℝ)) :=
  ⟨(sparse_comb_kernel_lower_bound P N q₀ V hV hq₀ hPpos hpq hnocross).2.2 α,
   (single_divisor_column_compression N n hn hnN P M ν Q hcop).2 α a⟩

end GoldbachCircleToolkitExamples
