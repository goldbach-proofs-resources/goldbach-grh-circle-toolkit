/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib

/-!
# Adaptive-Cutoff Stability, Nonnegative Row Overlap Identities, and Capacity Concave Bounds

Elementary finite-sum inequalities governing adaptive parameter optimization inside positive
parts and same-row cancellation between two nonnegative sequences:

1. **Adaptive-cutoff `2E` stability**:
   * `inf'_sub_abs_le` and `ref_sub_inf'_le_two_mul`: if a finite family `q` approximates a
     target `r` uniformly within `ε`, then `|inf' q - r| ≤ ε` and `0 ≤ q a₀ - inf' q ≤ 2 * ε`.
   * `sum_posPart_adaptive_inf_bound` and `sum_posPart_target_vs_inf_bound`: summing
     rowwise positive parts over arbitrary per-row, per-order adaptive choices improves the
     positive-part loss over any fixed reference choice by at most `2 * E`, and stays within
     `E` of the true target loss, where `E = ∑ s, ∑ j, ε s j`.
2. **Rowwise overlap identity, harmonic lower bound, and capacity concave bound**:
   * `sum_posPart_sub_eq_sub_overlap`: `∑ s, max 0 (E s - O s) = ∑ s, E s - ∑ s, min (E s) (O s)`.
   * `harmonic_le_min` and `sum_harmonic_le_overlap`: `E * O / (E + O) ≤ min E O` for `E, O ≥ 0`.
   * `four_mul_weighted_overlap_le_capacity` and `sum_posPart_sub_le_capacity_sqrt`:
     given rowwise capacities `E s + O s ≤ U s` (`E s, O s ≥ 0`, `0 < U s`), with
     `U = ∑ s, U s` and `Q = ∑ s, E s * O s / U s`, proves `4 * Q ≤ U`,
     `∑ s, max 0 (E s - O s) ≤ Real.sqrt (U * (U - 4 * Q))`, and when `0 < U`,
     `∑ s, max 0 (E s - O s) ≤ U * Real.sqrt (1 - 4 * Q / U)`.
3. **Two-row marginal-separation obstruction**:
   * `two_row_marginal_separation`: for any `E_tot, O_tot ≥ 0`, constructs two rows matching
     both global marginals with zero overlap and positive-part loss equal to `E_tot`, showing
     that positivity and global marginals alone cannot force any rowwise overlap.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators

noncomputable section

namespace GoldbachCircleToolkit.AdaptiveCutoffAndOverlap

/-! ### Part 1: Uniform approximation and adaptive-cutoff `2E` stability -/

private lemma abs_max_zero_sub_max_zero_le (x y : ℝ) :
    |max (0 : ℝ) x - max (0 : ℝ) y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · rcases le_total (0 : ℝ) y with hy | hy
    · rw [max_eq_right hy]
      have hx : x ≤ max (0 : ℝ) x := le_max_right 0 x
      have habs : y - x ≤ |x - y| := by
        rw [abs_sub_comm]; exact le_abs_self (y - x)
      linarith
    · rw [max_eq_left hy]
      have hx : (0 : ℝ) ≤ max (0 : ℝ) x := le_max_left 0 x
      linarith [abs_nonneg (x - y)]
  · rcases le_total (0 : ℝ) x with hx | hx
    · rw [max_eq_right hx]
      have hy : y ≤ max (0 : ℝ) y := le_max_right 0 y
      linarith [le_abs_self (x - y)]
    · rw [max_eq_left hx]
      have hy : (0 : ℝ) ≤ max (0 : ℝ) y := le_max_left 0 y
      linarith [abs_nonneg (x - y)]

/-- If every value `q a` on a nonempty finite set `A` lies within `ε` of `r`, then the
minimum `A.inf' hA q` also lies within `ε` of `r`. -/
theorem inf'_sub_abs_le {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (q : α → ℝ) (r ε : ℝ) (happrox : ∀ a ∈ A, |q a - r| ≤ ε) :
    |A.inf' hA q - r| ≤ ε := by
  rw [abs_le]
  constructor
  · have hle : ∀ a ∈ A, r - ε ≤ q a := fun a ha => by
      have := (abs_le.mp (happrox a ha)).1; linarith
    have hinf : r - ε ≤ A.inf' hA q := (Finset.le_inf'_iff hA q).mpr hle
    linarith
  · have ⟨a, ha⟩ := hA
    have hinf : A.inf' hA q ≤ q a := Finset.inf'_le q ha
    have hup := (abs_le.mp (happrox a ha)).2
    linarith

/-- If every value `q a` on a nonempty finite set `A` lies within `ε` of `r`, then for any
reference `a₀ ∈ A`, the adaptive improvement `q a₀ - A.inf' hA q` lies in `[0, 2 * ε]`. -/
theorem ref_sub_inf'_le_two_mul {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (q : α → ℝ) (r ε : ℝ) (happrox : ∀ a ∈ A, |q a - r| ≤ ε)
    {a₀ : α} (ha₀ : a₀ ∈ A) :
    0 ≤ q a₀ - A.inf' hA q ∧ q a₀ - A.inf' hA q ≤ 2 * ε := by
  have h1 : A.inf' hA q ≤ q a₀ := Finset.inf'_le q ha₀
  have hinf := abs_le.mp (inf'_sub_abs_le A hA q r ε happrox)
  have href := abs_le.mp (happrox a₀ ha₀)
  exact ⟨by linarith, by linarith⟩

/-- **Adaptive-cutoff `2E` bound for summed rowwise positive parts.**
Choosing an independent minimizing parameter `a ∈ A s j` for every row `s ∈ S` and order
`j ∈ J` reduces the positive-part loss relative to any fixed reference choice `a₀ s j` by at
least `0` and at most `2 * ∑ s ∈ S, ∑ j ∈ J, ε s j`. -/
theorem sum_posPart_adaptive_inf_bound
    {ι κ α : Type*} (S : Finset ι) (J : Finset κ)
    (A : ι → κ → Finset α) (hA : ∀ s j, (A s j).Nonempty)
    (H : ι → ℝ) (q : ι → κ → α → ℝ) (r ε : ι → κ → ℝ)
    (happrox : ∀ s ∈ S, ∀ j ∈ J, ∀ a ∈ A s j, |q s j a - r s j| ≤ ε s j)
    (a₀ : ι → κ → α) (ha₀ : ∀ s ∈ S, ∀ j ∈ J, a₀ s j ∈ A s j) :
    0 ≤ (∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, q s j (a₀ s j))) -
          (∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j))) ∧
    (∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, q s j (a₀ s j))) -
          (∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j))) ≤
      2 * ∑ s ∈ S, ∑ j ∈ J, ε s j := by
  have hrow : ∀ s ∈ S,
      0 ≤ max (0 : ℝ) (H s + ∑ j ∈ J, q s j (a₀ s j)) -
            max (0 : ℝ) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j)) ∧
      max (0 : ℝ) (H s + ∑ j ∈ J, q s j (a₀ s j)) -
            max (0 : ℝ) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j)) ≤
        2 * ∑ j ∈ J, ε s j := by
    intro s hs
    have hdiff_lo : 0 ≤ ∑ j ∈ J, (q s j (a₀ s j) - (A s j).inf' (hA s j) (q s j)) :=
      Finset.sum_nonneg fun j hj =>
        (ref_sub_inf'_le_two_mul (A s j) (hA s j) (q s j) (r s j) (ε s j)
          (happrox s hs j hj) (ha₀ s hs j hj)).1
    have hdiff_hi :
        ∑ j ∈ J, (q s j (a₀ s j) - (A s j).inf' (hA s j) (q s j)) ≤ 2 * ∑ j ∈ J, ε s j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        (ref_sub_inf'_le_two_mul (A s j) (hA s j) (q s j) (r s j) (ε s j)
          (happrox s hs j hj) (ha₀ s hs j hj)).2
    rw [Finset.sum_sub_distrib] at hdiff_lo hdiff_hi
    have hle : H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j) ≤
        H s + ∑ j ∈ J, q s j (a₀ s j) := by linarith
    have hmax_le : max (0 : ℝ) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j)) ≤
        max (0 : ℝ) (H s + ∑ j ∈ J, q s j (a₀ s j)) := max_le_max_left 0 hle
    have habs := abs_max_zero_sub_max_zero_le
      (H s + ∑ j ∈ J, q s j (a₀ s j)) (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j))
    have hpos_diff :
        0 ≤ (H s + ∑ j ∈ J, q s j (a₀ s j)) -
          (H s + ∑ j ∈ J, (A s j).inf' (hA s j) (q s j)) := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hmax_le), abs_of_nonneg hpos_diff] at habs
    exact ⟨sub_nonneg.mpr hmax_le, by linarith⟩
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun s hs => (hrow s hs).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => (hrow s hs).2

/-- **Target-versus-adaptive `E` bound.**
If `m s j` satisfies `|m s j - r s j| ≤ ε s j` for every `s ∈ S, j ∈ J`, then the summed
positive-part loss with `m` lies within `∑ s ∈ S, ∑ j ∈ J, ε s j` of the true target loss
`∑ s ∈ S, max 0 (H s + ∑ j ∈ J, r s j)`. -/
theorem sum_posPart_target_vs_approx_bound
    {ι κ : Type*} (S : Finset ι) (J : Finset κ)
    (H : ι → ℝ) (r m ε : ι → κ → ℝ)
    (happrox : ∀ s ∈ S, ∀ j ∈ J, |m s j - r s j| ≤ ε s j) :
    |(∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, r s j)) -
      (∑ s ∈ S, max (0 : ℝ) (H s + ∑ j ∈ J, m s j))| ≤
      ∑ s ∈ S, ∑ j ∈ J, ε s j := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ s ∈ S, (max (0 : ℝ) (H s + ∑ j ∈ J, r s j) -
        max (0 : ℝ) (H s + ∑ j ∈ J, m s j))|
      ≤ ∑ s ∈ S, |max (0 : ℝ) (H s + ∑ j ∈ J, r s j) -
          max (0 : ℝ) (H s + ∑ j ∈ J, m s j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, |(H s + ∑ j ∈ J, r s j) - (H s + ∑ j ∈ J, m s j)| := by
        refine Finset.sum_le_sum fun s _ => abs_max_zero_sub_max_zero_le _ _
    _ = ∑ s ∈ S, |∑ j ∈ J, (r s j - m s j)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_sub_distrib]
        congr 1
        ring
    _ ≤ ∑ s ∈ S, ∑ j ∈ J, |r s j - m s j| := by
        refine Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, ∑ j ∈ J, ε s j := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun j hj => ?_
        rw [abs_sub_comm]
        exact happrox s hs j hj

/-! ### Part 2: Overlap identity, harmonic lower bound, and capacity concave bound -/

/-- Exact scalar overlap identity: `max 0 (E - O) = E - min E O`. -/
theorem posPart_sub_eq_left_sub_min (E O : ℝ) :
    max (0 : ℝ) (E - O) = E - min E O := by
  rcases le_total E O with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- **Exact summed overlap identity.**
The total positive-part excess `∑ s, max 0 (E s - O s)` equals the total even mass
`∑ s, E s` minus the total same-row overlap `∑ s, min (E s) (O s)`. -/
theorem sum_posPart_sub_eq_sub_overlap {ι : Type*} (S : Finset ι) (E O : ι → ℝ) :
    (∑ s ∈ S, max (0 : ℝ) (E s - O s)) =
      (∑ s ∈ S, E s) - (∑ s ∈ S, min (E s) (O s)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => posPart_sub_eq_left_sub_min (E s) (O s)

/-- **Harmonic overlap lower bound.**
For `E, O ≥ 0`, `E * O / (E + O) ≤ min E O` (including `E = O = 0` via `0 / 0 = 0`). -/
theorem harmonic_le_min {E O : ℝ} (hE : 0 ≤ E) (hO : 0 ≤ O) :
    E * O / (E + O) ≤ min E O := by
  by_cases hsum : E + O = 0
  · have hE0 : E = 0 := by linarith
    have hO0 : O = 0 := by linarith
    rw [hE0, hO0]
    norm_num
  · have hpos : 0 < E + O := lt_of_le_of_ne (add_nonneg hE hO) (Ne.symm hsum)
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith

/-- **Summed harmonic lower bound on the total same-row overlap.** -/
theorem sum_harmonic_le_overlap {ι : Type*} (S : Finset ι) (E O : ι → ℝ)
    (hE : ∀ s ∈ S, 0 ≤ E s) (hO : ∀ s ∈ S, 0 ≤ O s) :
    (∑ s ∈ S, E s * O s / (E s + O s)) ≤ ∑ s ∈ S, min (E s) (O s) :=
  Finset.sum_le_sum fun s hs => harmonic_le_min (hE s hs) (hO s hs)

/-- **Upper bound on the capacity-weighted mixed overlap moment**:
if `0 ≤ E s`, `0 ≤ O s`, `0 < U s`, and `E s + O s ≤ U s`, then `4 * Q ≤ U`, where
`Q = ∑ s, E s * O s / U s` and `U = ∑ s, U s`. -/
theorem four_mul_weighted_overlap_le_capacity {ι : Type*} (S : Finset ι) (E O U : ι → ℝ)
    (hE : ∀ s ∈ S, 0 ≤ E s) (hO : ∀ s ∈ S, 0 ≤ O s)
    (hU : ∀ s ∈ S, 0 < U s) (hcap : ∀ s ∈ S, E s + O s ≤ U s) :
    4 * (∑ s ∈ S, E s * O s / U s) ≤ ∑ s ∈ S, U s := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hUs : 0 < U s := hU s hs
  have h4 : 4 * (E s * O s) ≤ (E s + O s) ^ 2 := by nlinarith [sq_nonneg (E s - O s)]
  have hsq : (E s + O s) ^ 2 ≤ U s ^ 2 := by
    have hnn : 0 ≤ E s + O s := add_nonneg (hE s hs) (hO s hs)
    nlinarith [hcap s hs]
  have hmul : 4 * (E s * O s) ≤ U s * U s := by nlinarith
  rw [mul_div_assoc', div_le_iff₀ hUs]
  exact hmul

/-- **Capacity-overlap square-root upper bound on positive-part excess.**
If `0 ≤ E s`, `0 ≤ O s`, `0 < U s`, and `E s + O s ≤ U s` for all `s ∈ S`, then with
`U_tot = ∑ s ∈ S, U s` and `Q = ∑ s ∈ S, E s * O s / U s`,
`∑ s ∈ S, max 0 (E s - O s) ≤ Real.sqrt (U_tot * (U_tot - 4 * Q))`. -/
theorem sum_posPart_sub_le_capacity_sqrt {ι : Type*} (S : Finset ι) (E O U : ι → ℝ)
    (hE : ∀ s ∈ S, 0 ≤ E s) (hO : ∀ s ∈ S, 0 ≤ O s)
    (hU : ∀ s ∈ S, 0 < U s) (hcap : ∀ s ∈ S, E s + O s ≤ U s) :
    (∑ s ∈ S, max (0 : ℝ) (E s - O s)) ≤
      Real.sqrt ((∑ s ∈ S, U s) * ((∑ s ∈ S, U s) - 4 * ∑ s ∈ S, E s * O s / U s)) := by
  have hrow_rem_nonneg : ∀ s ∈ S, 0 ≤ U s - 4 * (E s * O s / U s) := by
    intro s hs
    have hUs : 0 < U s := hU s hs
    have hnn : 0 ≤ E s + O s := add_nonneg (hE s hs) (hO s hs)
    have h4 : 4 * (E s * O s) ≤ U s * U s := by
      nlinarith [sq_nonneg (E s - O s), hcap s hs]
    have hdiv : 4 * (E s * O s / U s) ≤ U s := by
      rw [mul_div_assoc', div_le_iff₀ hUs]; exact h4
    linarith
  have hrow_le : ∀ s ∈ S,
      max (0 : ℝ) (E s - O s) ≤
        Real.sqrt (U s) * Real.sqrt (U s - 4 * (E s * O s / U s)) := by
    intro s hs
    have hUs : 0 < U s := hU s hs
    have hrem : 0 ≤ U s - 4 * (E s * O s / U s) := hrow_rem_nonneg s hs
    rw [← Real.sqrt_mul hUs.le]
    refine Real.le_sqrt_of_sq_le ?_
    have hmax_sq : (max (0 : ℝ) (E s - O s)) ^ 2 ≤ (E s - O s) ^ 2 := by
      rcases le_total (0 : ℝ) (E s - O s) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, zero_pow (by norm_num)]; exact sq_nonneg _
    have hnn : 0 ≤ E s + O s := add_nonneg (hE s hs) (hO s hs)
    have hdiff_sq : (E s - O s) ^ 2 ≤ U s ^ 2 - 4 * (E s * O s) := by
      nlinarith [hcap s hs]
    have hprod : U s * (U s - 4 * (E s * O s / U s)) = U s ^ 2 - 4 * (E s * O s) := by
      field_simp [hUs.ne']
    linarith
  have hL_nonneg : 0 ≤ ∑ s ∈ S, max (0 : ℝ) (E s - O s) :=
    Finset.sum_nonneg fun _ _ => le_max_left 0 _
  have hsum_le :
      (∑ s ∈ S, max (0 : ℝ) (E s - O s)) ≤
        ∑ s ∈ S, Real.sqrt (U s) * Real.sqrt (U s - 4 * (E s * O s / U s)) :=
    Finset.sum_le_sum hrow_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun s => Real.sqrt (U s)) (fun s => Real.sqrt (U s - 4 * (E s * O s / U s)))
  have hsq1 : (∑ s ∈ S, Real.sqrt (U s) ^ 2) = ∑ s ∈ S, U s :=
    Finset.sum_congr rfl fun s hs => Real.sq_sqrt (hU s hs).le
  have hsq2 :
      (∑ s ∈ S, Real.sqrt (U s - 4 * (E s * O s / U s)) ^ 2) =
        (∑ s ∈ S, U s) - 4 * ∑ s ∈ S, E s * O s / U s := by
    calc
      (∑ s ∈ S, Real.sqrt (U s - 4 * (E s * O s / U s)) ^ 2)
        = ∑ s ∈ S, (U s - 4 * (E s * O s / U s)) :=
            Finset.sum_congr rfl fun s hs => Real.sq_sqrt (hrow_rem_nonneg s hs)
      _ = (∑ s ∈ S, U s) - ∑ s ∈ S, 4 * (E s * O s / U s) := by rw [Finset.sum_sub_distrib]
      _ = (∑ s ∈ S, U s) - 4 * ∑ s ∈ S, E s * O s / U s := by rw [← Finset.mul_sum]
  rw [hsq1, hsq2] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  have hsq_le :
      (∑ s ∈ S, max (0 : ℝ) (E s - O s)) ^ 2 ≤
        (∑ s ∈ S, Real.sqrt (U s) * Real.sqrt (U s - 4 * (E s * O s / U s))) ^ 2 := by
    nlinarith [hL_nonneg, hsum_le]
  exact hsq_le.trans hcs

/-- **Normalized form of the capacity-overlap concave bound** when `∑ s ∈ S, U s > 0`:
`∑ s, max 0 (E s - O s) ≤ U_tot * Real.sqrt (1 - 4 * Q / U_tot)`. -/
theorem sum_posPart_sub_le_capacity_mul_sqrt {ι : Type*} (S : Finset ι) (E O U : ι → ℝ)
    (hE : ∀ s ∈ S, 0 ≤ E s) (hO : ∀ s ∈ S, 0 ≤ O s)
    (hU : ∀ s ∈ S, 0 < U s) (hcap : ∀ s ∈ S, E s + O s ≤ U s)
    (hUtot : 0 < ∑ s ∈ S, U s) :
    (∑ s ∈ S, max (0 : ℝ) (E s - O s)) ≤
      (∑ s ∈ S, U s) * Real.sqrt (1 - 4 * (∑ s ∈ S, E s * O s / U s) / (∑ s ∈ S, U s)) := by
  have hbase := sum_posPart_sub_le_capacity_sqrt S E O U hE hO hU hcap
  set U_tot : ℝ := ∑ s ∈ S, U s
  set Q : ℝ := ∑ s ∈ S, E s * O s / U s
  have hQ4 : 4 * Q ≤ U_tot := four_mul_weighted_overlap_le_capacity S E O U hE hO hU hcap
  have h1 : 0 ≤ 1 - 4 * Q / U_tot := by
    have hdiv : 4 * Q / U_tot ≤ 1 := (div_le_one hUtot).mpr hQ4
    linarith
  have heq : U_tot * (U_tot - 4 * Q) = U_tot ^ 2 * (1 - 4 * Q / U_tot) := by
    field_simp [hUtot.ne']
  rw [heq, Real.sqrt_mul (sq_nonneg U_tot), Real.sqrt_sq hUtot.le] at hbase
  exact hbase

/-! ### Part 3: Two-row marginal-separation obstruction -/

/-- **Two-row marginal-separation countermodel.**
For any nonnegative global marginals `E_tot, O_tot ≥ 0`, there exist nonnegative row counts
`E, O : Fin 2 → ℝ` realizing the exact marginals `∑ i, E i = E_tot` and `∑ i, O i = O_tot`
with zero rowwise overlap `∑ i, min (E i) (O i) = 0` and full positive-part loss
`∑ i, max 0 (E i - O i) = E_tot`. -/
theorem two_row_marginal_separation (E_tot O_tot : ℝ) (hE : 0 ≤ E_tot) (hO : 0 ≤ O_tot) :
    ∃ E O : Fin 2 → ℝ,
      (∀ i, 0 ≤ E i) ∧
      (∀ i, 0 ≤ O i) ∧
      (∑ i : Fin 2, E i = E_tot) ∧
      (∑ i : Fin 2, O i = O_tot) ∧
      (∑ i : Fin 2, min (E i) (O i) = 0) ∧
      (∑ i : Fin 2, max (0 : ℝ) (E i - O i) = E_tot) := by
  refine ⟨![E_tot, 0], ![0, O_tot], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hE]
  · intro i; fin_cases i <;> simp [hO]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, min_eq_right hE, min_eq_left hO]
  · simp [Fin.sum_univ_two, max_eq_right hE, max_eq_left (neg_nonpos.mpr hO)]

end GoldbachCircleToolkit.AdaptiveCutoffAndOverlap
