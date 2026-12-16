import Mathlib

/-!
# Elementary growth bounds for logarithms, powers and exponentials

Small real inequalities that compare a logarithm with a power, a power with an
exponential, and the summability of a logarithmically weighted inverse power.
Each of them is re-proved locally in many files of the upstream proof
repository; this module collects them once, in the shape in which they are
used there. All logarithms are natural.

## Name map

One upstream helper is not restated: it is already in the standard library
under the same short name and with a weaker hypothesis.

* upstream `log_le_rpow_div` (two upstream shapes, `0 < x` and `1 ≤ x`) →
  `Real.log_le_rpow_div`, whose statement is
  `{x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε`.

No theorem on toolkit main restates any statement below. The nearest results
there have a different shape: `GoldbachCircleToolkit.HadicTaperedSlot.rpow_exp_upper_bound`
is a maximum bound for `x ^ a * Real.exp (-b * x)`, and
`GoldbachCircleToolkit.AnalyticEstimates.eventually_log_rpow_le_rpow` is the
eventual bound `(Real.log x) ^ a ≤ x ^ s`. The docstrings name the closest
result on main for each theorem.

## Attribution

Source repository CGandGameEngineLearner/goldbach-proofs at commit `1e0dc60e`
(Apache-2.0). The statements and proofs are taken from it; the notice carried
by each source file is reproduced verbatim below. The full attribution card
is `docs/attribution.d/RealGrowthBoundsKit.md`.

`rpow_one_add_inv_log`: file
`lean/Conjectures/Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean`,
lines 1358–1364. Header of that file, verbatim:

    -- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
    -- Regrouped from CosetLograngeAp (goldbach-proofs, revision 72323dcf46cb628720ed5f31cbeeb2a294885b2a).
    -- OpenAI, openai/math, lean/OAI/NumberTheory/PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3.
    -- DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.

`log_le_two_sqrt`: file `lean/Conjectures/Erdos/P1221.lean`, lines 83–86.
Header of that file, verbatim:

    Adapted from lefttosolve2/open-math-agents
    (proofs/Erdos1221.erdos_1221.parts.i.lean,
    proofs/Erdos1221.erdos_1221.parts.ii.lean, and
    proofs/Erdos1221.erdos_1221.parts.iii.lean, Apache License 2.0)
    for standalone Mathlib verification.

`log_le_four_rpow_quarter`, `exists_pow_le_exp_linear`: file
`lean/Conjectures/Goldbach/F2tAllSignPatternsEquidist/Part24b2CRegimeBounds.lean`,
lines 415–439. Header of that file, verbatim:

    -- Copyright (c) 2026 CappuChira. MIT License.
    /-
    Copyright (c) 2026. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    -/
    -- Adapted from Char2Chowla.Part24b2CRegimeBounds.

`summable_log_rpow_div_rpow`: file
`lean/Conjectures/Erdos/EpsMrtMajorArc/P008.lean`, lines 1009–1023 (that file
carries no licence notice for these lines), with the identical proof in file
`lean/Conjectures/Goldbach/KawadaWooley2001WaringGoldbachFourthAndFifthPowers/Library/Mertens.lean`,
lines 1070–1084, whose header says, verbatim:

    /- Source from the Goldbach proofs repository, Apache-2.0.
       lean/Conjectures/Goldbach/KcOmegaMertensSmooth/MertensB.lean at 2968202bc5fa.
       Local module paths have been adapted for this submission bundle. -/

    /- Mertens block adapted from accepted Erdos P12 at commit8224e049f.
    Original Mertens material: AlexKontorovich/PrimeNumberTheoremAnd and
    lixiang90/chen_theorem, Apache-2.0; P12 port JENW1N/erdos12-proof. -/

`rpow_le_const_mul_exp`, `exists_rpow_le_exp_rpow`: file
`lean/Conjectures/Goldbach/ChowlaHadicBadStateRemoval.lean`, lines 15–60 (that
file carries no licence notice at all).

`summable_inv_sq_shift`, `inv_sq_tail_le_three_fourths`: file
`lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean`,
lines 470–504. The header of that file credits several contributors, under
Apache-2.0, for its analytic, arithmetic and computational parts; none of
those credits names these two lines, and no notice sits next to them.
-/

namespace GoldbachCircleToolkit.RealGrowthBounds

open Filter Asymptotics
open scoped BigOperators

/-! ### Logarithm against a power -/

/-- For `x > 1` the power `x ^ (1 + 1 / log x)` equals `e * x`: the exponent is chosen so that
the extra factor `x ^ (1 / log x)` is exactly `e`. Built from `Real.rpow_add`, `Real.rpow_one`,
`Real.rpow_def_of_pos` and `mul_one_div_cancel`. On main,
`GoldbachCircleToolkit.HadicTaperedSlot.exp_ge_e_mul_self` is the inequality `exp 1 * u ≤ exp u`,
which this identity turns into a comparison of `x ^ (1 + 1 / log x)` with `exp x`. -/
theorem rpow_one_add_inv_log {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

/-- `log x ≤ 2 * √x` for every `x ≥ 0`: the instance `ε = 1 / 2` of `Real.log_le_rpow_div`, read
through `Real.sqrt_eq_rpow`. On main, `TwistedGRHResidue.sqrt_mul_log_mono` is the monotonicity
of `√x * log x` on the naturals, and `GoldbachCircleToolkit.hstat_sup_bound` and
`GoldbachCircleToolkit.hstat_sup_crude` are concrete numerical bounds; none is this estimate. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

/-- `log x ≤ 4 * x ^ (1 / 4)` for `x > 0`: `Real.log_le_sub_one_of_pos` applied to the fourth
root, unfolded with `Real.log_rpow`. On main,
`GoldbachCircleToolkit.DIProposition3RowSumEpsilon.one_add_log_floor_le_rpow` bounds
`1 + log ⌊N⌋` by `(1 + 1 / δ) * N ^ δ`; this is the power-only form at `δ = 1 / 4`. -/
theorem log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

/-- The series `∑' n, (log n) ^ a / n ^ s` converges for every real `a` once `s > 1`. Built from
`isLittleO_log_rpow_rpow_atTop`, `Real.summable_nat_rpow` and `summable_of_isBigO_nat`. On main,
`ZetaZeroDensityFoundation.summable_rvM_inv_sq_majorant` is one concrete instance of this
criterion. -/
theorem summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n : ℝ) ^ s) := by
  have hε : (0 : ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n : ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

/-! ### Power against an exponential -/

/-- For every natural exponent `a` and every positive rate `c`, the power `m ^ a` stays below
`exp (c * m)` from an explicit integer threshold on: the maximum of `max 1 ⌈(a + 1)! / c ^ (a + 1)⌉`.
This is the integer-threshold form of what `Real.isLittleO_pow_exp_atTop` states asymptotically;
the proof quantifies the threshold with `Real.pow_div_factorial_le_exp`. On main,
`GoldbachCircleToolkit.HadicTaperedSlot.rpow_exp_upper_bound` is a maximum bound of a different
shape (it keeps the exponential factor and has no threshold). -/
theorem exists_pow_le_exp_linear (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hcm : 0 ≤ c * (m : ℝ) := by positivity
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) hcm (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ m := (le_max_right _ _).trans hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hfac_pos : (0 : ℝ) < ((a + 1).factorial : ℝ) := by positivity
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

/-- Every power `x ^ p` of a nonnegative `x` with a nonnegative real exponent `p` is at most
`⌈p⌉! * exp x + 1`: for `x ≤ 1` the power is at most `1` (`Real.rpow_le_one`), and for `x > 1`
it is below `x ^ ⌈p⌉` (`Real.rpow_le_rpow_of_exponent_le`), which `Real.pow_div_factorial_le_exp`
bounds by the exponential. -/
theorem rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

/-- For a positive rate `α` and any nonnegative exponent `P`, the power `L ^ P` stays below
`exp (L ^ α)` from the explicit threshold `max 1 (⌈P / α + 1⌉! + 1) ^ (1 / α)` on. Derived from
`rpow_le_const_mul_exp` applied to `L ^ α` with the exponent `P / α + 1`. On main,
`GoldbachCircleToolkit.HadicTaperedSlot.rpow_exp_upper_bound` is the maximum bound
`x ^ a * exp (-b * x) ≤ (a / (b * exp 1)) ^ a`, which keeps the exponential factor and states
no threshold. -/
theorem exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 * Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

/-! ### Inverse squares -/

/-- The inverse squares of the integers from `k` on form a summable sequence: the `p`-series test
`Real.summable_nat_pow_inv` for `p = 2`, shifted with `summable_nat_add_iff`. On main,
`ZetaZeroDensityFoundation.summable_nontrivialZetaZeros_inv_norm_sq` sums inverse squares over the
zeros of zeta, a different index set. -/
theorem summable_inv_sq_shift (k : ℕ) :
    Summable (fun n : ℕ ↦ (((n + k : ℕ) : ℝ) ^ 2)⁻¹) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) k).mpr
    (Real.summable_nat_pow_inv.mpr (by decide))

/-- The inverse squares of the integers from `3` on sum to at most `3 / 4`: the first term is
`1 / 4`, and the rest is bounded by the telescoping series `∑' n, (1 / (n + 2) - 1 / (n + 3)) = 1 / 2`.
Built from `summable_inv_sq_shift`, `Summable.hasSum`, `HasSum.tendsto_sum_nat`,
`Finset.sum_range_sub'` and `Summable.sum_add_tsum_nat_add`. On main, `TwistedGRH.sum_inv_succ_sq_le`
bounds the finite sums `∑ j < J, (j + 1)⁻²` by `2`. -/
theorem inv_sq_tail_le_three_fourths :
    (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (3 / 4 : ℝ) := by
  let u : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hTail : (∑' n : ℕ, (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (1 / 2 : ℝ) := by
    apply le_of_tendsto' (summable_inv_sq_shift 3).hasSum.tendsto_sum_nat
    intro n
    calc
      _ ≤ ∑ m ∈ Finset.range n, (u m - u (m + 1)) := by
        apply Finset.sum_le_sum
        intro m _
        have hm2 : 0 < (m : ℝ) + 2 := by positivity
        have hm3 : 0 < (m : ℝ) + 3 := by positivity
        calc
          _ ≤ (((m : ℝ) + 2) * ((m : ℝ) + 3))⁻¹ := by
            rw [Nat.cast_add, Nat.cast_ofNat]
            apply inv_anti₀ (mul_pos hm2 hm3)
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (by linarith) hm3.le
          _ = _ := by
            simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
            field_simp [hm2.ne', hm3.ne']
            ring
      _ = u 0 - u n := Finset.sum_range_sub' u n
      _ ≤ _ := (sub_le_self _ (by dsimp [u]; positivity)).trans_eq (by norm_num [u])
  have hSplit := (summable_inv_sq_shift 2).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.add_assoc,
    show (1 + 2 : ℕ) = 3 by decide, Nat.cast_ofNat] at hSplit
  rw [← hSplit, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]
  linarith only [hTail]

end GoldbachCircleToolkit.RealGrowthBounds
