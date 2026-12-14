/-
Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Weighted estimates used when bounding Type I and Type II sums: discrete summation by
parts with concrete weights, namely a logarithm, a Moebius coefficient and a triangular
weight. Every bound is finite and explicit in the initial sums of the weighted sequence.

Main theorems: weighted_difference_sum, weighted_sum_norm_le_partial_sum_bound,
log_weighted_sum_norm_le, norm_log_bilinear_sum_le, norm_bilinear_sum_le_log,
first_typeI_sum_bound and weightedPrefix_tail_bound.

Adapted from the goldbach-proofs repository (CGAndGameEngineLearner), commit
1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8, Apache-2.0. The upstream files carry no
file-level copyright line; their licence is Apache License, Version 2.0, January 2004,
https://www.apache.org/licenses/. The statements and proofs of weighted_difference_sum,
weighted_sum_norm_le_partial_sum_bound, sum_Ioc_zero_eq_sum_range_succ,
log_weighted_sum_norm_le, norm_log_bilinear_sum_le, norm_bilinear_sum_le_log,
first_typeI_sum_bound are taken from
lean/Conjectures/Goldbach/BulkDensityOne.lean (lines 6047-6235), where they
sit under the comments

  Upstream module OAI.NumberTheory.EgyptianFractions.FirstDerivativeSum
  Upstream module OAI.NumberTheory.EgyptianFractions.ThreePrimePartialSummation
  Upstream module OAI.NumberTheory.EgyptianFractions.VaughanTypeI

and in the namespaces OAI.Problem337, OAI.Problem337.ThreePrimeAnalysis and
OAI.Problem337.Vaughan. The statement and proof of weightedPrefix_tail_bound are taken
from lean/Conjectures/Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean
(lines 1285-1310, namespace OAI.LargePrimeGaps). The header of the first file says,
verbatim:

The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
It is specialized to the declarations required for the small-modulus estimate and
ported from toolchain 4.34.1 to the version locked by this repository.

The header of the second file says, verbatim:

Apache-2.0. Adapted for the ternary theorem in discriminant -23.
Regrouped from CosetLograngeAp (goldbach-proofs, revision 72323dcf46cb628720ed5f31cbeeb2a294885b2a).
OpenAI, openai/math, lean/OAI/NumberTheory/PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3.
DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.

Only these two files were read; the openai/math material was not opened, so the notice
above is the one that goldbach-proofs carries.

One line of a proof is not upstream's: the last line of first_typeI_sum_bound.  Upstream
closes it with its own abs_real_moebius_le_one, which is the theorem
GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one of this repository under another name, so
that declaration is not restated here and the Mathlib lemma behind both is used directly.
-/
import Mathlib

namespace GoldbachCircleToolkit.VaughanWeightedBound

open scoped BigOperators ArithmeticFunction.Moebius

/-- A finite summation-by-parts identity with the endpoint terms exposed: the sum of
`b j` against the forward difference of `a` equals `b n * a (n + 1)`, minus `b 0 * a 0`,
minus the sum of the forward differences of `b` against `a (j + 1)`.

Related results on main: `GoldbachCircleToolkit.MontgomeryPairCorrelation.abel_summation_Icc`
and `GoldbachCircleToolkit.HardyLittlewoodPairCorrelation.abel_summation_Icc` state the
identity for real sequences on `Finset.Icc 1 N` in product form (`∑ a n * b n`); this one
is the complex difference form on `Finset.range (n + 1)`, the shape the norm bounds below
rewrite with. `GoldbachCircleToolkit.DigitalCentralArchive.PairedDigitLoss.OrbitBoundaryFlux.weighted_flux`
is the constant-weight case of this identity read backwards. -/
theorem weighted_difference_sum (a b : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), b j * (a (j + 1) - a j)) =
      b n * a (n + 1) - b 0 * a 0 -
        ∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Indexing positive initial intervals by a zero-based range. -/
theorem sum_Ioc_zero_eq_sum_range_succ {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (N : ℕ) :
    (∑ j ∈ Finset.Ioc 0 N, f j) = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Finset.sum_range_succ, ih]

/-- Finite Abel summation controlled by initial sums and total variation: the norm of
`∑ j ∈ range (n + 1), b j * a j` is at most `B` times the norm of the last weight plus
the total variation of `b`, provided every initial sum of `a` has norm at most `B`.

Related results on main: `TwistedGRH.abel_antitone` (Tier 2, not imported here) is the
case of a real nonincreasing weight, with bound `w 0 * B`; this theorem allows any
complex weight and pays its total variation instead.
`GoldbachCircleToolkit.OneSidedAbel.prefix_iff_weighted` is a real, one-sided statement
for nonincreasing weights. `GoldbachCircleToolkit.NormalisedExp.sum_e_mul_norm_le_two`
is unrelated in content: it bounds a geometric sum multiplied by `‖1 - e x‖`. -/
theorem weighted_sum_norm_le_partial_sum_bound
    (a b : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ n + 1, ‖∑ j ∈ Finset.range k, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range (n + 1), b j * a j‖ ≤
      B * (‖b n‖ + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖) := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a j
  have hdiff (j : ℕ) : A (j + 1) - A j = a j := by
    simp [A, Finset.sum_range_succ]
  have hid := weighted_difference_sum A b n
  simp only [hdiff, A, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hid
  rw [hid]
  calc
    _ ≤ ‖b n * ∑ j ∈ Finset.range (n + 1), a j‖ +
        ‖∑ j ∈ Finset.range n, (b (j + 1) - b j) *
          ∑ i ∈ Finset.range (j + 1), a i‖ := norm_sub_le _ _
    _ ≤ ‖b n‖ * B + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖ * B := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (j + 1) (by
          have := Finset.mem_range.mp hj
          omega)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Adding a logarithmic weight costs at most twice the endpoint logarithm. The
initial-sum bound remains explicit; no cancellation estimate is assumed silently.

Related result on main: `TwistedGRH.abel_antitone` (Tier 2, not imported here) needs a
nonincreasing weight, so it does not cover the increasing weight `log`. -/
theorem log_weighted_sum_norm_le (w : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ j ∈ Finset.Ioc 0 k, w j‖ ≤ B) :
    ‖∑ j ∈ Finset.Ioc 0 N, (Real.log j : ℂ) * w j‖ ≤
      2 * B * Real.log N := by
  cases N with
  | zero => simp
  | succ n =>
    have hlog (j : ℕ) : 0 ≤ Real.log (j + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have hmono (j : ℕ) : Real.log (j + 1 : ℕ) ≤ Real.log (j + 1 + 1 : ℕ) := by
      apply Real.log_le_log
      · positivity
      · exact_mod_cast Nat.le_succ (j + 1)
    have hvar : (∑ j ∈ Finset.range n,
        ‖(Real.log (j + 1 + 1 : ℕ) : ℂ) - (Real.log (j + 1 : ℕ) : ℂ)‖) =
        Real.log (n + 1 : ℕ) := by
      calc
        _ = ∑ j ∈ Finset.range n,
            (Real.log (j + 1 + 1 : ℕ) - Real.log (j + 1 : ℕ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hmono j))]
        _ = _ := by
          simpa using Finset.sum_range_sub (fun j => Real.log (j + 1 : ℕ)) n
    have h := weighted_sum_norm_le_partial_sum_bound
      (fun j => w (j + 1)) (fun j => (Real.log (j + 1 : ℕ) : ℂ)) n B (by
        intro k hk
        simpa only [sum_Ioc_zero_eq_sum_range_succ] using hprefix k hk)
    rw [hvar, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlog n)] at h
    rw [sum_Ioc_zero_eq_sum_range_succ]
    convert h using 1
    ring

/-- Type I logarithmic bilinear estimate for coefficients bounded by one. -/
theorem norm_log_bilinear_sum_le (w : ℕ → ℂ) (N A : ℕ) (c B : ℕ → ℝ)
    (hA : A ≤ N)
    (hc : ∀ a ∈ Finset.Ioc 0 A, |c a| ≤ 1)
    (hprefix : ∀ a ∈ Finset.Ioc 0 A, ∀ k ≤ N / a,
      ‖∑ b ∈ Finset.Ioc 0 k, w (a * b)‖ ≤ B a) :
    ‖∑ a ∈ Finset.Ioc 0 A, (c a : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (Real.log b : ℂ) * w (a * b)‖ ≤
      2 * Real.log N * ∑ a ∈ Finset.Ioc 0 A, B a := by
  calc
    _ ≤ ∑ a ∈ Finset.Ioc 0 A,
        ‖(c a : ℂ) * ∑ b ∈ Finset.Ioc 0 (N / a),
          (Real.log b : ℂ) * w (a * b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Ioc 0 A, 2 * Real.log N * B a := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha0, haA⟩ := Finset.mem_Ioc.mp ha
      have haN := haA.trans hA
      have hq : 1 ≤ N / a := (Nat.le_div_iff_mul_le ha0).mpr (by simpa using haN)
      have hB : 0 ≤ B a := by simpa using hprefix a ha 0 (Nat.zero_le _)
      have hlog : Real.log (N / a : ℕ) ≤ Real.log N := by
        apply Real.log_le_log
        · exact_mod_cast (Nat.zero_lt_of_lt hq)
        · exact_mod_cast Nat.div_le_self N a
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 1 * ‖∑ b ∈ Finset.Ioc 0 (N / a),
            (Real.log b : ℂ) * w (a * b)‖ :=
          mul_le_mul_of_nonneg_right (hc a ha) (norm_nonneg _)
        _ ≤ 2 * B a * Real.log (N / a : ℕ) := by
          simpa using log_weighted_sum_norm_le (fun b => w (a * b)) (N / a) (B a)
            (hprefix a ha)
        _ ≤ 2 * Real.log N * B a := by
          nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * B a by positivity)]
    _ = _ := by rw [Finset.mul_sum]

/-- Type I bilinear estimate for coefficients with the logarithmic majorant.
The proof is the triangle inequality, then `|c a| ≤ log N` and the hypothesis on each
inner sum. `TwistedGRH.abel_antitone` (Tier 2, not imported here) is a real-weight
statement that needs a monotone weight, so it does not cover this one. -/
theorem norm_bilinear_sum_le_log (w : ℕ → ℂ) (N A : ℕ) (c B : ℕ → ℝ)
    (hA : A ≤ N)
    (hc : ∀ a ∈ Finset.Ioc 0 A, |c a| ≤ Real.log a)
    (hinner : ∀ a ∈ Finset.Ioc 0 A,
      ‖∑ b ∈ Finset.Ioc 0 (N / a), w (a * b)‖ ≤ B a) :
    ‖∑ a ∈ Finset.Ioc 0 A, (c a : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), w (a * b)‖ ≤
      Real.log N * ∑ a ∈ Finset.Ioc 0 A, B a := by
  calc
    _ ≤ ∑ a ∈ Finset.Ioc 0 A,
        ‖(c a : ℂ) * ∑ b ∈ Finset.Ioc 0 (N / a), w (a * b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Ioc 0 A, Real.log N * B a := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha0, haA⟩ := Finset.mem_Ioc.mp ha
      have hB : 0 ≤ B a := (norm_nonneg _).trans (hinner a ha)
      have hlog : Real.log a ≤ Real.log N := Real.log_le_log
        (by exact_mod_cast ha0) (by exact_mod_cast haA.trans hA)
      have hlogN : 0 ≤ Real.log N := (abs_nonneg _).trans ((hc a ha).trans hlog)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hc a ha).trans hlog) (hinner a ha) (norm_nonneg _) hlogN
    _ = _ := by rw [Finset.mul_sum]

/-- The first Vaughan Type I term in its finite bilinear form, with the Moebius
coefficient read as a real number.  The last line of the proof differs from upstream's, see
the module header; `GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one` is the bound on the
coefficient that upstream proves for it. -/
theorem first_typeI_sum_bound (w : ℕ → ℂ) (N U : ℕ) (B : ℕ → ℝ)
    (hprefix : ∀ a ∈ Finset.Ioc 0 (min U N), ∀ k ≤ N / a,
      ‖∑ b ∈ Finset.Ioc 0 k, w (a * b)‖ ≤ B a) :
    ‖∑ a ∈ Finset.Ioc 0 (min U N), ((μ a : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (Real.log b : ℂ) * w (a * b)‖ ≤
      2 * Real.log N * ∑ a ∈ Finset.Ioc 0 (min U N), B a := by
  apply norm_log_bilinear_sum_le w N (min U N) (fun a => (μ a : ℝ)) B
    (min_le_right _ _) _ hprefix
  intro a ha
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))

/-- The triangular tail of an interval: the sum of `(x + h - n)` against `a n` over the
integers in `(x, x + h]` has norm at most `(h + 1) * (h * L)` when `‖a n‖ ≤ L` there.
The bound is the crude one, `h` times the number of terms, so the way the weight decreases
is not used. `TwistedGRH.abel_antitone` (Tier 2, not imported here) would need a bound on
the initial sums of `a` on a zero-based range; here only the pointwise bound is assumed. -/
theorem weightedPrefix_tail_bound {x h L : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ ≤ L) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (((x + h - (n : ℝ)) : ℝ) : ℂ) * a n‖ ≤
      (h + 1) * (h * L) := by
  have hfloor : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hmem : n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) :
      0 ≤ x + h - (n : ℝ) ∧ x + h - (n : ℝ) ≤ h := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hmem
    have hlo : x < (n : ℝ) := by
      have hn' : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0 ≤ x + h)
    linarith
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖(((x + h - (n : ℝ)) : ℝ) : ℂ) * a n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * L := by
      apply Finset.sum_le_sum
      intro n hmem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn n hmem).1]
      exact mul_le_mul (hn n hmem).2 (ha n hmem) (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * (h * L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

end GoldbachCircleToolkit.VaughanWeightedBound
