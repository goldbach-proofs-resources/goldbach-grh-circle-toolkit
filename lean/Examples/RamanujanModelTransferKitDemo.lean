/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

The sharp model-transfer question is due to @zxcipo753, toolkit issue #524, §1.
-/
import GoldbachCircleToolkit.RamanujanModelTransferKit
import GoldbachCircleToolkit.CoprimeRamanujanExponentialKit
import GoldbachCircleToolkit.DyadicExpSumOrbitCountingKit

open Finset MeasureTheory Filter
open GoldbachCircleToolkit (phase phase_add)
open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.CoprimeRamanujan
open GoldbachCircleToolkit.DyadicExpSumOrbitCounting (dyadicExpSum)
open GoldbachCircleToolkit.DyadicGridTail
open GoldbachCircleToolkit.FareyKernelPacking
open GoldbachCircleToolkit.RamanujanModelTransfer
open scoped Topology

namespace GoldbachCircleToolkitExamples

private lemma reduced_phase_sum {q : ℕ} (hq : 0 < q) (n : ℕ) (x : ℝ) :
    ∑ u ∈ reduced q, phase (n * (x - (u : ℝ) / q)) =
      ramanujanSum q n * phase (n * x) := by
  have he : ramanujanSum q n = ramanujanSum q (-(n : ℤ)) := by
    rw [ramanujanSum_holder q hq, ramanujanSum_holder q hq, Int.natAbs_neg]
  rw [he, ramanujanSum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [show (n : ℝ) * (x - u / (q : ℝ)) = -(n : ℝ) * u / q + n * x by ring,
    phase_add, ← eChar_eq_phase]
  unfold eChar
  push_cast
  rfl

/-- The translated-kernel definition is exactly the Fourier polynomial with
the classical coprime Ramanujan sums as coefficients, including q = 1. -/
theorem sharpRamanujanFourierDemo (X R : ℕ) (x : ℝ) :
    model X R x = ∑ n ∈ Icc 1 X,
      (∑ q ∈ Ioc 0 R, (ArithmeticFunction.moebius q : ℂ) / q.totient * ramanujanSum q n) *
        phase (n * x) := by
  unfold model packet sharpKernel
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s := Icc 1 X)]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, reduced_phase_sum (mem_Ioc.mp hq).1, mul_assoc]

private lemma z_eq_dyadic (X : ℕ) (x : ℝ) :
    z X x = dyadicExpSum (dyadicLength X) x / (dyadicLength X : ℂ) := by
  unfold z block dyadicExpSum
  congr 1
  apply sum_congr rfl
  intro i _
  rw [one_mul, pow_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc]

/-- Issue #524, §1, at exponents 1/3 and 0.4999, stated directly on any
large-value subset of one period. No decay of its measure is required. -/
theorem sharpRamanujanLittleODemo (Q R : ℕ → ℕ) (V : ℕ → Set ℝ)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hdata : ∀ᶠ X : ℕ in atTop,
      a * (X : ℝ) ^ (1 / 3 : ℝ) ≤ Q X ∧ Q X ≤ R X ∧
      (R X : ℝ) ≤ b * (X : ℝ) ^ (4999 / 10000 : ℝ) ∧
      V X ⊆ Set.Ioc 0 1 ∧
      ∀ x ∈ V X, r ≤ ‖dyadicExpSum (dyadicLength X) x / (dyadicLength X : ℂ)‖) :
    (fun X : ℕ => ∫ x in V X, ‖model X (R X) x - model X (Q X) x‖ ^ 2) =o[atTop]
      (fun X : ℕ => (X : ℝ)) := by
  have hmain := sharp_model_transfer Q R V ha hb
    (by nlinarith [sq_nonneg r] : (4999 / 10000 : ℝ) < 1 / 2 + r ^ 2 / 32) hr
  have h := hmain (by
    filter_upwards [hdata, eventually_ge_atTop 1] with X hX hx
    obtain ⟨hQ, hQR, hR, _, hV⟩ := hX
    refine ⟨le_trans ?_ hQ, hQR, hR, fun x h => ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)) ha.le
    · rw [z_eq_dyadic]
      exact hV x h)
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · refine h.congr' ?_
    filter_upwards [hdata] with X hX
    rw [Set.inter_eq_self_of_subset_right hX.2.2.2.1]
  · filter_upwards [eventually_ge_atTop 1] with X hx
    exact fun h => (Nat.cast_ne_zero.mpr (by omega : X ≠ 0) h).elim

/-- A concrete denominator window crossing the square root. Both cutoffs
are rounded down. Take the entire normalized large-value set at level 1/2. -/
theorem sharpRamanujanBeyondSqrtDemo :
    Tendsto (fun X : ℕ =>
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ {x | 1 / 2 ≤ ‖z X x‖},
        ‖model X ⌊(X : ℝ) ^ (101 / 200 : ℝ)⌋₊ x -
          model X ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ x‖ ^ 2) / X) atTop (𝓝 0) := by
  apply sharp_model_transfer (fun X => ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊)
    (fun X => ⌊(X : ℝ) ^ (101 / 200 : ℝ)⌋₊) (fun X => {x | 1 / 2 ≤ ‖z X x‖})
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (101 / 200 : ℝ) < 1 / 2 + (1 / 2) ^ 2 / 32) (by norm_num)
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 2)] with X hx hy
  refine ⟨?_, Nat.floor_mono ?_, ?_, fun _ h => h⟩
  · linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
  · rw [one_mul]
    exact Nat.floor_le (by positivity)

end GoldbachCircleToolkitExamples
