/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.DigitGateMomentsKit
import GoldbachCircleToolkit.CosineTransferKit

namespace GoldbachCircleToolkit.DigitGateMomentsKit
section
namespace DigitalAdditiveResearchExamples

open Finset Filter MeasureTheory

/-- A gate disjoint from its half-turn gets at most half the fourth moment
of a half-turn-invariant norm, even when the norm is evaluated after a shift. -/
theorem halfTurnFourthMoment {E : Set UnitAddCircle} (hE : MeasurableSet E)
    (hsep : ∀ x ∈ E, x + CircleGate.step 2 ∉ E)
    (F : UnitAddCircle → ℂ) (hF : Integrable (fun x => ‖F x‖ ^ 4))
    (hperiod : Function.Periodic (fun x => ‖F x‖) (CircleGate.step 2))
    (v : UnitAddCircle) :
    (∫ x in E, ‖F (x + v)‖ ^ 4) ≤ (1/2 : ℝ) * ∫ x, ‖F x‖ ^ 4 := by
  apply CircleGate.setIntegral_translate_le_of_equidistant_average
    (m := 2) (by decide) hE hF
    (Eventually.of_forall fun x => pow_nonneg (norm_nonneg (F x)) 4)
    (fun x => congrArg (fun z : ℝ => z ^ 4) (hperiod x)) _ v
  refine Eventually.of_forall fun x => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, zero_nsmul, one_nsmul, add_zero]
  by_cases hx : x ∈ E
  · norm_num [hx, hsep x hx]
  · by_cases h : x + CircleGate.step 2 ∈ E <;> norm_num [hx, h]

private def bump (i t : ℕ) : ℂ := if i = t then 2 else 0
private noncomputable def signedHalf (i : ℕ) : ℂ := if i = 0 then (1/2 : ℂ) else -(1/2 : ℂ)

/-- At each of two nodes a different atom is active. The two signed averages
still supply one fixed pair with a lower bound for its total product energy. -/
theorem fixedPairOnTwoNodes :
    ∃ i ∈ range 2, ∃ j ∈ range 2,
      (2 : ℝ) ≤ JointExtraction.productEnergy (range 2) (fun _ => 1) (bump i) (bump j) := by
  have hrow : ∀ t ∈ range 2, (1 : ℝ) ≤
      ‖JointExtraction.mixedRow (range 2) signedHalf bump t‖ := by
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by
      have := mem_range.mp ht
      omega
    rcases ht' with rfl | rfl <;>
      norm_num [JointExtraction.mixedRow, signedHalf, bump, sum_range_succ]
  have h := JointExtraction.exists_fixed_pair_of_pointwise
    (range 2) (range 2) signedHalf signedHalf bump bump (range 2) (fun _ => 1)
    (fun _ _ => zero_le_one) (by simp) (a := 1) (b := 1) zero_lt_one zero_lt_one hrow hrow
  have hv : JointExtraction.variation (range 2) signedHalf = 1 := by
    norm_num [JointExtraction.variation, signedHalf, sum_range_succ, norm_div]
  simpa [hv] using h

private def midpointTest (i : ℕ) : ℂ := if i = 1 then 2 else 0

/-- A multiplier of height two on the omitted node recovers the loss at
that node from the tested energy, divided by four. -/
theorem retainOutsideMidpoint (f : ℕ → ℂ) :
    (∑ i ∈ range 3, ‖f i‖ ^ 2) - ‖f 1‖ ^ 2 ≤
      ∑ i ∈ ({0, 2} : Finset ℕ), ‖f i‖ ^ 2 := by
  have h := SpectralDeletion.sum_norm_sq_sub_highpass_le_mask
    (range 3) {0, 2} (by decide) (fun _ => 1) f midpointTest
    (fun _ _ => zero_le_one) (c := 4) (by norm_num) (by
      intro i hi hmask
      have hi' : i = 1 := by
        have hb := mem_range.mp hi
        simp at hmask
        omega
      subst i
      norm_num [midpointTest])
  simp only [one_mul] at h
  have htest : (∑ i ∈ range 3, ‖midpointTest i * f i‖ ^ 2) / 4 = ‖f 1‖ ^ 2 := by
    norm_num [sum_range_succ, midpointTest, norm_mul, mul_pow]
  rwa [htest] at h

/-- The stencil sampled at a translated two-dimensional configuration
annihilates an affine function. -/
theorem affineStencilAtFive :
    StencilAverage.stencil (fun t : ℝ => 3 + 2*t) 5
      (fun i : Fin 2 => if i = 0 then 3 else 4) = 0 := by
  let linear : ℝ →+ ℝ := {
    toFun := fun t => 2*t
    map_zero' := mul_zero _
    map_add' := fun _ _ => mul_add _ _ _
  }
  exact StencilAverage.stencil_eq_zero_of_affine _ _ _ 0 3 linear (fun _ => rfl)

/-- Of the primes 3 and 5, the step 3 leaves only 5 active. A selected
partition combines its condition with the dyadic row into one class mod 20. -/
theorem combineActivePrimeWithDyadicRow :
    ∃ a : ℤ, ∀ h : ℤ,
      (h ≡ 3 [ZMOD 4]) ∧ (5 : ℤ) ∣ h + 6 ↔ h ≡ a [ZMOD 20] := by
  have hp : ∀ p ∈ ({3, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have ho : ∀ p ∈ ({3, 5} : Finset ℕ), 2 < p := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hs : ({5} : Finset ℕ) ⊆ SingularRatio.activePrimes {3, 5} 3 := by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact SingularRatio.mem_activePrimes.mpr ⟨by simp, by decide⟩
  have h := SingularRatio.classes_in_dyadic_row
    (left := (∅ : Finset ℕ)) 3 2 3 2 hp ho hs (empty_subset _)
  simpa [SingularRatio.modulus] using h

/-- Translation by the nonzero element contributes a negative amount, and the full pair sum is 1. -/
theorem signedFiberTranslationSum :
    (∑ a : Fin 2, ∑ x : Fin 2, (if x = 0 then (2 : ℝ) else -1) *
      (if x + a = 0 then (2 : ℝ) else -1)) = 1 := by
  rw [FiberPairs.sum_translation_pairs (fun x : Fin 2 => if x = 0 then 2 else -1)]
  norm_num [Fin.sum_univ_two]

/-- Two shells supported in the same cell have total second moment at most `1/4`. -/
theorem twoShellsInOneCell :
    (∑ i ∈ range 2, (∑ _k ∈ range 2, if i = 0 then (1 / 4 : ℝ) else 0) ^ 2) ≤ 1 / 4 :=
  CellMoment.two_shells_single_occupied_cell

/-- The two blocks have errors `-1/4` and `1/2`, with signed mean `1/8`. -/
theorem twoBlocksWithSignedError :
    (1 / 8 : ℝ) < ∑ i ∈ ({true, false} : Finset Bool),
      (1 / 2) * max 0 ((if i then 1 else 0) - 1 / 4) := by
  let s : Finset Bool := {true, false}
  let w : Bool → ℝ := fun _ => 1 / 2
  let x : Bool → ℝ := fun i => if i then 3 / 4 else 1 / 2
  let v : Bool → ℝ := fun i => if i then 1 else 0
  have hsum (f : Bool → ℝ) : (∑ i ∈ s, f i) = f true + f false := by simp [s]
  exact BlockExcess.signed_threshold s w x v (by intro i hi; norm_num [w])
    (by norm_num [hsum, w]) (by norm_num [hsum, w, x]) (by norm_num [hsum, w, x, v])

/-- Substitution by a cosine yields a transfer bound with a doubled angle on the right. -/
theorem DigitGateMomentsKitDemo (θ : ℝ) :
    (Real.exp (2 / 5 * Real.cos θ) * (1 + 6 / 125 * Real.cos θ) +
      Real.exp (-(2 / 5 * Real.cos θ)) * (1 - 6 / 125 * Real.cos θ)) / 2 ≤
        2101 / 2000 * (1 + 6 / 125 * Real.cos (2 * θ)) := by
  rw [Real.cos_two_mul]
  exact BlockTilt.transfer_kernel (Real.abs_cos_le_one θ)

end DigitalAdditiveResearchExamples
end
end GoldbachCircleToolkit.DigitGateMomentsKit

namespace GoldbachCircleToolkit.DigitGateMomentsKit
section
namespace DigitalAdditiveResearchExamples

open MeasureTheory ProbabilityTheory Real

/-- With counting measure on three atoms, two observations are exactly on the
excluded endpoints. Tilting by log 2 with step twice that gives a strictly
positive lower bound using only the three moment values. -/
theorem threeAtomTiltDemo :
    (11 / 64 : ℝ) ≤ Measure.count.real {i : Fin 3 | -1 < (i.val : ℝ) - 1 ∧ (i.val : ℝ) - 1 < 1} := by
  let D : Fin 3 → ℝ := fun i => (i.val : ℝ) - 1
  have hm (v : ℝ) :
      mgf D Measure.count v = (exp v)⁻¹ + 1 + exp v := by
    unfold mgf
    rw [integral_count, Fin.sum_univ_three]
    norm_num [D, Real.exp_neg]
  have hu : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have hh : 0 ≤ 2 * log 2 := by positivity
  have hi (v : ℝ) : Integrable (fun i => exp (v * D i)) Measure.count := Integrable.of_finite
  have he : exp (log 2) = 2 := exp_log (by norm_num)
  have he₂ : exp (2 * log 2) = 4 := by rw [two_mul, Real.exp_add, he]; norm_num
  have hL : mgf D Measure.count (log 2 - 2 * log 2) ≤ 7 / 2 := by
    rw [hm, Real.exp_sub, he, he₂]
    norm_num
  have hC : 7 / 2 ≤ mgf D Measure.count (log 2) := by
    rw [hm, he]
    norm_num
  have hR : mgf D Measure.count (log 2 + 2 * log 2) ≤ 73 / 8 := by
    rw [hm, Real.exp_add, he, he₂]
    norm_num
  refine le_trans ?_ (IntervalTilt.lower_le_measure_of_three_moments
    (measurable_of_finite D) hu hh (hi _) (hi _) hL hC hR (-1) 1)
  norm_num [Real.exp_neg, he₂, he]

end DigitalAdditiveResearchExamples
end
end GoldbachCircleToolkit.DigitGateMomentsKit

namespace GoldbachCircleToolkit
open MeasureTheory ProbabilityTheory Real
open GoldbachCircleToolkit.DigitGateMomentsKit.IntervalTilt

namespace Interval64

/-- The two numerical moment certificates force at least 1/250 of the
probability into the open interval (0.64, 5.76). -/
theorem interval_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D)
    (h₂ : Integrable (fun x => exp (2 * D x)) μ)
    (hc : 538 / 100 ≤ mgf D μ 1) (hr : mgf D μ 2 ≤ 435) :
    1 / 250 ≤ μ.real {x | 64 / 100 < D x ∧ D x < 576 / 100} := by
  have scale (x : ℝ) (hx : x < 1) : exp (64 * x) ≤ (1 / (1 - x)) ^ 64 := by
    have h : exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - x), mul_comm, ← le_div_iff₀ (exp_pos x),
        one_div, ← Real.exp_neg]
      linarith [Real.add_one_le_exp (-x)]
    rw [show (64 : ℝ) = ↑(64 : ℕ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le h _
  have ha : exp (64 / 100) ≤ 191 / 100 := by
    rw [show (64 / 100 : ℝ) = 64 * (1 / 100) by norm_num]
    exact (scale _ (by norm_num)).trans (by norm_num)
  have hb : exp (576 / 100) ≤ 419 := by
    rw [show (576 / 100 : ℝ) = 64 * (9 / 100) by norm_num]
    exact (scale _ (by norm_num)).trans (by norm_num)
  have hn : exp (-(576 / 100)) ≤ 403 / 100000 := by
    rw [show (-(576 / 100) : ℝ) = 64 * (-9 / 100) by norm_num]
    exact (scale _ (by norm_num)).trans (by norm_num)
  have hl : Integrable (fun x => exp ((1 - 1) * D x)) μ := by simp
  have hu : Integrable (fun x => exp ((1 + 1) * D x)) μ := by
    simpa only [one_add_one_eq_two] using h₂
  have hL : mgf D μ (1 - 1) ≤ 1 := by simp
  have hR : mgf D μ (1 + 1) ≤ 435 := by simpa only [one_add_one_eq_two] using hr
  refine le_trans ?_ (lower_le_measure_of_three_moments hD (by norm_num) (by norm_num)
    hl hu hL hc hR (64 / 100) (576 / 100))
  rw [le_div_iff₀ (exp_pos _)]
  simp only [one_mul, neg_mul, mul_one]
  linarith only [ha, hb, hn]

end Interval64
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! A two-mode example on (0,1] with the exponential moments as explicit inputs.
The endpoints of the target interval are excluded. -/

open MeasureTheory ProbabilityTheory Real CosineTransfer

namespace IntervalExample

noncomputable def V : ℝ → ℝ := potential 10 (-3) 30

theorem V_eq (x : ℝ) :
    V x = 1 / 3 * cos (2 * π * x) - 1 / 10 * cos (4 * π * x) := by
  norm_num [V, potential, wave]
  rw [show 2 * π * 2 * x = 4 * π * x by ring]
  ring

noncomputable def D (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 64, V ((3 : ℝ)^i * x)

theorem continuous_D : Continuous D := by
  unfold D V
  exact continuous_finsetSum _ fun i _ =>
    (continuous_potential _ _ _).comp (continuous_const.mul continuous_id)

theorem twice_D (x : ℝ) :
    2 * D x = ∑ i ∈ Finset.range 64, potential 20 (-6) 30 ((3 : ℝ)^i * x) := by
  rw [D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [V, potential]
  ring

/-- Two moment certificates give a lower bound on the probability for the average. -/
theorem interval_mass
    (h1 : 538 / 100 ≤ ∫ x in Set.Ioc (0 : ℝ) 1,
      exp (∑ i ∈ Finset.range 64, potential 10 (-3) 30 ((3 : ℝ)^i * x)))
    (h2 : (∫ x in Set.Ioc (0 : ℝ) 1,
      exp (∑ i ∈ Finset.range 64, potential 20 (-6) 30 ((3 : ℝ)^i * x))) ≤ 435) :
    1 / 250 ≤ (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
      {x | 1 / 100 < D x / 64 ∧ D x / 64 < 9 / 100} := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hi : Integrable (fun x => exp (2 * D x)) μ :=
    (Real.continuous_exp.comp ((continuous_const (y := (2 : ℝ))).mul continuous_D)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hc : 538 / 100 ≤ mgf D μ 1 := by
    simp only [mgf, one_mul]
    exact h1
  have hr : mgf D μ 2 ≤ 435 := by
    simp only [mgf, twice_D]
    exact h2
  have he : {x | 1 / 100 < D x / 64 ∧ D x / 64 < 9 / 100} =
      {x | 64 / 100 < D x ∧ D x < 576 / 100} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [he]
  exact Interval64.interval_mass continuous_D.measurable hi hc hr

end IntervalExample
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! The base-three, 64-step open interval bound with no moment assumptions.
The two independent integer witnesses refer to the same function D. -/

open MeasureTheory CosineTransfer
namespace IntervalExample

theorem first_moment :
    538 / 100 ≤ ∫ x in Set.Ioc (0:ℝ) 1, Real.exp (D x) := by
  exact le_trans (by norm_num) (Dense.mixed_one 64).1

theorem second_moment :
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (2 * D x)) ≤ 435 := by
  simp_rw [twice_D]
  exact le_trans (Dense.mixed_two 64).2 (by norm_num)

/-- Both endpoints are excluded. No probability or moment premise remains. -/
theorem certified :
    1 / 250 ≤ (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
      {x | 1 / 100 < D x / 64 ∧ D x / 64 < 9 / 100} := by
  apply interval_mass first_moment
  simpa only [twice_D] using second_moment

end IntervalExample
end GoldbachCircleToolkit
