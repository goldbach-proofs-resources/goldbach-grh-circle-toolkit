/-
Copyright (c) 2026 The Goldbach Circle Toolkit contributors.

Worked drop-in examples for `GoldbachCircleToolkit.DivisorMultiplicityFactor`: multiplicity-aware
zero factorizations of a function analytic on a disk, on four concrete shapes.
-/
import GoldbachCircleToolkit.DivisorMultiplicityFactorKit

open Complex Set Metric Filter
open scoped BigOperators Topology

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DivisorMultiplicityFactor

/-- A nowhere vanishing analytic function has no zero in the closed disk, so the zero set is empty
and the cofactor is the function itself on the disk. -/
theorem divisorPolyFactorConstDemo (c : ℂ) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, (1 : ℂ) = g z := by
  obtain ⟨Z, g, hZ, hg_an, -, hg_id⟩ :=
    exists_divisorPoly_factor (f := fun _ => (1 : ℂ)) hr hrR analyticOnNhd_const
      ⟨c, Metric.mem_ball_self (lt_trans hr hrR), one_ne_zero⟩
  have hZ0 : Z = ∅ := Finset.coe_injective (by rw [hZ]; ext ρ; simp)
  refine ⟨g, hg_an, fun z hz => ?_⟩
  have h := hg_id z hz
  rw [hZ0, Finset.prod_empty, one_mul] at h
  exact h

/-- The double zero of `(z - c) ^ 2` at `c` is detected with multiplicity two, and the cofactor is
analytic on the disk and nonzero at `c`. -/
theorem divisorPolyFactorSqDemo (c : ℂ) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    analyticOrderNatAt (fun z : ℂ => (z - c) ^ 2) c = 2 ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧ g c ≠ 0 ∧
        ∀ z ∈ Metric.ball c R, (z - c) ^ 2 = (z - c) ^ 2 * g z := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - c) c := analyticAt_id.sub analyticAt_const
  have h1 : analyticOrderNatAt (fun z : ℂ => z - c) c = 1 := by
    rw [analyticOrderNatAt, analyticOrderAt_id_sub_const_self, ENat.toNat_one]
  have hord : analyticOrderNatAt (fun z : ℂ => (z - c) ^ 2) c = 2 := by
    rw [show (fun z : ℂ => (z - c) ^ 2) = (fun z : ℂ => z - c) ^ 2 from rfl,
      analyticOrderNatAt_pow hlin 2, h1]
    norm_num
  have hmem : c + (r : ℂ) ∈ Metric.ball c R := by
    rw [Metric.mem_ball, Complex.dist_eq, show c + (r : ℂ) - c = (r : ℂ) by ring]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR
  have hne : (c + (r : ℂ) - c) ^ 2 ≠ 0 := by
    rw [show c + (r : ℂ) - c = (r : ℂ) by ring]
    exact pow_ne_zero 2 (by simp [hr.ne'])
  obtain ⟨Z, g, hZ, hg_an, hg_ne, hg_id⟩ :=
    exists_divisorPoly_factor (f := fun z : ℂ => (z - c) ^ 2) hr hrR
      (fun _ _ => (analyticAt_id.sub analyticAt_const).pow 2) ⟨c + (r : ℂ), hmem, hne⟩
  have hZ0 : Z = {c} := Finset.coe_injective (by
    rw [hZ]
    ext ρ
    simp only [Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hsq⟩
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rintro rfl
      exact ⟨Metric.mem_closedBall_self (le_of_lt hr), by simp⟩)
  refine ⟨hord, g, hg_an, ?_, fun z hz => ?_⟩
  · exact hg_ne c (by rw [hZ0]; exact Finset.mem_singleton_self c)
  · have h := hg_id z hz
    rw [hZ0, Finset.prod_singleton, hord] at h
    exact h

/-- A simple zero: the linear function `z - c` factors with multiplicity one. -/
theorem divisorPolyFactorLinearDemo (c : ℂ) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧ g c ≠ 0 ∧
      ∀ z ∈ Metric.ball c R, z - c = (z - c) * g z := by
  have h1 : analyticOrderNatAt (fun z : ℂ => z - c) c = 1 := by
    rw [analyticOrderNatAt, analyticOrderAt_id_sub_const_self, ENat.toNat_one]
  have hmem : c + (r : ℂ) ∈ Metric.ball c R := by
    rw [Metric.mem_ball, Complex.dist_eq, show c + (r : ℂ) - c = (r : ℂ) by ring]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR
  have hne : (c + (r : ℂ) - c) ≠ 0 := by
    rw [show c + (r : ℂ) - c = (r : ℂ) by ring]
    exact Complex.ofReal_injective.ne hr.ne'
  obtain ⟨Z, g, hZ, hg_an, hg_ne, hg_id⟩ :=
    exists_divisorPoly_factor (f := fun z : ℂ => z - c) hr hrR
      (fun _ _ => analyticAt_id.sub analyticAt_const) ⟨c + (r : ℂ), hmem, hne⟩
  have hZ0 : Z = {c} := Finset.coe_injective (by
    rw [hZ]
    ext ρ
    simp only [Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hsub⟩
      exact sub_eq_zero.mp hsub
    · rintro rfl
      exact ⟨Metric.mem_closedBall_self (le_of_lt hr), by simp⟩)
  refine ⟨g, hg_an, ?_, fun z hz => ?_⟩
  · exact hg_ne c (by rw [hZ0]; exact Finset.mem_singleton_self c)
  · have h := hg_id z hz
    rw [hZ0, Finset.prod_singleton, h1, pow_one] at h
    exact h

/-- Consistency with the multiplicity-free divisor factorization: if every zero in the closed disk
is simple, the multiplicity-weighted product collapses to the unweighted product over the zero set. -/
theorem divisorPolyFactorSimpleFormDemo {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0)
    (hord : ∀ ρ ∈ Metric.closedBall c r, f ρ = 0 → analyticOrderNatAt f ρ = 1) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ),
      (↑Z : Set ℂ) = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0} ∧
      AnalyticOnNhd ℂ g (Metric.ball c R) ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z ∈ Metric.ball c R, f z = (∏ ρ ∈ Z, (z - ρ)) * g z := by
  obtain ⟨Z, g, hZ, hg_an, hg_ne, hg_id⟩ := exists_divisorPoly_factor hr hrR hf hne
  refine ⟨Z, g, hZ, hg_an, hg_ne, fun z hz => ?_⟩
  have hprod : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) = ∏ ρ ∈ Z, (z - ρ) := by
    refine Finset.prod_congr rfl (fun ρ hρ => ?_)
    have hmem : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at hmem
    rw [hord ρ hmem.1 hmem.2, pow_one]
  rw [hg_id z hz, hprod]

end GoldbachCircleToolkitExamples
