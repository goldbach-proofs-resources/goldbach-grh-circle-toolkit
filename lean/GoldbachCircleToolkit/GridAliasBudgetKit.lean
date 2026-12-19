/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted aliasing bounds for finite Fourier grids

Each row samples a Laurent polynomial at all powers of a primitive root.
A frequency survives precisely on rows whose grid size divides it.
The rows may have repeated sizes, different multipliers and nonnegative weights.
For example, index a row by a pair of a colour and a modulus, and assign its
colour weight to every row of that colour. The frequency budget then charges
each surviving row with its own weight, including repetitions across colours.

The weighted bound handles arbitrary finite spectra. The uniform version
separates the constant coefficient, which survives on every grid.
-/

namespace GoldbachCircleToolkit.GridAliasBudgetKit

open Finset

/-- The average of the sampled character, including negative frequencies. -/
theorem root_average {v : ℕ} (hv : 0 < v) {ω : ℂ} (hw : IsPrimitiveRoot ω v)
    (h : ℤ) :
    (v : ℂ)⁻¹ * (∑ j ∈ range v, (ω ^ h) ^ j) = if (v : ℤ) ∣ h then 1 else 0 := by
  have hn : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  split
  · rename_i hh
    rw [(hw.zpow_eq_one_iff_dvd h).mpr hh]
    simp [hn]
  · rename_i hh
    have hne : ω ^ h - 1 ≠ 0 := sub_ne_zero.mpr (mt (hw.zpow_eq_one_iff_dvd h).mp hh)
    have hp : (ω ^ h) ^ v = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw.pow_eq_one, one_zpow]
    have hs := geom_sum_mul (ω ^ h) v
    rw [hp, sub_self] at hs
    rw [(mul_eq_zero.mp hs).resolve_right hne, mul_zero]

/-- Average of a finite Laurent polynomial over a full grid of size `v`. -/
noncomputable def gridMean (H : Finset ℤ) (c z : ℤ → ℂ) (v : ℕ) (ω : ℂ) : ℂ :=
  (v : ℂ)⁻¹ * (∑ j ∈ range v, ∑ h ∈ H, c h * z h * (ω ^ h) ^ j)

/-- A grid average keeps exactly the frequencies divisible by the grid size. -/
theorem gridMean_eq (H : Finset ℤ) (c z : ℤ → ℂ)
    {v : ℕ} (hv : 0 < v) {ω : ℂ} (hw : IsPrimitiveRoot ω v) :
    gridMean H c z v ω = ∑ h ∈ H with (v : ℤ) ∣ h, c h * z h := by
  rw [gridMean, sum_comm, mul_sum, sum_filter]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum, mul_left_comm, root_average hv hw]
  split <;> simp

variable {ι : Type*} {I : Finset ι} {H : Finset ℤ}
  {v : ι → ℕ} {ω : ι → ℂ} {w : ι → ℝ} {z : ι → ℤ → ℂ}
  (hv : ∀ i ∈ I, 0 < v i) (hw : ∀ i ∈ I, IsPrimitiveRoot (ω i) (v i))

include hv hw in
/-- A separate bound on the surviving weighted mass at each frequency controls
the weighted sum of the norms of the grid means. -/
theorem weighted_grid_bound (c : ℤ → ℂ) (b : ℤ → ℝ)
    (hwgt : ∀ i ∈ I, 0 ≤ w i)
    (hb : ∀ h ∈ H, ∑ i ∈ I with (v i : ℤ) ∣ h, w i * ‖z i h‖ ≤ b h) :
    ∑ i ∈ I, w i * ‖gridMean H c (z i) (v i) (ω i)‖ ≤ ∑ h ∈ H, ‖c h‖ * b h := by
  calc
    _ ≤ ∑ i ∈ I, ∑ h ∈ H, if (v i : ℤ) ∣ h then ‖c h‖ * (w i * ‖z i h‖) else 0 := by
      apply sum_le_sum
      intro i hi
      rw [gridMean_eq _ _ _ (hv i hi) (hw i hi), ← sum_filter]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hwgt i hi)).trans ?_
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro h _
      rw [Complex.norm_mul, mul_left_comm]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro h hh
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb h hh) (norm_nonneg _)

include hv hw in
/-- Unit-bounded multipliers with a common upper bound on the total weight
of rows dividing each nonzero frequency. The zero mode is charged separately. -/
theorem uniform_grid_bound (c : ℤ → ℂ) {D : ℝ} (h0 : 0 ∈ H)
    (hwgt : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, ∀ h ∈ H, (v i : ℤ) ∣ h → ‖z i h‖ ≤ 1)
    (hd : ∀ h ∈ H, h ≠ 0 → ∑ i ∈ I with (v i : ℤ) ∣ h, w i ≤ D) :
    ∑ i ∈ I, w i * ‖gridMean H c (z i) (v i) (ω i)‖ ≤
      (∑ i ∈ I, w i) * ‖c 0‖ + D * ∑ h ∈ H.erase 0, ‖c h‖ := by
  let b : ℤ → ℝ := fun h => if h = 0 then ∑ i ∈ I, w i else D
  refine (weighted_grid_bound hv hw c b hwgt ?_).trans ?_
  · intro h hh
    refine le_trans (b := ∑ i ∈ I with (v i : ℤ) ∣ h, w i) (sum_le_sum ?_) ?_
    · intro i hi
      obtain ⟨hi, hdiv⟩ := mem_filter.mp hi
      exact mul_le_of_le_one_right (hwgt i hi) (hz i hi h hh hdiv)
    · by_cases he : h = 0
      · simp [he, b]
      · simpa [b, he] using hd h hh he
  · rw [← add_sum_erase _ _ h0, mul_sum]
    apply add_le_add
    · simp [b, mul_comm]
    · apply sum_le_sum
      intro h hh
      simp [b, (mem_erase.mp hh).1, mul_comm]

include hv hw in
/-- In the unweighted case it suffices to count rows. Each row may contribute
any real quantity bounded above by the norm of its grid mean. -/
theorem sum_le_of_grid_majorant {c : ℤ → ℂ} {D : ℕ} (h0 : 0 ∈ H)
    (hz : ∀ i ∈ I, ∀ h ∈ H, (v i : ℤ) ∣ h → ‖z i h‖ ≤ 1)
    (hd : ∀ h ∈ H, h ≠ 0 → (I.filter fun i => (v i : ℤ) ∣ h).card ≤ D)
    (m : ι → ℝ) (hm : ∀ i ∈ I, m i ≤ ‖gridMean H c (z i) (v i) (ω i)‖) :
    ∑ i ∈ I, m i ≤ I.card * ‖c 0‖ + D * ∑ h ∈ H.erase 0, ‖c h‖ := by
  refine (sum_le_sum hm).trans ?_
  have h := uniform_grid_bound hv hw c (D := D) h0 (w := fun _ => 1)
    (fun _ _ => zero_le_one) hz (fun h hh hn => by simpa using hd h hh hn)
  simpa using h

end GoldbachCircleToolkit.GridAliasBudgetKit
