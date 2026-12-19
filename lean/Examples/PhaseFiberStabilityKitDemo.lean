/-
PhaseFiberStabilityKitDemo.lean
Independent implementation by ZanyDReam. Apache-2.0.

Two equal inputs on a probability space force a persistent positive
correlation at lag one by many_stable_positive.
-/
import GoldbachCircleToolkit.PhaseFiberStabilityKit

namespace GoldbachCircleToolkit.PhaseFiberStabilityKit

open Finset MeasureTheory

/-- The same lag survives every rotation in a positive-radius neighborhood
of either sign of the reference phase. -/
theorem lagOneDemo {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (a : ℂ) (ha : ‖a‖ = 1) (hdist : ‖1 - a ^ 2‖ ≤ 1 / 2) :
    0 < corr μ (fun _ => ({0, 1} : Finset ℤ)) (fun _ => a)
      (fun _ _ => 1) (fun _ i j => j - i) 1 := by
  let s : Y → Finset ℤ := fun _ => {0, 1}
  let δ : Y → ℤ → ℤ → ℤ := fun _ i j => j - i
  have hk : ∀ᵐ y ∂μ, ∀ h : ℤ, ∀ i ∈ s y,
      ((s y).filter (fun j => δ y i j = h)).card ≤ 1 := by
    filter_upwards with y h i _
    apply card_le_one.mpr
    intro j hj k hk'
    have eq : j - i = k - i := (mem_filter.mp hj).2.trans (mem_filter.mp hk').2.symm
    omega
  have hd : ∀ᵐ y ∂μ, ∀ i ∈ s y, ∀ j ∈ s y,
      δ y i j = 0 ∨ δ y i j ∈ ({1} : Finset ℤ) ∨ -δ y i j ∈ ({1} : Finset ℤ) := by
    filter_upwards with y
    norm_num [s, δ]
  obtain ⟨H, hH, hsize, hpos⟩ := many_stable_positive (μ := μ) {1} (by simp)
    s (fun _ => 1) (fun _ _ => 1) δ 1 (L := 4) (E := 2) (t := 1 / 2) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (by filter_upwards with y i _ j _; simp [δ]) hd hk
    (fun _ _ => by unfold s δ; exact integrable_const _) (by unfold s; exact integrable_const _)
    (by norm_num [s]) (by norm_num [s, readout])
  have hmem : (1 : ℤ) ∈ H := by
    by_contra hn
    have hempty : H = ∅ := eq_empty_of_forall_notMem fun h hh =>
      hn ((mem_singleton.mp (hH hh) : h = 1) ▸ hh)
    norm_num [hempty] at hsize
  refine hpos (fun _ => a) (by simp [ha]) ?_ 1 hmem (by unfold s δ; exact integrable_const _)
  filter_upwards with y
  norm_num
  linarith

end GoldbachCircleToolkit.PhaseFiberStabilityKit
