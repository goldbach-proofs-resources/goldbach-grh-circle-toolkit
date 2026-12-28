/- Copyright (c) 2026 hongwei-2026. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AdaptiveWindowEnergyKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.AdaptiveWindowEnergy

namespace GoldbachCircleToolkitExamples.AdaptiveWindowEnergyDemo

/-- Each residue class chooses its own interval. The input point energy is paid once. -/
theorem residueMovingWindowsDemo (q X : ℕ) (f : ℕ → ℂ) (lo hi : ℕ → ℕ) (E Z : ℝ)
    (hX : 0 < X) (hE : 0 < E) (hZ : 0 < Z)
    (horder : ∀ b ∈ range q, lo b ≤ hi b) (hhi : ∀ b ∈ range q, hi b ≤ X)
    (hprefix : ∀ Y : ℕ, Y ≤ X →
      (∑ b ∈ range q, ‖∑ k ∈ Ioc 0 Y, (if k % q = b then f k else 0)‖^2) ≤ E)
    (hpoint : (∑ k ∈ Ioc 0 X, ‖f k‖^2) ≤ Z) :
    (∑ b ∈ range q, ‖∑ k ∈ Ioc (lo b) (hi b), (if k % q = b then f k else 0)‖^2) ≤
      16*Real.sqrt ((X : ℝ)*E*Z) := by
  exact fiber_optimized_interval_energy (range q) (fun k => k % q) f X lo hi E Z
    hX hE hZ horder hhi hprefix hpoint

/-- On X = L squared, a mesh of step L gives a square-root loss from grid inputs alone. -/
theorem residueSquareMeshDemo (q L : ℕ) (f : ℕ → ℂ) (lo hi : ℕ → ℕ)
    (hL : 0 < L) (horder : ∀ b ∈ range q, lo b ≤ hi b)
    (hhi : ∀ b ∈ range q, hi b ≤ L^2)
    (hgrid : ∀ j ∈ Icc 1 (L^2/L),
      prefixEnergy (range q) (fiberProfile (fun k => k % q) f) (L*j) ≤ 1)
    (hpoint : (∑ k ∈ Ioc 0 (L^2), ‖f k‖^2) ≤ 1) :
    intervalEnergy (range q) (fiberProfile (fun k => k % q) f) lo hi ≤ 16*(L : ℝ) := by
  have hh := fiber_adaptive_interval_energy (range q) (fun k => k % q) f
    (L^2) L lo hi 1 1 hL horder hhi hgrid hpoint
  have hdiv : L^2/L = L := by simp [pow_two, Nat.ne_of_gt hL]
  have htail : ((L-1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  rw [hdiv] at hh
  nlinarith only [hh,htail]

/-- Step one needs no point-energy hypothesis, including when every signal vanishes. -/
theorem stepOneWindowsDemo {ι V : Type*} [SeminormedAddCommGroup V]
    (I : Finset ι) (f : ι → ℕ → V) (X : ℕ) (lo hi : ι → ℕ) (E : ℝ)
    (horder : ∀ i ∈ I, lo i ≤ hi i) (hhi : ∀ i ∈ I, hi i ≤ X)
    (hprefix : ∀ Y : ℕ, Y ≤ X → prefixEnergy I f Y ≤ E) :
    intervalEnergy I f lo hi ≤ 8*(X : ℝ)*E := by
  have hg (j : ℕ) (hj : j ∈ Icc 1 (X/1)) : prefixEnergy I f (1*j) ≤ E := by
    simpa only [one_mul] using hprefix j (by simpa using (mem_Icc.mp hj).2)
  simpa using adaptive_interval_energy I f X 1 lo hi E (pointEnergy I f X)
    (by decide) horder hhi hg le_rfl

end GoldbachCircleToolkitExamples.AdaptiveWindowEnergyDemo
