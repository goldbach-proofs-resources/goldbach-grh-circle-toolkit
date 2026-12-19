/-
Copyright (c) 2026 wuyichao71. Released under the Apache 2.0 license.
-/
import GoldbachCircleToolkit.IntervalMultiplicativeEnergyKit

open GoldbachCircleToolkit.IntervalMultiplicativeEnergy

namespace GoldbachCircleToolkitExamples

/-- The multiplicative energy of `[1, N]` with itself is at most `(N (1 + log (N + 1)))²`. -/
theorem intervalMultiplicativeEnergyDemo (N : ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 = x.2.1 * x.2.2)).card
      ≤ ((N : ℝ) * (1 + Real.log (N + 1))) ^ 2 := by
  rw [sq]
  exact energy_le N N

/-- Hölder with `ℓ = 2`: `Σ ν X ≤ (Σ ν)^{1/2} (Σ ν²)^{1/4} (Σ X⁴)^{1/4}`. -/
theorem holderThreeExponentDemo {ι : Type*} (s : Finset ι) (ν X : ι → ℝ)
    (hν : ∀ i ∈ s, 0 ≤ ν i) (hX : ∀ i ∈ s, 0 ≤ X i) :
    ∑ i ∈ s, ν i * X i ≤ (∑ i ∈ s, ν i) ^ ((1 : ℝ) / 2) *
      (∑ i ∈ s, ν i ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) * (∑ i ∈ s, X i ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
  have h := holder3 s ν X hν hX 2 (by norm_num)
  norm_num at h ⊢
  exact h

end GoldbachCircleToolkitExamples
