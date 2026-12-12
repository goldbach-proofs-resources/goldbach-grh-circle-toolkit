/-
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ShortWindowConvolutionKit

open scoped BigOperators
open GoldbachCircleToolkit.CyclicSpectralTail GoldbachCircleToolkit.ShortWindowConvolution

namespace GoldbachCircleToolkitExamples

/-- Eight cells with a common Fourier bound give energy at most
`16 * B ^ 2` times the coefficient energy of the second signal. -/
theorem shortWindowConvolutionDemo (f g : ZMod 257 → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hFourier : ∀ j ∈ Finset.range 8, ∀ t : ZMod 257,
      ‖ZMod.dft (restrictSignal (shortSummandCell 127 16 j) (truncateSignal 127 f)) t‖ ≤ B) :
    (∑ n ∈ (Finset.Ico 64 80).image (fun n : ℕ => (n : ZMod 257)),
        Complex.normSq (cyclicConvolution (truncateSignal 127 f) g n)) ≤
      16 * B ^ 2 * ∑ n : ZMod 257, Complex.normSq (g n) := by
  have h := short_window_convolution_energy_le (q := 257) (b := 64) (w := 16) (L := 127)
    (by decide) (by decide) (by decide) (Finset.Ico 64 80) (by decide)
    f g (fun _ => B) (fun _ _ => hB) hFourier
  change _ ≤ (∑ _ ∈ Finset.range 8, B ^ 2) *
    (2 * ∑ n : ZMod 257, Complex.normSq (g n)) at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  convert h using 1
  ring

/-- Only the cell paired with the nonzero coefficient of the second signal
contributes to the bound. The same Fourier bound is available on both cells. -/
theorem shortWindowSparseConvolutionDemo (f g : ZMod 2 → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hzero : g 1 = 0)
    (hFourier : ∀ j t : ZMod 2, ‖ZMod.dft (restrictSignal {j} f) t‖ ≤ B) :
    Complex.normSq (cyclicConvolution f g 0) ≤ B ^ 2 * Complex.normSq (g 0) := by
  have hpart : ∀ a : ZMod 2, ∑ j : ZMod 2, restrictSignal {j} f a = f a := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [restrictSignal]
    · intro j _ hj
      simp [restrictSignal, Ne.symm hj]
    · simp
  have h := local_convolution_energy_le_of_cell_energies (Finset.univ : Finset (ZMod 2))
    ({0} : Finset (ZMod 2)) (fun j => {j}) f g (fun _ => B) hpart
    (fun _ _ => hB) (fun j _ t => hFourier j t)
  have h0 : summandDifference ({0} : Finset (ZMod 2)) {0} = {0} := by decide
  have h1 : summandDifference ({0} : Finset (ZMod 2)) {1} = {1} := by decide
  rw [Finset.sum_singleton, Finset.sum_eq_single (0 : ZMod 2)] at h
  · simpa [h0, mul_pow, Real.sq_sqrt (Complex.normSq_nonneg _)] using h
  · intro j _ hj
    have hj' : j = 1 := by fin_cases j <;> first | contradiction | rfl
    subst j
    simp [h1, hzero]
  · simp

end GoldbachCircleToolkitExamples
