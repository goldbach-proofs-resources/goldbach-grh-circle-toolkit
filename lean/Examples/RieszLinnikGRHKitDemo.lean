import GoldbachCircleToolkit.RieszLinnikGRHKit

namespace GoldbachCircleToolkitExamples

open Complex
open GoldbachCircleToolkit.RegularizedLSeriesMellin
open GoldbachCircleToolkit.RieszLinnikGRH

/-! ## Worked examples for `RieszLinnikGRHKit`

The examples exercise every layer of `RieszLinnikGRHKit`:
* `rieszLinnikHoloZetaReTwoDemo` and `rieszLinnikHoloZetaStripBoundDemo` test the `Re s = 2`
  lower bound and `Re s ≥ 5/8` growth bound for `holoZeta`;
* `rieszLinnikPoleTermDemo` evaluates the `s = 1` pole integral at `x = 10` without residues;
* `rieszLinnikContourShiftDemo` runs the `Re s = 2 → 3/4` contour shift on `G = 1` at `x = 16`;
* `rieszLinnikVonMangoldtDemo` and `rieszLinnikTheoremDemo` exercise the GRH-conditional Riesz
  von Mangoldt asymptotic and Linnik's theorem end to end. -/

/-- Uniform lower bound `1/4 ≤ ‖holoZeta 2‖` on the vertical line `Re s = 2`. -/
theorem rieszLinnikHoloZetaReTwoDemo : (1 / 4 : ℝ) ≤ ‖holoZeta (2 : ℂ)‖ :=
  norm_holoZeta_re_two_ge (by simp)

/-- Quadratic strip upper bound for `holoZeta` at `s = 3/4`. -/
theorem rieszLinnikHoloZetaStripBoundDemo :
    ‖holoZeta (3 / 4 : ℂ)‖ ≤ 4 * (1 + ‖(3 / 4 : ℂ)‖) ^ 2 :=
  norm_holoZeta_le_of_re_ge (by norm_num)

/-- Residue-free evaluation of the `s = 1` pole term in the Riesz inverse Mellin transform at `x = 10`. -/
theorem rieszLinnikPoleTermDemo :
    mellinInv 2 (fun s : ℂ => (1 / (s - 1)) / (s * (s + 1))) (1 / 10) =
      ((10 / 2 - 1 + 1 / (2 * 10) : ℝ) : ℂ) :=
  mellinInv_pole_term (by norm_num)

/-- Applying the vertical contour shift `Re s = 2 → 3/4` to the constant function `G(s) = 1`
at `x = 16`. -/
theorem rieszLinnikContourShiftDemo :
    ‖mellinInv 2 (fun s : ℂ => (1 : ℂ) / (s * (s + 1))) (1 / 16)‖ ≤
      10 * 1 * (16 : ℝ) ^ (3 / 4 : ℝ) := by
  refine norm_mellinInv_shift_le (G := fun _ => (1 : ℂ)) (K := 1) (x := 16)
    (by norm_num) (by norm_num) (differentiableOn_const 1) (fun s _ _ => ?_)
  have hlog : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  simp only [norm_one, one_mul]
  linarith

/-- Explicit Riesz-weighted von Mangoldt asymptotic at `x = 100` under GRH. -/
theorem rieszLinnikVonMangoldtDemo
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ‖rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 100 -
      ((100 / 2 - 1 + 1 / (2 * 100) : ℝ) : ℂ)‖ ≤ 107520 * (100 : ℝ) ^ (3 / 4 : ℝ) :=
  rieszMeanSum_vonMangoldt_bound hGRH (by norm_num)

/-- End-to-end invocation of Linnik's theorem under a pluggable GRH hypothesis. -/
theorem rieszLinnikTheoremDemo
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ L : ℕ, ∀ m c : ℕ, 2 ≤ m → c.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m ^ L :=
  linnik_of_grh hGRH

end GoldbachCircleToolkitExamples
