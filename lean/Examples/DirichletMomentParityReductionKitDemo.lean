/-
Copyright (c) 2026 qdvtn. All rights reserved.
Copyright (c) 2026 vege114514. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Examples of modulus-divisibility comparison, upper error transfer, and odd-character moments.
-/
import GoldbachCircleToolkit.DirichletMomentParityReductionKit

namespace GoldbachCircleToolkit.DirichletMomentParityReductionKitExamples

/-- A square modulus gives a smaller sum, even for a non-unit residue. -/
theorem squareModulusDemo (q a : ℕ) (x : ℝ) :
    psiAP (q ^ 2) a x ≤ psiAP q a x := by
  exact psiAP_le_of_dvd ⟨q, pow_two q⟩ a x

/-- Divisibility alone suffices for the zero modulus as well. -/
theorem zeroModulusDemo (m a : ℕ) (x : ℝ) :
    psiAP 0 a x ≤ psiAP m a x := by
  exact psiAP_le_of_dvd (dvd_zero m) a x

/-- Equal totients permit upper error transfer without changing the budget. -/
theorem equalTotientDemo {m q a : ℕ} (hmq : m ∣ q)
    (htot : q.totient = m.totient) {x B : ℝ}
    (h : psiAP m a x - x / (m.totient : ℝ) ≤ B) :
    psiAP q a x - x / (q.totient : ℝ) ≤ B := by
  exact psiAP_error_upper_of_dvd hmq htot h

/-- The residue 3 is not coprime to 18; the single-sided bound still transfers. -/
theorem noncoprimeResidueDemo {x B : ℝ}
    (h : psiAP 9 3 x - x / (9 : ℕ).totient ≤ B) :
    psiAP 18 3 x - x / (18 : ℕ).totient ≤ B := by
  exact psiAP_two_mul_error_upper_of_odd (by decide : Odd 9) h

/-- A reflection-invariant second weight annihilates the odd cross moment of any first weight. -/
theorem evenWeightCrossMomentDemo {N : ℕ} [NeZero N] (f g : (ZMod N)ˣ → ℂ)
    (hg : ∀ u, g (-u) = g u) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
      (∑ u, f u * χ (u : ZMod N)) * (∑ v, g v * star (χ (v : ZMod N)))) = 0 := by
  have h := oddChar_crossMoment f g
  simp only [hg, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end GoldbachCircleToolkit.DirichletMomentParityReductionKitExamples
