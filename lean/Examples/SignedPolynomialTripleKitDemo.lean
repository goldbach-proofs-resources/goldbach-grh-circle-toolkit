import GoldbachCircleToolkit.SignedPolynomialTripleKit

/-!
# A cubic with one negative sign

The two exclusions still leave solutions when the residual vanishes.
For instance, (0, 0, 1) gives s = t = -1 for the cube.
-/

open Finset Polynomial
open GoldbachCircleToolkit.SignedPolynomialTriple
namespace GoldbachCircleToolkit.SignedPolynomialTripleDemo

/-- Count a full filtered box, including the case t = s³. -/
theorem signedPolynomialTripleKitDemo {ε : ℝ} (hp : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 1 ≤ N → ∀ s t : ℤ,
      let A := Icc (0 : ℤ) N
      let T := (A ×ˢ A ×ˢ A).filter fun r =>
        r.1 + r.2.1 - r.2.2 = s ∧ r.1^3 + r.2.1^3 - r.2.2^3 = t ∧
          r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2
      (T.card : ℝ) ≤ L * (N : ℝ)^ε := by
  obtain ⟨L, pos, bound⟩ := card_le_rpow (X^3 : ℤ[X]) (by simp) hp
  refine ⟨L, pos, ?_⟩
  intro N hn s t A T
  apply bound N hn s t T
  · intro r hr
    simpa only [eval_pow, eval_X] using (mem_filter.mp hr).2
  intro r hr
  obtain ⟨a, pair⟩ := mem_product.mp (mem_filter.mp hr).1
  obtain ⟨b, c⟩ := mem_product.mp pair
  obtain ⟨lo, hi⟩ := mem_Icc.mp c
  exact ⟨a, b, mem_Icc.mpr ⟨by omega, hi⟩⟩

/-- For a nonzero residual the same cubic gives a finite divisor estimate,
even without a box. -/
theorem cubicDivisorDemo {T : Finset (ℤ × ℤ × ℤ)} {s t : ℤ} (h : t ≠ s^3)
    (mem : ∀ r ∈ T, r.1 + r.2.1 - r.2.2 = s ∧ r.1^3 + r.2.1^3 - r.2.2^3 = t ∧
      r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2) :
    T.card ≤ 4 * (t - s^3).natAbs.divisors.card := by
  have f : IsFiber (X^3 : ℤ[X]) s t T := by
    intro r hr
    simpa only [eval_pow, eval_X] using mem r hr
  have b := card_le_of_ne (by simp) f (by simpa using h)
  simp only [eval_pow, eval_X, natDegree_X_pow] at b
  omega

/-- A noncancelling solution in the zero-residual case. -/
theorem cubicZeroDemo : IsFiber (X^3 : ℤ[X]) (-1) (-1) {(0, 0, 1)} := by
  norm_num [IsFiber]

end GoldbachCircleToolkit.SignedPolynomialTripleDemo
