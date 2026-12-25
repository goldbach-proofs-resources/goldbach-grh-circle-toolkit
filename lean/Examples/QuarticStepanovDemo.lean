import GoldbachCircleToolkit.QuarticStepanov

/-!
# Counting fourth roots of a cubic

Eisenstein's criterion at X verifies geometric irreducibility. This gives
a uniform point estimate and a lower bound on the number of solutions
when the prime is at least 2809.
-/

namespace GoldbachCircleToolkit.QuarticStepanov
open Finset Polynomial

namespace Examples
variable {K : Type*} [Field K]

/-- A simple zero of the right-hand side at zero gives the Eisenstein condition at X. -/
theorem simple_zero (Q : K[X]) (h0 : Q.coeff 0 = 0) (h1 : Q.coeff 1 ≠ 0) :
    Irreducible (X^4 - C Q) := by
  let I := Ideal.span {(X : K[X])}
  have hP : I.IsPrime := (Ideal.span_singleton_prime (by exact X_ne_zero)).mpr prime_X
  have he := degree_X_pow_sub_C (by decide : 0 < 4) Q
  have hm : (X^4 - C Q).Monic := monic_X_pow_sub_C Q (by decide)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact hP.one_notMem
  · intro n hn
    rw [he] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega), zero_sub, coeff_C]
    by_cases h : n = 0
    · rw [ite_eq_left h, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
      exact X_dvd_iff.mpr h0
    · simp [h]
  · rw [he]; norm_num
  · rw [coeff_sub, coeff_X_pow, ite_eq_right (by decide), zero_sub, coeff_C_zero,
      Ideal.neg_mem_iff, show I = Ideal.span {(X : K[X])} from rfl,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    exact h1 ((X_pow_dvd_iff.mp h) 1 (by decide))

/-- The error estimate for the curve y⁴ = x³ + x over every prime field. -/
theorem cubic (p : ℕ) [Fact p.Prime] :
    |(((univ : Finset (ZMod p × ZMod p)).filter
      fun u => u.2^4 = u.1^3 + u.1).card : ℝ) - p| ≤ 52 * Real.sqrt p := by
  let Q := (X^3 + X : (ZMod p)[X])
  have hd : Q.natDegree = 3 := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  let K := AlgebraicClosure (ZMod p)
  have hi := simple_zero (X^3 + X : K[X]) (by simp [coeff_X_pow, coeff_X])
    (by simp [coeff_X_pow, coeff_X])
  have he := estimate (X^4) Q (monic_X_pow 4) (natDegree_X_pow 4)
    (by omega) (by omega) (by simpa only [Q, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_add, map_pow] using hi)
  simpa only [Q, eval_pow, eval_add, eval_X] using he

/-- For primes at least 53² the cubic example has at least 53 solutions. -/
theorem many_points (p : ℕ) [Fact p.Prime] (hp : 2809 ≤ p) :
    53 ≤ ((univ : Finset (ZMod p × ZMod p)).filter
      fun u => u.2^4 = u.1^3 + u.1).card := by
  have hs : 53 ≤ Real.sqrt (p:ℝ) := by
    have h : (2809:ℝ) ≤ p := by exact_mod_cast hp
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have h := (abs_le.mp (cubic p)).1
  have hn : (53:ℝ) ≤ ((univ : Finset (ZMod p × ZMod p)).filter
      fun u => u.2^4 = u.1^3 + u.1).card := by
    nlinarith only [hs, h, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  exact_mod_cast hn

end Examples

end GoldbachCircleToolkit.QuarticStepanov
