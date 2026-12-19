import GoldbachCircleToolkit.RoughMoebiusTransferKit

namespace GoldbachCircleToolkitExamples
open Finset ArithmeticFunction GoldbachCircleToolkit.RoughMoebiusTransfer
open scoped ArithmeticFunction.Moebius

/-- For a Dirichlet character, bound the harmonic loss by a logarithm
and charge at most one block of multiples per prime dividing j. -/
theorem roughCharacterDemo {q z X j : ℕ} (χ : DirichletCharacter ℂ q)
    (hj : 0 < j) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ Y : ℕ, z ≤ Y → Y ≤ X →
      ‖∑ p ∈ (Ioc z Y).filter Nat.Prime, χ (p : ZMod q)‖ ≤ K * Y) :
    ‖∑ n ∈ (rough z X).filter (fun n => n.Coprime j), (μ n : ℂ) * χ (n : ZMod q)‖ ≤
      K * X * (1 + Real.log ((X/(z+1) : ℕ) : ℝ)) +
        (j.primeFactors.card : ℝ) * (X / ((z:ℝ)+1)) := by
  have hmul (m p : ℕ) (_ : p.Prime) (_ : p.Coprime m) :
      χ ((↑(m*p) : ZMod q)) = χ (m : ZMod q) * χ (p : ZMod q) := by
    rw [Nat.cast_mul,map_mul]
  refine (norm_coprime_rough_le hj (fun n => χ (n : ZMod q)) hmul
    (fun _ => χ.norm_le_one _) hk hs).trans ?_
  apply add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))
  let P := j.primeFactors.filter (fun p => z < p)
  calc
    _ = ∑ p ∈ P, ((X/p:ℕ):ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _p ∈ P, (X:ℝ) / ((z:ℝ)+1) := by
      refine sum_le_sum fun p hp => Nat.cast_div_le.trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast (show z+1 ≤ p from (mem_filter.mp hp).2)
    _ = (P.card : ℝ) * (X / ((z:ℝ)+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end GoldbachCircleToolkitExamples
