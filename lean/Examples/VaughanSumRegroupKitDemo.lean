import GoldbachCircleToolkit.VaughanSumRegroupKit

namespace GoldbachCircleToolkit.VaughanSumRegroupKit
section

open SumFactor MobiusTruncation

/-- End-to-end demo of the kit's sum factorization. -/
theorem vaughanSumRegroupDemo :
    (∑ a1 ∈ Finset.range 2, ∑ a2 ∈ Finset.range 2,
      ∑ b1 ∈ Finset.range 2, ∑ b2 ∈ Finset.range 2,
        ((a1 : ℝ) * (a2 : ℝ) * ((b1 : ℝ) * (b2 : ℝ)) * 1))
      = ((∑ a1 ∈ Finset.range 2, ∑ a2 ∈ Finset.range 2, (a1 : ℝ) * (a2 : ℝ)) *
          (∑ b1 ∈ Finset.range 2, ∑ b2 ∈ Finset.range 2,
            (b1 : ℝ) * (b2 : ℝ))) * 1 := by
  rw [sum4_factor]

/-- Concrete truncated-Moebius duality instance at `a = 6`, `U = 1` (real form). -/
theorem moebiusTruncationDemo :
    (∑ d ∈ (Nat.divisors 6).filter (fun d => d ≤ 1), ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = -(∑ d ∈ (Nat.divisors 6).filter (fun d => 1 < d),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)) :=
  sum_moebius_truncated_complement (by norm_num : 1 < 6)

/-- Integer form of the same duality at `a = 6`, `U = 1`. -/
theorem moebiusTruncationIntDemo :
    (∑ d ∈ (Nat.divisors 6).filter (fun d => d ≤ 1), (ArithmeticFunction.moebius d : ℤ))
      = -(∑ d ∈ (Nat.divisors 6).filter (fun d => 1 < d),
          (ArithmeticFunction.moebius d : ℤ)) :=
  sum_moebius_truncated_complement (R := ℤ) (by norm_num : 1 < 6)

end
end GoldbachCircleToolkit.VaughanSumRegroupKit
