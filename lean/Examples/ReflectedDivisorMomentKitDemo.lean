import GoldbachCircleToolkit.ReflectedDivisorMomentKit

open Finset
open scoped Classical

namespace Examples.ReflectedDivisorMomentKit

open GoldbachCircleToolkit.ReflectedDivisorMomentKit
open GoldbachCircleToolkit.DivisorResidueBudget (harmonicCutoff)

/-- A source prefix keeps its square-root saving. -/
theorem reflectedPrefixMomentDemo (N a X : ℕ) (ha : 1 ≤ a) (hX : X ≤ N) :
    (∑ m ∈ (Icc 1 X).filter (fun m => a*m < N),
      (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ)) ≤
      Real.sqrt ((X : ℝ)*(N : ℝ))*(harmonicCutoff N)^15 :=
  reflected_prefix_average N a X ha hX

/-- Independent source and target ranges, with different factor counts. -/
theorem asymmetricFactorCorrelationDemo (X Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : S ⊆ Icc 1 X) (hmap : S.image f ⊆ Icc 1 Y) (hinj : Set.InjOn f (↑S)) :
    (∑ n ∈ S, (tuples 2 n : ℝ)*(tuples 3 (f n) : ℝ))^2 ≤
      ((X : ℝ)*(harmonicCutoff X)^3)*((Y : ℝ)*(harmonicCutoff Y)^8) := by
  simpa using injection_correlation_sq_le 1 2 X Y S f hS hmap hinj

/-- The full outer average has no cost proportional to the dyadic length. -/
theorem dyadicReflectedDivisorMomentDemo (N a R : ℕ) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    (∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*reflectedWeight N a r q) ≤
      (N : ℝ)*(harmonicCutoff N)^15 :=
  weighted_outer_average N a R ha hR

theorem emptyPrefixDemo (N a : ℕ) :
    (∑ m ∈ (Icc 1 0).filter (fun m => a*m < N),
      (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ)) ≤ 0 := by
  simp

/-- The slope saving applies to the whole dyadic outer average. -/
theorem slopeSavingDemo (N a R : ℕ) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    (∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*reflectedWeight N a r q) ≤
      Real.sqrt (((N/a : ℕ) : ℝ)*(N : ℝ))*(harmonicCutoff N)^15 :=
  weighted_outer_average_le_quotient N a R ha hR

end Examples.ReflectedDivisorMomentKit
