import Mathlib
/-!
# VaughanSumRegroupKit

Reusable bookkeeping for Vaughan-type coefficient sums.

Main theorems:

- `SumFactor.sum4_factor`: factor a four-binder double sum of a product into the
  product of the two double sums (any commutative semiring).
- `MobiusTruncation.sum_moebius_truncated_complement`: for `a > 1` the truncated
  Moebius sums over the complementary divisor ranges `d <= U` and `U < d` are
  negatives of each other, over any commutative ring.  This is the
  coefficient-level bridge between the two truncation conventions used in
  Vaughan decompositions.  (`MoebiusDivisorComplementKit` covers the different,
  radical-restricted transform form of the same complementarity.)

Attribution: the Moebius rewriting pattern via
`ArithmeticFunction.moebius_mul_coe_zeta`, `ArithmeticFunction.mul_apply` and
`Nat.sum_divisorsAntidiagonal` is adapted from the upstream module
`Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Conductors.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, main at
2026-12-11).  See `docs/attribution.d/VaughanSumRegroupKit.md`.
-/

namespace GoldbachCircleToolkit.VaughanSumRegroupKit
section

/-! ## Factorization of nested double sums -/

namespace SumFactor

/-- A four-binder double sum of a product factors into the product of the two
double sums times the constant factor. -/
theorem sum4_factor {α₁ α₂ β₁ β₂ : Type*}
    [DecidableEq α₁] [DecidableEq β₁]
    {R : Type*} [CommSemiring R]
    (s1 : Finset α₁) (t1 : α₁ → Finset α₂) (s2 : Finset β₁) (t2 : β₁ → Finset β₂)
    (f : α₁ → α₂ → R) (g : β₁ → β₂ → R) (K : R) :
    (∑ a1 ∈ s1, ∑ a2 ∈ t1 a1, ∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, f a1 a2 * g b1 b2 * K)
      = (∑ a1 ∈ s1, ∑ a2 ∈ t1 a1, f a1 a2) * (∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, g b1 b2) * K := by
  have h1 : ∀ a1 a2, (∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, f a1 a2 * g b1 b2 * K)
      = (f a1 a2 * K) * (∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, g b1 b2) := by
    intro a1 a2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    ring
  calc (∑ a1 ∈ s1, ∑ a2 ∈ t1 a1, ∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, f a1 a2 * g b1 b2 * K)
      = ∑ a1 ∈ s1, ∑ a2 ∈ t1 a1,
          (f a1 a2 * K) * (∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, g b1 b2) := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => h1 a1 a2
    _ = ((∑ b1 ∈ s2, ∑ b2 ∈ t2 b1, g b1 b2) * K) *
          (∑ a1 ∈ s1, ∑ a2 ∈ t1 a1, f a1 a2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        ring
    _ = _ := by ring

end SumFactor

/-! ## Truncated Moebius duality -/

namespace MobiusTruncation

/-- Truncated Moebius sums over the complementary divisor ranges `d <= U` and
`U < d` are negatives of each other for `a > 1`, over any commutative ring. -/
theorem sum_moebius_truncated_complement {R : Type*} [CommRing R]
    {a U : ℕ} (ha : 1 < a) :
    (∑ d ∈ a.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : R))
      = -(∑ d ∈ a.divisors.filter (fun d => U < d),
          (ArithmeticFunction.moebius d : R)) := by
  have hzeroInt : (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ne_of_gt ha]
  have hzero : (∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : R)) = 0 := by
    have h := congrArg (fun z : ℤ => (z : R)) hzeroInt
    simpa only [Int.cast_sum, Int.cast_zero] using h
  have hpart := Finset.sum_filter_add_sum_filter_not (s := a.divisors) (p := fun d => d ≤ U)
    (f := fun d => (ArithmeticFunction.moebius d : R))
  have hnot : a.divisors.filter (fun d => ¬ d ≤ U) = a.divisors.filter (fun d => U < d) := by
    apply Finset.filter_congr
    intro d _
    omega
  rw [hnot, hzero] at hpart
  exact eq_neg_of_add_eq_zero_left hpart

end MobiusTruncation

end
end GoldbachCircleToolkit.VaughanSumRegroupKit
