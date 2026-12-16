import GoldbachCircleToolkit.HeathBrownIdentityKitCore

/-!
# Examples for `GoldbachCircleToolkit.HeathBrownIdentityKitCore`

Specialisations at `K = 2` and `K = 3`, the support vanishing of the remainder below
`(U + 1) ^ K`, and the weighted finite-sum decomposition. The final audit commands print
the axioms of every main theorem.

Note on the remainder term: the identity uses `(μ - M_U)^K * ζ^(K-1) * log`, not
`(-1)^K * (μ - M_U)^K * ζ^(K-1) * Λ` (the latter fails at `K = 1`, `U = 1`, `n = 6`).
-/

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction
open scoped zeta
open scoped Moebius
open GoldbachCircleToolkit.HeathBrownIdentity
open GoldbachCircleToolkit.VaughanHeathBrownKitCore (trunc)

namespace GoldbachCircleToolkit.HeathBrownIdentityDemo

/-- The general identity at an arbitrary `K ≥ 1` and truncation parameter `U`. -/
theorem demo_heath_brown_identity (K : ℕ) (hK : 1 ≤ K) (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((trunc U (μ : ArithmeticFunction Real)) ^ j *
              (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log))
        + (μ - trunc U (μ : ArithmeticFunction Real)) ^ K *
            (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log :=
  heath_brown_identity K hK U

/-- The `K = 2` specialisation. -/
theorem demo_heath_brown_k2_identity (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      (2 : Real) • (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log)
        - ((trunc U (μ : ArithmeticFunction Real)) ^ 2 * (ζ : ArithmeticFunction Real) *
            ArithmeticFunction.log)
        + ((μ - trunc U (μ : ArithmeticFunction Real)) ^ 2 *
            (ζ : ArithmeticFunction Real) * ArithmeticFunction.log) :=
  heath_brown_k2_identity U

/-- The `K = 3` specialisation. -/
theorem demo_heath_brown_k3_identity (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      (3 : Real) • (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log)
        - (3 : Real) • ((trunc U (μ : ArithmeticFunction Real)) ^ 2 *
            (ζ : ArithmeticFunction Real) * ArithmeticFunction.log)
        + ((trunc U (μ : ArithmeticFunction Real)) ^ 3 *
            (ζ : ArithmeticFunction Real) ^ 2 * ArithmeticFunction.log)
        + ((μ - trunc U (μ : ArithmeticFunction Real)) ^ 3 *
            (ζ : ArithmeticFunction Real) ^ 2 * ArithmeticFunction.log) :=
  heath_brown_k3_identity U

/-- The `Λ`-form of the remainder vanishes for every `n < (U + 1) ^ K`. -/
theorem demo_heath_brown_remainder_zero_of_lt {K : ℕ} (hK : 1 ≤ K) {U : ℕ} {n : ℕ}
    (hn : n < (U + 1) ^ K) :
    ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
        (ζ : ArithmeticFunction Real) ^ (K - 1)) * (Λ : ArithmeticFunction Real)) n = 0 :=
  heath_brown_remainder_zero_of_lt hK hn

/-- The `log`-form of the remainder vanishes for every `n < (U + 1) ^ K`. -/
theorem demo_heath_brown_remainder_zero_of_lt_log {K : ℕ} (hK : 1 ≤ K) {U : ℕ} {n : ℕ}
    (hn : n < (U + 1) ^ K) :
    ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
        (ζ : ArithmeticFunction Real) ^ (K - 1)) * ArithmeticFunction.log) n = 0 :=
  heath_brown_remainder_zero_of_lt_log hK hn

/-- Weighted finite-sum decomposition including the remainder. -/
theorem demo_heath_brown_finite_sum (K : ℕ) (hK : 1 ≤ K) (U : ℕ) (F : ℕ → Real) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
      = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
            ∑ n ∈ Finset.Icc 1 N,
              (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n))
        + ∑ n ∈ Finset.Icc 1 N,
            (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
              (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n) :=
  heath_brown_finite_sum K hK U F N

/-- Weighted finite-sum decomposition with the remainder dropped for `N < (U + 1) ^ K`. -/
theorem demo_heath_brown_finite_sum_of_lt (K : ℕ) (hK : 1 ≤ K) (U : ℕ) (F : ℕ → Real)
    (N : ℕ) (hN : N < (U + 1) ^ K) :
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
      = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
            ∑ n ∈ Finset.Icc 1 N,
              (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n)) :=
  heath_brown_finite_sum_of_lt K hK U F N hN

/-- Concrete pure main-term instance: `K = 3`, `U = 1`, `N = 7 < 8`. -/
theorem demo_heath_brown_finite_sum_of_lt_concrete (F : ℕ → Real) :
    (∑ n ∈ Finset.Icc 1 7, (Λ : ArithmeticFunction Real) n * F n)
      = -∑ j ∈ Finset.Icc 1 3,
          (((-1 : Real) ^ j * (Nat.choose 3 j : Real)) *
            ∑ n ∈ Finset.Icc 1 7,
              (((trunc 1 (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n)) :=
  heath_brown_finite_sum_of_lt 3 (by norm_num) 1 F 7 (by norm_num)

#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_identity
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_k2_identity
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_k3_identity
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_remainder_zero_of_lt
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_finite_sum
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_finite_sum_of_lt
#print axioms GoldbachCircleToolkit.HeathBrownIdentity.heath_brown_remainder_zero_of_lt_log

end GoldbachCircleToolkit.HeathBrownIdentityDemo
