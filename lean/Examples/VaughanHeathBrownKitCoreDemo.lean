import GoldbachCircleToolkit.VaughanHeathBrownKitCore

/-!
# Examples for `GoldbachCircleToolkit.VaughanHeathBrownKitCore`

Concrete decompositions and the two explicit double-sum reindexings.
The final audit commands print the axioms of each main theorem.
-/

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction
open scoped zeta
open scoped Moebius
open GoldbachCircleToolkit.VaughanHeathBrownKitCore

namespace GoldbachCircleToolkit.VaughanHeathBrownKitCoreDemo

theorem demo_vaughan_finite_sum_two :
    (∑ n ∈ Finset.Icc 1 2,
        (Λ : ArithmeticFunction Real) n * (if n = 2 then (1 : Real) else 0))
      = vaughanShortTerm 1 2 (fun n => if n = 2 then (1 : Real) else 0)
          + vaughanTypeISum 1 2 (fun n => if n = 2 then (1 : Real) else 0)
          - vaughanTypeI2Sum 1 1 2 (fun n => if n = 2 then (1 : Real) else 0)
          + vaughanTypeIISum 1 1 2 (fun n => if n = 2 then (1 : Real) else 0) :=
  vaughan_finite_sum (fun n => if n = 2 then (1 : Real) else 0) 2 1 1

theorem demo_vaughan_finite_sum_four :
    (∑ n ∈ Finset.Icc 1 4,
        (Λ : ArithmeticFunction Real) n * (if n = 4 then (1 : Real) else 0))
      = vaughanShortTerm 2 4 (fun n => if n = 4 then (1 : Real) else 0)
          + vaughanTypeISum 2 4 (fun n => if n = 4 then (1 : Real) else 0)
          - vaughanTypeI2Sum 2 2 4 (fun n => if n = 4 then (1 : Real) else 0)
          + vaughanTypeIISum 2 2 4 (fun n => if n = 4 then (1 : Real) else 0) :=
  vaughan_finite_sum (fun n => if n = 4 then (1 : Real) else 0) 4 2 2

theorem demo_vaughan_identity (U V : Nat) :
    (Λ : ArithmeticFunction Real) =
      trunc V (Λ : ArithmeticFunction Real)
        + trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log
        - (trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
            * (ζ : ArithmeticFunction Real)
        + (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
            * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
            * (ζ : ArithmeticFunction Real) :=
  vaughan_identity U V

theorem demo_vaughan_typeI_double_sum (U N : Nat) (F : Nat → Real) :
    vaughanTypeISum U N F
      = ∑ d ∈ Finset.Icc 1 (min U N),
          ∑ m ∈ Finset.Icc 1 (N / d),
            (μ d : Real) * ArithmeticFunction.log m * F (d * m) :=
  vaughan_typeI_double_sum U N F

theorem demo_vaughan_typeII_double_sum (U V N : Nat) (F : Nat → Real) :
    vaughanTypeIISum U V N F
      = ∑ m ∈ Finset.Ioc U N,
          ∑ k ∈ Finset.Ioc V (N / m),
            ∑ c ∈ Finset.Icc 1 (N / (m * k)),
              (μ m : Real) * (Λ : ArithmeticFunction Real) k * F (m * k * c) :=
  vaughan_typeII_double_sum U V N F

#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.trunc_apply_of_le
#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.trunc_apply_of_gt
#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughan_identity
#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughan_finite_sum
#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughan_typeI_double_sum
#print axioms GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughan_typeII_double_sum

end GoldbachCircleToolkit.VaughanHeathBrownKitCoreDemo
