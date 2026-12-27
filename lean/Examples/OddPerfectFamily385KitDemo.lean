import GoldbachCircleToolkit.OddPerfectFamily385Kit

/-!
End-to-end demo for `OddPerfectFamily385Kit`: exercises the unconditional cubic-edge density
bound `UpwardOrder.cubic_density` and the Family-385 clean-support upper bound
`UpwardOrder.Family385.clean_upper`.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectFamily385

open GoldbachCircleToolkit.OddPerfectUpwardOrder

/-- Unconditional cubic-edge density bound for `D = 4` on any perfect number `n`. -/
theorem oddPerfectCubicDensityDemo {n : ℕ} (hn : n.Perfect) :
    2 * (UpwardOrder.targets 4 n).card ≤ n.primeFactors.card + n.factorization 3 :=
  UpwardOrder.cubic_density (by decide) hn

/-- End-to-end interface check for `UpwardOrder.Family385.clean_upper`. -/
theorem oddPerfectFamily385CleanUpperDemo {n p : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : ¬UpwardOrder.Family385.exceptional n p) :
    UpwardOrder.MD.L (UpwardOrder.Family385.simple (UpwardOrder.row n p)) ≤
      UpwardOrder.MD.L 2 + UpwardOrder.Family385.collision n p :=
  UpwardOrder.Family385.clean_upper ho hn hp he

end GoldbachCircleToolkitExamples.OddPerfectFamily385
