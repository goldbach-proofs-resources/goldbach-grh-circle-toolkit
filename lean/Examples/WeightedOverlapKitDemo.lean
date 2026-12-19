import GoldbachCircleToolkit.WeightedOverlapKit

namespace GoldbachCircleToolkit.WeightedOverlapKit

/-- Four rows and seven columns, with weight one quarter in positions
`(0,0)` to `(3,3)` and one everywhere else. Distinct rows share
exactly five high columns, and the total attains the bound of 25. -/
theorem weightedOverlapKitDemo :
    let J : Fin 4 → Fin 7 → ℚ := fun i j => if i.val = j.val then 1 / 4 else 1
    (∑ i, ∑ j, J i j) ≤ 25 ∧ (∑ i, ∑ j, J i j) = 25 := by
  let J : Fin 4 → Fin 7 → ℚ := fun i j => if i.val = j.val then 1 / 4 else 1
  change (∑ i, ∑ j, J i j) ≤ 25 ∧ (∑ i, ∑ j, J i j) = 25
  have cap : ∀ i j, J i j ≤ 1 := by
    intro i j
    by_cases e : i.val = j.val <;> norm_num [J, e]
  have overlap : ∀ i k : Fin 4, i ≠ k →
      (Finset.univ.filter (fun j => (1 / 4 : ℚ) < J i j ∧ (1 / 4 : ℚ) < J k j)).card ≤ 5 := by
    dsimp only [J]
    decide +kernel
  have bound := sum_le_of_pair_overlap (κ := 5) (by decide : 2 ≤ 4)
    (1 / 4) (by norm_num) J cap overlap
  constructor
  · norm_num at bound ⊢
    exact bound
  · dsimp only [J]
    decide +kernel

end GoldbachCircleToolkit.WeightedOverlapKit
