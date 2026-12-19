import GoldbachCircleToolkit.SubsetSumPaddingKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.SubsetSumPadding

/-- The two weights `1, 2` admit the adjacent disjoint pair `{0} < {1}`: the only subset
sums above `1` are `2` and `3`. -/
def subsetSumPaddingBase : SubsetSumPairFamily 2 1 where
  w := ![1, 2]
  F := fun _ => {0}
  G := fun _ => {1}
  pos := by decide
  sum_inj := by decide
  F_inj := by decide
  disjoint := by decide
  lt := by decide
  adj := by decide

/-- Padding the two-weight base system to five weights preserves subset-sum injectivity and
adjacency of the pair. -/
theorem subsetSumPaddingDemo :
    ∃ S : SubsetSumPairFamily 5 1,
      Function.Injective (fun X : Finset (Fin 5) => X.sum S.w) ∧
      (∀ X : Finset (Fin 5),
        (S.F 0).sum S.w < X.sum S.w → (S.G 0).sum S.w ≤ X.sum S.w) := by
  have S : SubsetSumPairFamily 5 1 := pad (by decide) subsetSumPaddingBase
  exact ⟨S, S.sum_inj, S.adj 0⟩

/-- Subset sums of `5`-powers on `Fin 7` separate index sets. -/
theorem subsetSumPowDemo :
    Function.Injective (fun Y : Finset (Fin 7) => ∑ i ∈ Y, 5 ^ i.val) :=
  sum_pow_injective (by decide)

end GoldbachCircleToolkitExamples
