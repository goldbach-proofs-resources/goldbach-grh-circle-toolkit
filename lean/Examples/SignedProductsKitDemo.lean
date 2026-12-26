import GoldbachCircleToolkit.SignedProductsKit

/-! Truncating an elementary symmetric expansion by degree preserves
a lower bound that is uniform in the truncation order. -/

namespace GoldbachCircleToolkit.SignedProductsDemo
open Finset GoldbachCircleToolkit.SignedProducts

/-- The ground set and degree are arbitrary. Negative weights can occur
at any indices, provided their negative parts have total at most 1/3. -/
theorem degreeTruncationDemo {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (k : ℕ) (w : ι → ℝ) (hc : ∑ i ∈ U, max (-w i) 0 ≤ 1/3) :
    (2:ℝ)/3 ≤ ∑ s ∈ U.powerset.filter (fun t => t.card ≤ k), ∏ i ∈ s, w i := by
  let F := U.powerset.filter (fun t => t.card ≤ k)
  have hs (s : Finset ι) (h : s ∈ F) := mem_powerset.mp (mem_filter.mp h).1
  have down (s : Finset ι) (h : s ∈ F) (i : ι) (_ : i ∈ s) : s.erase i ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (hs s h)),
      (card_le_card (erase_subset _ _)).trans (mem_filter.mp h).2⟩
  have he : ∅ ∈ F := by simp [F]
  change ∑ i ∈ U, cost w i ≤ 1/3 at hc
  exact le_trans (by linarith) (lower_of_empty_mem hs down he w (by linarith))

end GoldbachCircleToolkit.SignedProductsDemo
