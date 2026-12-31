import GoldbachCircleToolkit.AnchoredGridKit

namespace GoldbachCircleToolkitExamples.AnchoredGrid

/-- Positive multiples of three counted in an interval whose left endpoint is off-grid. -/
theorem multipleCount {x : ℕ} (hx : x ∈ Set.Icc (2 : ℕ) 20) :
    ((x / 3 : ℕ) : ℝ) ≤ (x : ℝ) / 3 + 1 := by
  suffices h : ((x / 3 : ℕ) : ℝ) ≤ 0 + ((x : ℝ) / 3 + 1) by simpa only [zero_add] using h
  apply GoldbachCircleToolkit.AnchoredGrid.upper_bound
    (H := fun _ => 0) (L := 2) (U := 20) (s := 3) (c := 1)
    (fun _ _ _ => le_rfl) ?_ (by decide) ?_ ?_ hx
  · intro a b hab
    have ht : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  · intro g _ _
    have hn : (g / 3) * 3 ≤ g := Nat.div_mul_le_self g 3
    have h : ((g / 3 : ℕ) : ℝ) * 3 ≤ (g : ℝ) := by exact_mod_cast hn
    linarith
  · intro g y hgy hclose
    have hn : y / 3 ≤ g / 3 + 1 := by omega
    exact_mod_cast hn

end GoldbachCircleToolkitExamples.AnchoredGrid
