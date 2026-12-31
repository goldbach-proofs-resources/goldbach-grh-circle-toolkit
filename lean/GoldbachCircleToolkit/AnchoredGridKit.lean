import Mathlib.Tactic

/-! A grid anchored at the left endpoint of a natural-number interval. -/

namespace GoldbachCircleToolkit.AnchoredGrid

/-- A one-sided bound at anchored grid points extends across cells with a bounded increment. -/
theorem upper_bound {F H B : ℕ → ℝ} (hH : Monotone H) (hB : Monotone B)
    {L U s : ℕ} (hs : 0 < s) {c : ℝ}
    (hgrid : ∀ g ∈ Set.Icc L U, s ∣ g - L → F g + c ≤ H g + B g)
    (hcell : ∀ g x, g ≤ x → x - g < s → F x ≤ F g + c)
    {x : ℕ} (hx : x ∈ Set.Icc L U) : F x ≤ H x + B x := by
  let g := L + s * ((x - L) / s)
  have hdiv := Nat.div_add_mod (x - L) s
  have hmod := Nat.mod_lt (x - L) hs
  have hsum : g + (x - L) % s = x := by
    have hleft := hx.1
    dsimp [g]
    omega
  have hgx : g ≤ x := by omega
  have hgap : x - g < s := by omega
  have hL : L ≤ g := Nat.le_add_right _ _
  have hd : s ∣ g - L := by
    refine ⟨(x - L) / s, ?_⟩
    simp [g]
  exact (hcell g x hgx hgap).trans
    ((hgrid g ⟨hL, hgx.trans hx.2⟩ hd).trans (add_le_add (hH hgx) (hB hgx)))

end GoldbachCircleToolkit.AnchoredGrid
