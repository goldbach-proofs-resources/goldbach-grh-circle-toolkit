import GoldbachCircleToolkit.ShortFractionFourthMomentKit

/-!
# Two short fractions on every grid up to M

Use 1/3 and 1/5 with unit weights. Grids divisible by three or five
automatically lose the corresponding fraction. For the two-point input,
nonzero absolute differences of cleared pair sums are 18, 50 and 60,
each with at most twelve divisors.
-/

namespace GoldbachCircleToolkit.Examples

open Finset ShortFractionFourthMomentKit

/-- The bound holds for any choice of at most N samples on each grid. -/
theorem shortFractionFourthMomentKitDemo (M N : ℕ) (t : ∀ k : ℕ, Finset (ZMod (k + 1)))
    (ht : ∀ k < M, (t k).card ≤ N) :
    (∑ k ∈ range M, ∑ n ∈ t k,
      ‖row (valid (k + 1) ({3, 5} ×ˢ {1})) (freq (k + 1)) (fun _ => 1) n‖) ^ 4 ≤
      (M : ℝ) ^ 3 * (N ^ 3 * M) * (M * 10 + 192) := by
  have hs : ∀ x ∈ ({3, 5} : Finset ℕ) ×ˢ {1}, Short x := by
    rintro ⟨p, a⟩ hx
    simp only [mem_product, mem_insert, mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide⟩
  have hd : ∀ x ∈ quads (({3, 5} : Finset ℕ) ×ˢ {1}),
      diff x ≠ 0 → (diff x).natAbs.divisors.card ≤ 12 := by
    decide
  have h := mean_fourth (range M) {3, 5} {1} M N 12 hs t (fun _ _ => 1)
    (fun _ hk => mem_range.mp hk) (fun k hk => ht k (mem_range.mp hk))
    (by intros; simp) hd
  norm_num at h
  exact h

end GoldbachCircleToolkit.Examples
