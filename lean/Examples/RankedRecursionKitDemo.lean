/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RankedRecursionKit

namespace GoldbachCircleToolkit.RankedRecursion

/-- Truncated iteration from arbitrary data recovers the full path sum with
the terminal boundary contribution included. -/
theorem boundaryDemo {ι R : Type*} [Semiring R] (child : ι → Finset ι) (a : ι → ι → R)
    (r : ι → ℕ) (hr : ∀ x, ∀ y ∈ child x, r y < r x)
    (f g err init : ι → R) (hleaf : ∀ x, child x = ∅ → f x = err x)
    (hstep : ∀ x, child x ≠ ∅ → f x = g x + ∑ y ∈ child x, a x y * f y)
    (x : ι) (n : ℕ) (hn : r x < n) :
    (fun u y => (if (child y).card = 0 then err y else g y) + pull child a u y)^[n] init x =
      ∑ i ∈ Finset.range (r x + 1),
        (pull child a)^[i] (fun y => if (child y).card = 0 then err y else g y) x := by
  refine Eq.trans ?_ (expand_leaves child a r hr f g err hleaf hstep x)
  refine recover child a r hr f (fun y => if (child y).card = 0 then err y else g y)
    init ?_ n x hn
  intro y
  by_cases h : child y = ∅
  · simp [h, hleaf y h, pull]
  · rw [ite_eq_right (mt Finset.card_eq_zero.mp h)]
    exact hstep y h

end GoldbachCircleToolkit.RankedRecursion
