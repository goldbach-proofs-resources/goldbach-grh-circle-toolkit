/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.PhaseSievePackingKit

namespace GoldbachCircleToolkit.PhaseSievePacking
open Finset

/-- A cubic cost below one quarter forces the nontrivial character to have order two. -/
theorem forcedSquareDemo {G : Type*} [Fintype G] [Group G]
    (η : G →* ℂ) (c : ℂ) (hη : η ≠ 1) (hu : ∀ g, ‖η g‖ = 1)
    (hc : ‖c‖ = 1)
    (hsmall : (∑ g, PhasePolynomial.P (c * η g)) < (Fintype.card G : ℝ) / 4) :
    η ^ 2 = 1 := by
  by_contra hn
  exact hsmall.not_ge (HaarObstruction.nonquadratic η c hη hn hu hc)

/-- A strict fifth bound for every edge caps the list at two. -/
theorem anchoredListDemo {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (z : I → ℂ) (η : I → I → G →* ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hη : ∀ i j, i ≠ j → η i j ≠ 1)
    (hu : ∀ i j, i ≠ j → ∀ g, ‖η i j g‖ = 1)
    (h : ∀ i j, i ≠ j → HaarTriangle.edge (η i j) (z i) (z j) ≤ 1 / 5) :
    Fintype.card I ≤ 2 :=
  HaarTriangle.card_le_two z η hz hη hu (fun i j hij => lt_of_le_of_lt (h i j hij) (by norm_num))

end GoldbachCircleToolkit.PhaseSievePacking
