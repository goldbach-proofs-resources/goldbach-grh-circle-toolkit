import GoldbachCircleToolkit.FiniteProductCoupling

/-! A coupling computes the uniform average of any cost on the first coordinate. -/

namespace GoldbachCircleToolkit.FiniteProductCoupling.Examples

open Finset
open scoped Classical

theorem finiteProductCouplingDemo {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {π : E → A} {τ : E → B} {υ : E → C} {n d : ℕ}
    (ha : RowBounds π τ υ n d) (hb : RowBounds τ υ π n d)
    (hc : RowBounds υ π τ n d) (hn : 0 < n) (hd : 7 * d ≤ n) :
    ∃ w : E → ℚ, IsCoupling π τ υ w ∧
      ∀ f : A → ℚ, (∑ e, w e * f (π e)) = (∑ a, f a) / Fintype.card A := by
  obtain ⟨w, hw⟩ := exists_coupling ha hb hc hn hd
  refine ⟨w, hw, fun f => ?_⟩
  rw [← sum_fiberwise univ π (fun e => w e * f (π e)), sum_div]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ e ∈ row π a, w e * f a := by
      apply sum_congr rfl
      intro e he
      rw [(mem_filter.mp he).2]
    _ = marginal π w a * f a := (sum_mul _ _ _).symm
    _ = _ := by rw [hw.first, one_div, div_eq_mul_inv, mul_comm]

/-- In a group of order seven, one may forbid an arbitrary label in each of
the three positions, even for a nonidentity target. -/
theorem oneOmissionDemo {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (h : Fintype.card G = 7) (a b c t : G) :
    HasCoupling (fun x y z => x * y * z = t)
      (univ.erase a) (univ.erase b) (univ.erase c) := by
  refine exists_product_coupling (d := 1) t ?_ ?_ ?_ ?_ <;>
    simp [card_erase_of_mem, h]

end GoldbachCircleToolkit.FiniteProductCoupling.Examples
