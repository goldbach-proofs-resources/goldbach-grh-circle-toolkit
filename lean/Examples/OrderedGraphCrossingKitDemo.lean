import GoldbachCircleToolkit.OrderedGraphCrossingKit

/-!
# Consequences of the ordered crossing bound

An explicit interlacing example and a parameter-free estimate.
Original examples by catouse, Apache-2.0.
-/

open Finset GoldbachCircleToolkit.OrderedGraphCrossing

namespace GoldbachCircleToolkit.OrderedGraphCrossingDemo

/-- For the two intervals [0,2] and [1,3], taking height −1 in each
interior gives an order reversal at the two middle vertices. -/
theorem interlacedDemo :
    let ht (i x : ℕ) : ℤ := if i < x ∧ x < i+2 then -1 else 0
    Cross id (fun i => i+2) ht 0 1 := by
  intro ht
  exact ⟨1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- Choosing the integer sample parameter from the edge density
gives a cubic bound with an explicit shared-endpoint correction. -/
theorem densityDemo {α β : Type*} [LinearOrder α] {V : Finset α} {E : Finset β}
    {l r : β → α} {h : β → α → ℤ} (L : Layout V E l r h)
    (nonempty : 0 < V.card) (dense : 6*V.card ≤ E.card) :
    E.card^3 ≤ 288*V.card^2*(crossings E l r h).card +
      48*E.card*V.card*(adjacent E l r h).card := by
  let k := E.card/(6*V.card)
  let X := (crossings E l r h).card
  let A := (adjacent E l r h).card
  have vp := Nat.mul_pos (by decide : 0 < 6) nonempty
  have kp : 1 ≤ k := (Nat.le_div_iff_mul_le vp).mpr (by simpa using dense)
  have up : k*(6*V.card) ≤ E.card := Nat.div_mul_le_self ..
  have lo : E.card ≤ 12*k*V.card := by
    have gap : E.card < (6*V.card)*(k+1) := Nat.lt_mul_div_succ _ vp
    have big : k+1 ≤ 2*k := by omega
    exact gap.le.trans ((Nat.mul_le_mul_left _ big).trans_eq (by ring))
  have a : 2*(k^2*E.card) ≤ k^2*E.card + 2*(X+k*A) := by
    have small : 2*(3*k^3*V.card) ≤ k^2*E.card :=
      le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (k^2) up)
    have bound : k^2*E.card ≤ 3*k^3*V.card+X+k*A :=
      (crossing_bound L k kp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le k 1)) _)
    omega
  have price : k^2*E.card ≤ 2*(X+k*A) := by omega
  calc
    _ = E.card^2*E.card := by ring
    _ ≤ (12*k*V.card)^2*E.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo _)
    _ = 144*V.card^2*(k^2*E.card) := by ring
    _ ≤ 144*V.card^2*(2*(X+k*A)) := Nat.mul_le_mul_left _ price
    _ = 288*V.card^2*X+48*(k*(6*V.card))*V.card*A := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ up))) _

end GoldbachCircleToolkit.OrderedGraphCrossingDemo
