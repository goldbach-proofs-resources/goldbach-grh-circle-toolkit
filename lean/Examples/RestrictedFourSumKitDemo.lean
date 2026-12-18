import GoldbachCircleToolkit.RestrictedFourSumKit

/-!
# Examples for restricted four-term sums

The first example works in a cyclic group without any primality hypothesis.
The second checks sharpness using a constant label and a singleton target.
-/

open Finset
open GoldbachCircleToolkit.RestrictedFourSum
namespace GoldbachCircleToolkit.RestrictedFourSumDemo

theorem cyclicFourSumDemo (n : ℕ) (A H : Finset (ZMod n)) :
    (((A ×ˢ A) ×ˢ A ×ˢ A).filter fun r =>
      r.1.1 + r.1.2 - r.2.1 - r.2.2 ∈ H).card ^ 3 ≤
      tripleEnergy id A ^ 2 * H.card ^ 2 :=
  restricted_bound id A H

theorem constantLabelDemo {α : Type*} (A : Finset α) (x : ℤ) :
    (solutions (fun _ => x) A A A A {0}).card ^ 3 =
      tripleEnergy (fun _ => x) A ^ 2 * ({0} : Finset ℤ).card ^ 2 := by
  have h : x + x - x - x = 0 := by abel
  simp only [solutions, h, mem_singleton, tripleEnergy, collisionCount, filter_true,
    card_product, card_singleton]
  ring

end GoldbachCircleToolkit.RestrictedFourSumDemo
