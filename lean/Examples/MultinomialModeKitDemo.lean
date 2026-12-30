/-
Example for MultinomialModeKit. Licensed under Apache-2.0.
See docs/attribution.d/MultinomialModeKit.md for source credits and license.
-/
import GoldbachCircleToolkit.MultinomialModeKit

open Finset

namespace GoldbachCircleToolkitExamples

/-- With two classes of sizes `u` and `v`, bound the number of words having
`a` letters from the first and `b` from the second. No case split at zero. -/
theorem multinomialModeKitDemo (a b u v : ℕ) :
    let w := u ^ a * v ^ b
    let m := (a + b).choose a * w
    let d := a ^ a * b ^ b
    m * d ≤ (a + b) ^ (a + b) * w ∧
      (a + b) ^ (a + b) * w ≤ (a + b + 1) ^ 2 * (m * d) := by
  let x := fun i : Bool => if i then a else b
  let q := fun i : Bool => if i then u else v
  have h := GoldbachCircleToolkit.MultinomialMode.weighted_bounds {true, false} x q
  have ne : true ≠ false := by decide
  have e : Nat.multinomial {true, false} x = (a + b).choose a := by
    rw [Nat.multinomial_insert (show true ∉ ({false} : Finset Bool) by simp),
      Nat.multinomial_singleton, sum_singleton, mul_one]
    rfl
  simp only [e, sum_pair ne, prod_pair ne, card_pair ne] at h
  exact h

end GoldbachCircleToolkitExamples
