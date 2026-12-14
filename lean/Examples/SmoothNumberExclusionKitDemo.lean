import GoldbachCircleToolkit.SmoothNumberExclusionKit

/-!
End-to-end demo for `SmoothNumberExclusionKit`.

The three-prime example set `{7, 13, 97}` is encoded as a Finset power product
`∏ t ∈ {7, 13, 97}, t ^ abcExp a b c t = 7 ^ a * 13 ^ b * 97 ^ c`, and the kit's two exclusion
criteria are applied to it:

* `demo_not_dvd`: `31 = 5 ^ 2 + 5 + 1` is divisible by none of `7, 13, 97` and is not `1`, so no
  exponents `a, b, c` produce `31` (no primality of the three values is used);
* `demo_prime_dvd`: `133 = 7 * 19` has the prime divisor `19`, which lies outside `{7, 13, 97}`,
  so no exponents `a, b, c` produce `133` either.

This is the generic shape of the small-constant exclusions that appear when a candidate value is
pinned down modulo a small prime: the exponent bookkeeping cancels, and only the divisibility
data of the constants remains.  The kit itself stays constant-free; the concrete numbers live
here.
-/

namespace GoldbachCircleToolkitExamples.SmoothNumberExclusion

open GoldbachCircleToolkit.SmoothNumberExclusionKit

/-- Exponent function for the three-prime product `7 ^ a * 13 ^ b * 97 ^ c`. -/
def abcExp (a b c : ℕ) : ℕ → ℕ
  | 7 => a
  | 13 => b
  | 97 => c
  | _ => 0

/-- The encoded power product over `{7, 13, 97}` is `7 ^ a * 13 ^ b * 97 ^ c`. -/
theorem demo_prod (a b c : ℕ) :
    (∏ t ∈ ({7, 13, 97} : Finset ℕ), t ^ abcExp a b c t) = 7 ^ a * 13 ^ b * 97 ^ c := by
  norm_num [abcExp, Finset.prod_insert]
  ring

/-- `3 ∣ 3 ^ 5`. -/
theorem demo_self_pow : 3 ∣ 3 ^ 5 := self_pow_dvd_of_pos 3 5 (by norm_num)

/-- `31` is divisible by none of `7, 13, 97` and is not `1`, so it is not
`7 ^ a * 13 ^ b * 97 ^ c` for any exponents `a, b, c`. -/
theorem demo_not_dvd (a b c : ℕ) :
    31 ≠ ∏ t ∈ ({7, 13, 97} : Finset ℕ), t ^ abcExp a b c t := by
  refine ne_prod_pow_of_forall_not_dvd (T := {7, 13, 97}) ?_ (by norm_num)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

/-- `133 = 7 * 19` has the prime divisor `19`, which is outside `{7, 13, 97}`, so it is not
`7 ^ a * 13 ^ b * 97 ^ c` for any exponents `a, b, c`. -/
theorem demo_prime_dvd (a b c : ℕ) :
    133 ≠ ∏ t ∈ ({7, 13, 97} : Finset ℕ), t ^ abcExp a b c t := by
  have hprime : ∀ t ∈ ({7, 13, 97} : Finset ℕ), t.Prime := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  exact ne_prod_pow_of_prime_dvd_of_not_mem (T := {7, 13, 97}) (p := 19) (by norm_num)
    (by decide) hprime (by norm_num)

end GoldbachCircleToolkitExamples.SmoothNumberExclusion
