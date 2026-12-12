import Mathlib
import GoldbachCircleToolkit.EulerFormKit

/-!
End-to-end demos for `EulerFormKit`: the `EulerForm` witness bundle is inhabited at the
concrete non-perfect number `45 = 5 ^ 1 * 3 ^ 2`, the mod-4 geometric-sum lemmas are
instantiated at decidable numeric primes, and `exists_euler_form` is consumed as a field
extractor for an odd perfect number.
-/

namespace GoldbachCircleToolkitExamples.EulerFormKit

open GoldbachCircleToolkit.EulerFormKit
open GoldbachCircleToolkit.PerfectNumberKit

/-- `EulerForm` is inhabited at `45 = 5 ^ 1 * 3 ^ 2`: the witness `p = 5`, `α = 1`, `m = 3`
satisfies all nine fields.  The bundle records the Euler-form shape only, not the (false for
`45`) perfectness of the number. -/
theorem eulerForm_45 : Nonempty (EulerForm 45) :=
  ⟨⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- `geom_sum_mod_four_eq_of_p_mod_one` at `p = 5 ≡ 1 (mod 4)` and `α = 1`: `1 + 5 ≡ 2 (mod 4)`
and `α + 1 = 2`. -/
theorem geom_sum_mod_four_eq_demo :
    (∑ k ∈ Finset.range (1 + 1), (5 : ℕ) ^ k) ≡ (1 + 1) [MOD 4] :=
  geom_sum_mod_four_eq_of_p_mod_one (p := 5) (α := 1) (by norm_num)

/-- `geom_sum_mod_four_zero_of_p_mod_three` at `p = 3 ≡ 3 (mod 4)` and the odd exponent
`α = 1`: `4 ∣ 1 + 3`. -/
theorem geom_sum_mod_four_zero_demo :
    (∑ k ∈ Finset.range (1 + 1), (3 : ℕ) ^ k) % 4 = 0 :=
  geom_sum_mod_four_zero_of_p_mod_three (p := 3) (α := 1) (by norm_num) (by norm_num)

/-- The concrete mod-4 count behind `special_prime_mod_four`, at `p = 5`, `α = 1`: `σ(5) = 6`
is `2 (mod 4)` and `α + 1 = 2`, so the exponent condition is met for a `1 (mod 4)` prime. -/
theorem special_prime_mod_four_numeric :
    (∑ k ∈ Finset.range (1 + 1), (5 : ℕ) ^ k) % 4 = 2 ∧ (1 + 1) % 4 = 2 := by
  constructor <;> norm_num [Finset.sum_range_succ]

/-- `special_prime_mod_four` in its conditional form: the two mod-4 conclusions extracted for
an odd perfect number and a prime with odd exponent.  No odd perfect number is known, so this
records the implication rather than a numeric instance. -/
theorem special_prime_mod_four_demo {n p : ℕ} (hn : Odd n) (h : isPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hα : Odd (n.factorization p)) :
    p % 4 = 1 ∧ n.factorization p % 4 = 1 :=
  special_prime_mod_four hn h hp hpd hα

/-- `exists_euler_form` consumed end to end: the witness of an odd perfect number exposes the
special prime `p`, its exponent `α` and the square root `m`, with all nine `EulerForm` fields
in hypothesis form. -/
theorem exists_euler_form_demo {n : ℕ} (hn : Odd n) (h : isPerfect n) :
    ∃ p α m, p.Prime ∧ Odd α ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2 ∧ ¬ p ∣ m := by
  obtain ⟨F⟩ := exists_euler_form hn h
  exact ⟨F.p, F.α, F.m, F.hp, F.hα_odd, F.hp_mod4, F.hα_mod4, F.hform, F.hp_cop⟩

/-- The name-carrying end-to-end demo theorem of this module: the bundle is inhabited and the
mod-4 geometric-sum identity holds at a concrete prime. -/
theorem eulerFormKitDemo : Nonempty (EulerForm 45) ∧
    (∑ k ∈ Finset.range (1 + 1), (5 : ℕ) ^ k) ≡ (1 + 1) [MOD 4] :=
  ⟨eulerForm_45, geom_sum_mod_four_eq_demo⟩

end GoldbachCircleToolkitExamples.EulerFormKit
