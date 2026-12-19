/-
Copyright (c) 2026 Xsingh-Luo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.RoughComplementMobiusKit

open scoped BigOperators

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.RoughComplementMobius

/-- The unit weight makes the window quantity equal to the plain window prime count. -/
theorem roughComplementMobiusDemo_unit (N j : ℕ) :
    sieveSum N j (Finsupp.single 1 (1 : ℚ)) = ((windowPrimes N j).card : ℚ) :=
  sieveSum_single_one N j

/-- Any weight supported at 1 is admissible, so the collapse applies immediately. -/
theorem roughComplementMobiusDemo_admissible : Admissible 5 (Finsupp.single 1 (1 : ℚ)) :=
  admissible_single_one (N := 5) (by norm_num) 1

/-- A prime complement far above the sieve level contributes exactly w 1 = 1. -/
theorem roughComplementMobiusDemo_primeDivisorSum : (∑ d ∈ (7 : ℕ).divisors, (Finsupp.single 1 (1 : ℚ)) d) = 1 := by
  have hw1 : (Finsupp.single 1 (1 : ℚ)) 1 = 1 := by simp
  refine divisor_sum_eq_one (w := Finsupp.single 1 (1 : ℚ)) (N := 5) (m := 7)
    (admissible_single_one (N := 5) (by norm_num) 1) hw1 (by norm_num) ?_
  intro r hr
  obtain ⟨hrp, hrm, -⟩ := Nat.mem_primeFactors.mp hr
  rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd r hrm with h | h
  · exact absurd h hrp.ne_one
  · rw [h]; norm_num

/-- A sub-critical window bound at a hypothetical window forces an empty pair set. -/
theorem roughComplementMobiusDemo_noPair {N j : ℕ} (hj : 3 ≤ j) (hjN : j ^ 3 < N) (h4 : 4 ∣ N) {w : ℕ →₀ ℚ}
    (hw : Admissible N w) (hw1 : w 1 = 1)
    (hlt : sieveSum N j w < ((windowSemis N j).card : ℚ) + 2) :
    windowPairs N j = ∅ :=
  no_pair_of_sieveSum_lt hj hjN h4 hw hw1 hlt

end GoldbachCircleToolkitExamples
