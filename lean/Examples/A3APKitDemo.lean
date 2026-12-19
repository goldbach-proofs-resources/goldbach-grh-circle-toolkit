/-
A3APKitDemo.lean

Worked instances for the three-term-arithmetic-progression kit.  Each named
theorem below is an instance of a general statement from `A3APKit`; none of
them is proved by evaluation of the general theorem, all of them are the
concrete inequalities a reader would want to check by hand.

  * `threeAPFree_singleton_one`      : `{1}` is three-AP-free.
  * `threeAPFree_pair_one_two`       : `{1, 2}` is three-AP-free.
  * `restrictedTriples_card_three`   : the smallest nontrivial case, `n = 3`
                                       with `B = {1}`, has exactly one triple
                                       (the tight case of the counting bound).
  * `restrictedTriples_empty_card`   : the degenerate case `B = empty`.
  * `restrictedTriples_card_nine`    : `n = 9`, `B = {1, 2}` has `12 = 3 * 4`
                                       triples, matching `floor(n/3) * |B|`.
  * `price_instance_eight`           : the price transfer at `n = 8`,
                                       `B = {1}`, `delta = 1/4`, `S = 1`.
-/
import GoldbachCircleToolkit.A3APKit

open Finset

namespace GoldbachCircleToolkit.A3AP

/-- The singleton `{1}` contains no nonconstant three-term arithmetic
progression: the only triple of elements is `(1, 1, 1)`. -/
theorem threeAPFree_singleton_one : ThreeAPFree ({1} : Finset ℕ) := by
  intro a ha b hb c hc _
  rw [Finset.mem_singleton] at ha hb hc
  rw [ha, hb]

#print axioms GoldbachCircleToolkit.A3AP.threeAPFree_singleton_one

/-- The pair `{1, 2}` contains no nonconstant three-term arithmetic
progression. -/
theorem threeAPFree_pair_one_two : ThreeAPFree ({1, 2} : Finset ℕ) := by
  intro a ha b hb c hc h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

#print axioms GoldbachCircleToolkit.A3AP.threeAPFree_pair_one_two

/-- The smallest nontrivial instance.  With `n = 3` and `B = {1}` the three
sites are forced to be `(1, 2, 3)`, so the diagonal has a single point and the
counting bound `floor(n/3) * |B| <= card` is an equality. -/
theorem restrictedTriples_card_three :
    (restrictedTriples 3 ({1} : Finset ℕ)).card = 1 := by
  have hcard : (restrictedTriples 3 ({1} : Finset ℕ)).card =
      ∑ u ∈ ({1} : Finset ℕ), (3 - 2 * u) :=
    card_restrictedTriples 3 {1} threeAPFree_singleton_one
  rw [hcard]
  decide

#print axioms GoldbachCircleToolkit.A3AP.restrictedTriples_card_three

/-- The degenerate case: an empty difference set admits no triple at all, for
every `n`.  This is the case in which the counting bound is an equality with
both sides zero. -/
theorem restrictedTriples_empty_card (n : ℕ) :
    (restrictedTriples n (∅ : Finset ℕ)).card = 0 := by
  have h : restrictedTriples n (∅ : Finset ℕ) = ∅ := by
    ext p
    simp [mem_restrictedTriples]
  rw [h]
  simp

#print axioms GoldbachCircleToolkit.A3AP.restrictedTriples_empty_card

/-- A case where the counting bound is strict: `n = 9`, `B = {1, 2}`.  The
diagonal has `12` points while `floor(n/3) * |B| = 3 * 2 = 6`. -/
theorem restrictedTriples_card_nine :
    (restrictedTriples 9 ({1, 2} : Finset ℕ)).card = 12 := by
  have hcard : (restrictedTriples 9 ({1, 2} : Finset ℕ)).card =
      ∑ u ∈ ({1, 2} : Finset ℕ), (9 - 2 * u) :=
    card_restrictedTriples 9 {1, 2} threeAPFree_pair_one_two
  rw [hcard]
  decide

#print axioms GoldbachCircleToolkit.A3AP.restrictedTriples_card_nine

/-- A concrete price transfer.  At `n = 8` with `B = {1}` the diagonal has
`6` points, so the hypothesis of the transfer is `delta * log_2 6 <= S * 3`,
and the conclusion is `delta * log_2 2 <= S * 3`, that is `delta <= 3 S`.
Taking `delta = 1/4` and `S = 1` the hypothesis holds because `log_2 6 <= 3`,
and the conclusion reads `1/4 <= 3`. -/
theorem price_instance_eight :
    (1 / 4 : ℝ) * Real.logb 2 (((8 / 3 : ℕ) : ℝ) * (({1} : Finset ℕ).card : ℝ)) ≤
      (1 : ℝ) * Real.logb 2 (8 : ℝ) := by
  have hcard : (restrictedTriples 8 ({1} : Finset ℕ)).card = 6 := by
    have h : (restrictedTriples 8 ({1} : Finset ℕ)).card =
        ∑ u ∈ ({1} : Finset ℕ), (8 - 2 * u) :=
      card_restrictedTriples 8 {1} threeAPFree_singleton_one
    rw [h]
    decide
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    have hp : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [hp, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have h6 : Real.logb 2 (6 : ℝ) ≤ 3 := by
    have h : Real.logb 2 (6 : ℝ) ≤ Real.logb 2 (8 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)
        (by norm_num : (6 : ℝ) ≤ 8)
    rw [h8] at h
    exact h
  have hstep : (1 / 4 : ℝ) * Real.logb 2 ((restrictedTriples 8 ({1} : Finset ℕ)).card : ℝ) ≤
      (1 : ℝ) * Real.logb 2 (8 : ℝ) := by
    rw [hcard, h8]
    norm_num
    linarith [h6]
  have hB : ({1} : Finset ℕ) ⊆ Icc 1 (8 / 3) := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    decide
  have hne : ({1} : Finset ℕ).Nonempty :=
    ⟨1, Finset.mem_singleton_self 1⟩
  exact semiperimeter_bound' 8 {1} hB threeAPFree_singleton_one hne (1 / 4) 1
    (by norm_num) hstep

#print axioms GoldbachCircleToolkit.A3AP.price_instance_eight

end GoldbachCircleToolkit.A3AP
