/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.IntertwiningWordsKit

/-!
# Perfectly correlated words

Draw one letter and repeat it in every position. For a nondegenerate probability
law and at least two positions these letters are dependent.
-/

namespace GoldbachCircleToolkit.IntertwiningWords

/-- The diagonal coupling has the required marginals by definition. -/
theorem repeatedLetterDemo {A V : Type*} [Fintype A] [PseudoMetricSpace V]
    (L R : A → V → V)
    (hL : ∀ a x y, dist (L a x) (L a y) ≤ dist x y)
    (hR : ∀ a x y, dist (R a x) (R a y) ≤ dist x y)
    (h : ∀ a b x, L a (R b x) = R b (L a x))
    (J : V) (n : ℕ) (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    ∑ a, μ a * dist ((List.replicate n a).foldr L J)
        ((List.replicate n a).foldl (flip R) J) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ a, μ a * dist (L a J) (R a J) ^ 2 := by
  simpa only [List.ofFn_const] using
    mean_word_sq L R hL hR h J (fun a (_ : Fin n) => a) μ μ hμ (fun _ _ => rfl)

/-- The same pair of isometries on both sides gives zero letter error.
Reflection after translation sends zero to -1, the reverse order to 1. -/
theorem missingCommutationDemo :
    ∃ T : Bool → ℝ → ℝ, (∀ a x y, dist (T a x) (T a y) = dist x y) ∧
      (∀ a x, dist (T a x) (T a x) = 0) ∧
      0 < dist ([true, false].foldr T 0) ([true, false].foldl (flip T) 0) := by
  refine ⟨fun a x => if a then -x else x + 1, ?_, fun _ _ => dist_self _, ?_⟩
  · intro a x y
    cases a <;> simp
  · simp only [List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil, flip,
      Bool.false_eq_true, ite_false, ite_true, zero_add, neg_zero]
    exact dist_pos.mpr (ne_of_lt (neg_lt_self zero_lt_one))

end GoldbachCircleToolkit.IntertwiningWords
