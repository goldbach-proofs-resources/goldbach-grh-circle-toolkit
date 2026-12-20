/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Intertwining errors for correlated words

Left and right actions are nonexpansive on a common pseudometric space.
Only opposite sides commute. For matrices, use left and right multiplication
on a rectangular matrix space with the Frobenius distance. Both products
use the written order of the word.

The finite measure in `mean_word_sq` need not be normalized. Its coordinate
marginals agree as tested against arbitrary real functions. No product law
or independence is required.
-/

namespace GoldbachCircleToolkit.IntertwiningWords

variable {A V : Type*} (L R : A → V → V)

/-- Left multiplication by the ordered product. -/
def left : List A → V → V
  | [], x => x
  | a :: w, x => L a (left w x)

/-- Right multiplication by the same ordered product. -/
def right : List A → V → V
  | [], x => x
  | a :: w, x => right w (R a x)

/-- A single left action passes through a whole right word. -/
theorem commute (h : ∀ a b x, L a (R b x) = R b (L a x))
    (a : A) (w : List A) (x : V) :
    L a (right R w x) = right R w (L a x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => rw [right, right, ih, h]

variable [PseudoMetricSpace V]

/-- Successive right actions remain nonexpansive. -/
theorem contract (hR : ∀ a x y, dist (R a x) (R a y) ≤ dist x y)
    (w : List A) (x y : V) : dist (right R w x) (right R w y) ≤ dist x y := by
  induction w generalizing x y with
  | nil => exact le_rfl
  | cons b w ih => exact (ih (R b x) (R b y)).trans (hR b x y)

/-- Telescoping at the same base point for every letter. -/
theorem word (hL : ∀ a x y, dist (L a x) (L a y) ≤ dist x y)
    (hR : ∀ a x y, dist (R a x) (R a y) ≤ dist x y)
    (h : ∀ a b x, L a (R b x) = R b (L a x)) (J : V) (w : List A) :
    dist (left L w J) (right R w J) ≤ (w.map fun a => dist (L a J) (R a J)).sum := by
  induction w with
  | nil => simp [left, right]
  | cons a w ih =>
    rw [left, right, List.map_cons, List.sum_cons, add_comm]
    refine (dist_triangle _ (L a (right R w J)) _).trans
      (add_le_add ((hL a _ _).trans ih) ?_)
    rw [commute L R h]
    exact contract R hR w _ _

/-- Cauchy–Schwarz costs one factor of the word length. -/
theorem word_sq (hL : ∀ a x y, dist (L a x) (L a y) ≤ dist x y)
    (hR : ∀ a x y, dist (R a x) (R a y) ≤ dist x y)
    (h : ∀ a b x, L a (R b x) = R b (L a x)) (J : V) (w : List A) :
    dist (left L w J) (right R w J) ^ 2 ≤
      w.length * (w.map fun a => dist (L a J) (R a J) ^ 2).sum := by
  refine (pow_le_pow_left₀ (dist_nonneg) (word L R hL hR h J w) 2).trans ?_
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin w.length)) (fun _ => (1 : ℝ))
      (fun i => dist (L w[i.val] J) (R w[i.val] J))

/-- Finite measures on a sample space and alphabet, with all position marginals
equal to the alphabet measure. Probability weights give the mean square estimate. -/
theorem mean_word_sq {Ω : Type*} [Fintype Ω] [Fintype A] {n : ℕ}
    (hL : ∀ a x y, dist (L a x) (L a y) ≤ dist x y)
    (hR : ∀ a x y, dist (R a x) (R a y) ≤ dist x y)
    (h : ∀ a b x, L a (R b x) = R b (L a x))
    (J : V) (w : Ω → Fin n → A) (p : Ω → ℝ) (μ : A → ℝ)
    (hp : ∀ ω, 0 ≤ p ω)
    (hm : ∀ (i : Fin n) (f : A → ℝ), ∑ ω, p ω * f (w ω i) = ∑ a, μ a * f a) :
    ∑ ω, p ω * dist (left L (List.ofFn (w ω)) J) (right R (List.ofFn (w ω)) J) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ a, μ a * dist (L a J) (R a J) ^ 2 := by
  let e := fun a => dist (L a J) (R a J) ^ 2
  calc
    _ ≤ ∑ ω, p ω * ((n : ℝ) * ∑ i, e (w ω i)) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
      simpa only [List.length_ofFn, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply, e]
        using word_sq L R hL hR h J (List.ofFn (w ω))
    _ = (n : ℝ) * ∑ i, ∑ ω, p ω * e (w ω i) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset Ω)),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by rw [← Finset.mul_sum, mul_left_comm]
    _ = _ := by
      simp only [fun i => hm i e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sq (n : ℝ), mul_assoc]
      rfl

end GoldbachCircleToolkit.IntertwiningWords
