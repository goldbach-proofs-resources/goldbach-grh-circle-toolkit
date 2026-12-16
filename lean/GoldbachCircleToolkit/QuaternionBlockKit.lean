/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Bound the sum of inner products of paired four-column rows. The retained
terms compare rows within each data set. Any omitted ordered row pairs
are charged to products of squared row lengths. Empty sets are allowed.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace GoldbachCircleToolkit.QuaternionBlockKit

/-- Scalar coordinate followed by the three imaginary coordinates. -/
abbrev Vec := Fin 4 → ℝ
def axes : Finset (Fin 4) := {0,1,2,3}
def dot (x y : Vec) := ∑ t ∈ axes, x t * y t

def conj (x : Vec) : Vec := fun i => if i = 0 then x i else -x i

/-- Hamilton product in scalar-first order. -/
def mul (x z : Vec) : Vec
  | 0 => x 0*z 0 - x 1*z 1 - x 2*z 2 - x 3*z 3
  | 1 => x 0*z 1 + x 1*z 0 + x 2*z 3 - x 3*z 2
  | 2 => x 0*z 2 + x 2*z 0 + x 3*z 1 - x 1*z 3
  | _ => x 0*z 3 + x 3*z 0 + x 1*z 2 - x 2*z 1

def corr (x y : Vec) := mul x (conj y)
def mix (x z : Vec) := mul (conj x) z

theorem dot_expand (x y : Vec) :
    dot x y = x 0*y 0 + (x 1*y 1 + (x 2*y 2 + x 3*y 3)) := by
  simp [dot, axes]

theorem scalar_mix (x z : Vec) : mix x z 0 = dot x z := by
  simp [mix, mul, conj, dot_expand]
  ring

set_option maxHeartbeats 1000000 in
/-- Regroup a product of mixed observations into two within-side correlations. -/
theorem same_side (x z y w : Vec) :
    dot (mix x z) (mix y w) = dot (corr x y) (corr z w) := by
  simp [dot_expand, mix, corr, mul, conj]
  ring

set_option maxHeartbeats 1000000 in
theorem norm_mix (x z : Vec) :
    dot (mix x z) (mix x z) = dot x x * dot z z := by
  simp [dot_expand, mix, mul, conj]
  ring

def energy (x z : Vec) := dot x x + dot z z

theorem dot_nonneg (x : Vec) : 0 ≤ dot x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem energy_bound (x z : Vec) :
    4 * dot (mix x z) (mix x z) ≤ energy x z ^ 2 := by
  rw [norm_mix, energy]
  linarith only [sq_nonneg (dot x x - dot z z)]

theorem pair_bound (x z y w : Vec) :
    4 * dot (corr x y) (corr z w) ≤ energy x z * energy y w := by
  rw [← same_side]
  have cs : dot (mix x z) (mix y w) ^ 2 ≤
      dot (mix x z) (mix x z) * dot (mix y w) (mix y w) := by
    simp only [dot, ← sq]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hp := mul_le_mul (energy_bound x z) (energy_bound y w)
    (mul_nonneg (by norm_num) (dot_nonneg _)) (sq_nonneg _)
  have hn : 0 ≤ energy x z * energy y w :=
    mul_nonneg (add_nonneg (dot_nonneg _) (dot_nonneg _))
      (add_nonneg (dot_nonneg _) (dot_nonneg _))
  nlinarith only [cs, hp, hn]

variable {ι : Type*}

def score (X Z : ι → Vec) (p : ι × ι) :=
  dot (corr (X p.1) (X p.2)) (corr (Z p.1) (Z p.2))

/-- The complete sum of scores is the squared length of the sum of mixed rows. -/
theorem sum_scores (s : Finset ι) (X Z : ι → Vec) :
    ∑ p ∈ s ×ˢ s, score X Z p =
      ∑ t ∈ axes, (∑ i ∈ s, mix (X i) (Z i) t)^2 := by
  simp only [score, ← same_side]
  unfold dot
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_product, sq, sum_mul]
  simp only [mul_sum]

theorem square_bound (s : Finset ι) (X Z : ι → Vec) :
    (∑ i ∈ s, dot (X i) (Z i))^2 ≤ ∑ p ∈ s ×ˢ s, score X Z p := by
  rw [sum_scores]
  simp only [← scalar_mix]
  exact single_le_sum (f := fun t => (∑ i ∈ s, mix (X i) (Z i) t)^2)
    (fun _ _ => sq_nonneg _) (show 0 ∈ axes by simp [axes])

/-- The omitted pairs may be any directed relation, including the diagonal. -/
theorem masked_bound (s : Finset ι) (X Z : ι → Vec)
    (skipPair : ι × ι → Prop) [DecidablePred skipPair] :
    (2 * ∑ i ∈ s, dot (X i) (Z i))^2 ≤
      4 * ∑ p ∈ (s ×ˢ s).filter (fun p => ¬ skipPair p), score X Z p +
        ∑ p ∈ (s ×ˢ s).filter skipPair, energy (X p.1) (Z p.1) * energy (X p.2) (Z p.2) := by
  have h := square_bound s X Z
  have part : (∑ p ∈ (s ×ˢ s).filter skipPair, score X Z p) +
      (∑ p ∈ (s ×ˢ s).filter (fun p => ¬ skipPair p), score X Z p) =
        ∑ p ∈ s ×ˢ s, score X Z p := by
    rw [sum_filter_add_sum_filter_not]
  rw [← part] at h
  have a : 4 * ∑ p ∈ (s ×ˢ s).filter skipPair, score X Z p ≤
      ∑ p ∈ (s ×ˢ s).filter skipPair, energy (X p.1) (Z p.1) * energy (X p.2) (Z p.2) := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => pair_bound ..
  linarith only [h, a]

/-- A missing rectangular block is charged using only its two energy totals. -/
theorem rectangle_bound (s t : Finset ι) (X Z : ι → Vec) :
    4 * ∑ p ∈ s ×ˢ t, score X Z p ≤
      (∑ i ∈ s, energy (X i) (Z i)) * (∑ j ∈ t, energy (X j) (Z j)) := by
  rw [sum_product, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun _ _ => pair_bound ..

end GoldbachCircleToolkit.QuaternionBlockKit
