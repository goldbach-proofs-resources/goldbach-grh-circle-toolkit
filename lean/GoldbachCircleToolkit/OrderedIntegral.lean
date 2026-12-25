import Mathlib

/-!
# Ordered integrals with a local majorant

`iter_split` cuts a word of continuous weights at an intermediate time.
`abs_iter_le` bounds a word of length n by the product of its local constants
times the nth power of the mass of a common density, divided by n factorial.
`propagate` applies that estimate on a new interval using bounds on suffixes
at the previous endpoint. The weights may change sign.

Written by @allezgavin with OpenAI Codex. The arguments use the fundamental
theorem of calculus and the classical concatenation formula for iterated integrals.
See the attribution note for the motivation and examples.
-/

namespace GoldbachCircleToolkit.OrderedIntegral

open MeasureTheory Set
noncomputable section

variable {ι : Type*} {f h : ι → ℝ → ℝ} {g : ℝ → ℝ} {C : ι → ℝ}
  {a b t : ℝ} {w : List ι}

/-- The head is the **outermost** weight. The empty word has value one. -/
def iter (f : ι → ℝ → ℝ) (a : ℝ) : List ι → ℝ → ℝ
  | [], _ => 1
  | i :: w, t => ∫ x in a..t, f i x * iter f a w x

/-- Continuity in the upper endpoint. -/
theorem continuous_iter (hf : ∀ i, Continuous (f i)) (a : ℝ) (w : List ι) :
    Continuous (iter f a w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact intervalIntegral.continuous_primitive
      (fun _ _ => ((hf i).mul ih).intervalIntegrable _ _) a

/-- Split at `b`. The first `j` weights run from `b` to `t`.
The remaining weights run from `a` to `b`. This identity also holds for oriented intervals. -/
theorem iter_split (hf : ∀ i, Continuous (f i)) (a b t : ℝ) (w : List ι) :
    iter f a w t = ∑ j ∈ Finset.range (w.length + 1),
      iter f b (w.take j) t * iter f a (w.drop j) b := by
  induction w generalizing t with
  | nil => simp [iter]
  | cons i w ih =>
    have hc := (hf i).mul (continuous_iter hf a w)
    have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable a b) (hc.intervalIntegrable b t)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
      iter, one_mul]
    simp only [Pi.mul_apply] at split
    rw [← split, add_comm]
    apply congrArg (· + _)
    calc
      _ = ∫ x in b..t, ∑ j ∈ Finset.range (w.length + 1),
          f i x * iter f b (w.take j) x * iter f a (w.drop j) b := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [ih x, Finset.mul_sum, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum
          (f := fun j x => f i x * iter f b (w.take j) x * iter f a (w.drop j) b)
          (fun j _ => (((hf i).mul (continuous_iter hf b (w.take j))).mul
            continuous_const).intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_mul_const]

/-- Comparison only requires pointwise bounds for the weights that occur
in this word, on the current interval. -/
theorem abs_iter_le_iter (hf : ∀ i, Continuous (f i)) (hh : ∀ i, Continuous (h i))
    (hat : a ≤ t) (hfh : ∀ i ∈ w, ∀ x ∈ Icc a t, |f i x| ≤ h i x) :
    |iter f a w t| ≤ iter h a w t := by
  induction w generalizing t with
  | nil => simp [iter]
  | cons i w ih =>
    rw [iter, iter]
    refine (intervalIntegral.abs_integral_le_integral_abs hat).trans
      (intervalIntegral.integral_mono_on hat
        (((hf i).mul (continuous_iter hf a w)).abs.intervalIntegrable _ _)
        (((hh i).mul (continuous_iter hh a w)).intervalIntegrable _ _) ?_)
    intro x hx
    rw [abs_mul]
    have hi := hfh i (by simp) x hx
    exact mul_le_mul hi (ih hx.1 (fun j hj y hy =>
      hfh j (List.mem_cons_of_mem _ hj) y ⟨hy.1, hy.2.trans hx.2⟩))
      (abs_nonneg _) ((abs_nonneg _).trans hi)

/-- An exact primitive for a density times any power of its cumulative mass. -/
theorem integral_mass_pow (hg : Continuous g) (b t : ℝ) (n : ℕ) :
    (∫ x in b..t, g x * (∫ y in b..x, g y) ^ n) =
      (∫ y in b..t, g y) ^ (n + 1) / (n + 1 : ℝ) := by
  let m := fun x => ∫ y in b..x, g y
  have hm : Continuous m :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) b
  have hd (x : ℝ) : HasDerivAt m (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h : ∀ x ∈ uIcc b t, HasDerivAt (fun u => m u ^ (n + 1) / (n + 1 : ℝ))
      (g x * m x ^ n) x := by
    intro x _
    convert ((hd x).fun_pow (n + 1)).div_const (n + 1 : ℝ) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((hg.mul (hm.pow n)).intervalIntegrable _ _)]
  simp [m]

/-- Exact evaluation when all weights are constant multiples of one density.
The constants and density can be signed. -/
theorem iter_scaled (hg : Continuous g) (C : ι → ℝ) (b t : ℝ) (w : List ι) :
    iter (fun i x => C i * g x) b w t =
      (w.map C).prod * (∫ x in b..t, g x) ^ w.length / (w.length.factorial : ℝ) := by
  induction w generalizing t with
  | nil => simp [iter]
  | cons i w ih =>
    rw [iter]
    calc
      _ = ∫ x in b..t, (C i * (w.map C).prod / (w.length.factorial : ℝ)) *
          (g x * (∫ y in b..x, g y) ^ w.length) := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [ih x]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_mass_pow hg]
        simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [div_mul_div_comm]
        ring

/-- A common majorant retains the factorial saving of the ordered simplex. -/
theorem abs_iter_le (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hat : a ≤ t) (hfg : ∀ i ∈ w, ∀ x ∈ Icc a t, |f i x| ≤ C i * g x) :
    |iter f a w t| ≤
      (w.map C).prod * (∫ x in a..t, g x) ^ w.length / (w.length.factorial : ℝ) := by
  rw [← iter_scaled hg]
  exact abs_iter_le_iter hf (fun i => continuous_const.mul hg) hat hfg

/-- The local density bound is needed only on the new interval `[b,t]`.
Each term bounds the first `j` integrals on that interval, then uses the
previous upper bound for the remaining suffix at `b`. -/
theorem propagate (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hbt : b ≤ t) (hfg : ∀ i ∈ w, ∀ x ∈ Icc b t, |f i x| ≤ C i * g x)
    (B : List ι → ℝ) (hB : ∀ j ≤ w.length, |iter f a (w.drop j) b| ≤ B (w.drop j)) :
    |iter f a w t| ≤ ∑ j ∈ Finset.range (w.length + 1),
      (((w.take j).map C).prod * (∫ x in b..t, g x) ^ j / (j.factorial : ℝ)) *
        B (w.drop j) := by
  rw [iter_split hf a b t w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hprefix := abs_iter_le (C := C) (w := w.take j) hf hg hbt
    (fun i hi => hfg i (List.mem_of_mem_take hi))
  rw [List.length_take, min_eq_left hj'] at hprefix
  rw [abs_mul]
  exact mul_le_mul hprefix (hB j hj') (abs_nonneg _) ((abs_nonneg _).trans hprefix)

end

end GoldbachCircleToolkit.OrderedIntegral
