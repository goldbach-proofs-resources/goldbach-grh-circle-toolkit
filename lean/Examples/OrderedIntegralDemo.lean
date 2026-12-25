import GoldbachCircleToolkit.OrderedIntegral

/-!
# Examples for ordered integrals

The same density can be integrated repeatedly, even when it changes sign.
A second example uses different envelopes on two halves of the unit interval.
-/

namespace GoldbachCircleToolkit.OrderedIntegral.Examples

open Set

/-- The mass to the nth power divided by n factorial, with no sign requirement. -/
theorem repeatDemo {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) (n : ℕ) :
    iter (fun _ : Unit => g) a (List.replicate n ()) b =
      (∫ x in a..b, g x) ^ n / (n.factorial : ℝ) := by
  simpa using iter_scaled hg (fun _ : Unit => (1 : ℝ)) a b (List.replicate n ())

/-- Bound the integral of `(1 - x) * ∫ y in 0..x, y` without computing either
polynomial primitive. A single uniform bound of one gives 1/2. Local bounds
on the two halves give 3/16, including the term that crosses the midpoint. -/
theorem twoCellsDemo :
    |∫ x in (0 : ℝ)..1, (1 - x) * (∫ y in (0 : ℝ)..x, y)| ≤ 3 / 16 := by
  let f : Bool → ℝ → ℝ := fun i x => if i then 1 - x else x
  let g : ℝ → ℝ := fun _ => 1
  let l : Bool → ℝ := fun i => if i then 1 else 1 / 2
  let r : Bool → ℝ := fun i => if i then 1 / 2 else 1
  have hf : ∀ i, Continuous (f i) := by
    intro i
    cases i
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hg : Continuous g := continuous_const
  have hl (i : Bool) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
      |f i x| ≤ l i * g x := by
    rcases hx with ⟨hx, hx'⟩
    cases i <;> norm_num [f, l, g, abs_le] <;> constructor <;> linarith
  have hr (i : Bool) (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
      |f i x| ≤ r i * g x := by
    rcases hx with ⟨hx, hx'⟩
    cases i <;> norm_num [f, r, g, abs_le] <;> constructor <;> linarith
  let left := fun w : List Bool => (w.map l).prod * (∫ x in 0..(1 / 2 : ℝ), g x) ^
      w.length / (w.length.factorial : ℝ)
  have hleft (w : List Bool) : |iter f 0 w (1 / 2)| ≤ left w :=
    abs_iter_le (C := l) hf hg (by norm_num) (fun i _ => hl i)
  have h := propagate (w := [true, false]) (a := 0) (b := 1 / 2) (t := 1)
    (C := r) hf hg (by norm_num) (fun i _ => hr i) left (fun _ _ => hleft _)
  have hi : iter f 0 [true, false] 1 =
      ∫ x in (0 : ℝ)..1, (1 - x) * (∫ y in (0 : ℝ)..x, y) := by
    simp only [iter, f, ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [← hi]
  exact h.trans (by norm_num [left, l, r, g, Finset.sum_range_succ, Nat.factorial])

end GoldbachCircleToolkit.OrderedIntegral.Examples
