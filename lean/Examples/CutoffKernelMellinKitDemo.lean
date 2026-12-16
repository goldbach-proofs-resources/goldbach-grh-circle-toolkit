import GoldbachCircleToolkit.CutoffKernelMellinKit

/-!
# End-to-end demo for `CutoffKernelMellinKit`

The kit is read on two small cutoffs.

* `cutoff 10 3` is `1` at `5`, `2 / 3` at `11` and `0` at `20`: the weight is one up to `10`
  and falls linearly to `0` at `13`.  Its transform at `s = 1` is the midpoint `23 / 2`.
* On `[2, 3]`: the triangle `triangle 2` has Mellin transform `2` at `s = 1`, the value of
  `∫_0^2 (2 - t) dt`; the kernel `kernel 2 1` at `s = 1` is the mean `5 / 2` of `y` over `[2, 3]`;
  and the inverse Mellin integral of `kernel 2 1` on the line `re s = 1` recovers the cutoff,
  which is `1` at the point `y = 1`.
* The smoothed sum `∑' n : ℕ, cutoff 5 1 n` differs from the sharp sum `∑_{n ≤ 5} 1` by at
  most `1`.
-/

namespace GoldbachCircleToolkit.CutoffKernelMellinDemo

open CutoffKernelMellin

/-- Below the interval the cutoff is one. -/
theorem cutoffKernelMellinDemo_eq_one : cutoff 10 3 5 = 1 :=
  cutoff_eq_one (by norm_num) (by norm_num)

/-- From the end of the interval the cutoff is zero. -/
theorem cutoffKernelMellinDemo_eq_zero : cutoff 10 3 20 = 0 :=
  cutoff_eq_zero (by norm_num) (by norm_num)

/-- Inside the interval the cutoff falls linearly: `cutoff 10 3 11 = 2 / 3`. -/
theorem cutoffKernelMellinDemo_linear : cutoff 10 3 11 = ((2 / 3 : ℝ) : ℂ) := by
  unfold cutoff triangle
  norm_num

/-- `kernel 10 3 1` is the midpoint `23 / 2` of `[10, 13]`. -/
theorem cutoffKernelMellinDemo_kernel_at_one : (kernel 10 3 1 : ℂ) = ((23 / 2 : ℝ) : ℂ) := by
  rw [kernel_at_one (by norm_num)]
  norm_num

/-- The Mellin transform of `triangle 2` at `s = 1` is `2`. -/
theorem cutoffKernelMellinDemo_triangle_hasMellin : HasMellin (triangle 2) 1 2 := by
  have h := triangle_hasMellin (x := 2) (s := 1) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

/-- At `s = 1` the kernel `kernel 2 1` is the mean of `y` over `[2, 3]`, which is `5 / 2`, the
midpoint of `[2, 3]` as in `kernel_at_one`. -/
theorem cutoffKernelMellinDemo_kernel_eq_interval :
    (kernel 2 1 1 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by
  rw [kernel_eq_interval (s := 1) (by norm_num), integral_cpow (Or.inl (by norm_num)),
    show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, Complex.cpow_natCast]
  push_cast
  norm_num

/-- The inverse Mellin integral of `kernel 2 1` on the line `re s = 1` recovers the cutoff at
`y = 1`, where the cutoff is one. -/
theorem cutoffKernelMellinDemo_mellinInv : mellinInv 1 (kernel 2 1) 1 = 1 := by
  rw [mellinInv_kernel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact cutoff_eq_one (by norm_num) (by norm_num)

/-- The smoothed sum `∑' n : ℕ, cutoff 5 1 n` differs from `∑_{n ≤ 5} 1` by at most `1`. -/
theorem cutoffKernelMellinDemo_norm_cutoff_sub_sharp :
    ‖(∑' n : ℕ, (1 : ℂ) * cutoff 5 1 n) - ∑ _n ∈ Finset.range 6, (1 : ℂ)‖ ≤ 1 * 1 :=
  norm_cutoff_sub_sharp (fun _ => (1 : ℂ)) 5 (h := 1) (M := 1) (by norm_num) (by norm_num)
    (fun _ _ => by simp)

end GoldbachCircleToolkit.CutoffKernelMellinDemo
