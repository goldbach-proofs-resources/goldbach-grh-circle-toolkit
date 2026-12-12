import Mathlib

/-!
# The normalised exponential and its first properties

Circle-method proofs use the exponential `e x = exp (2 π i x)` on every line.  Almost every task
in the upstream repository defines it afresh and re-proves the same handful of facts: a scan of
`lean/Conjectures` there finds `phase (x + y) = phase x * phase y` proved independently in 95
files, `‖phase x‖ = 1` in 57, `phase (k : ℝ) = 1` in 46, `e 0 = 1` in 35, `e (x + y) = e x * e y`
in 33, and the periodicity and conjugation identities in a dozen to three dozen files each.

This module states those facts once, for one fixed normalisation.

* `e` is the group homomorphism `ℝ → ℂ` with kernel `ℤ`.
* `eDiv m h a` is `e (h a / m)`, the additive character of `ZMod m` written as a real phase;
  `eDiv_eq_stdAddChar` identifies it with Mathlib's `ZMod.stdAddChar`.
* `sum_e_le_card`, `sum_e_mul_norm_le_two` and `sum_e_le_min` are the geometric-series bounds,
  the Dirichlet-kernel estimates that the circle method uses on every minor arc.

Everything is elementary and unconditional.  The module only collects identities that were
already being re-derived; it proves nothing about primes.

## Attribution

The list of statements is taken from what upstream tasks re-prove, but no proof was copied:
each proof here is a few lines against Mathlib's `Complex.exp_add`, `Complex.exp_two_pi_mul_I`,
`geom_sum_mul_neg` and `ZMod.stdAddChar_coe`.  The three-argument bridge `eDiv_eq_stdAddChar`
replaces the private `phase_character` that `lean/Conjectures/Goldbach/ArcMajorFloor.lean`,
`B12SecondaryVaughanMixed.lean` and `BeaumontAlternateNormalShift.lean` (among others) each
repeat verbatim, in `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0).
-/

namespace GoldbachCircleToolkit.NormalisedExp

open Finset

/-- The normalised exponential `e x = exp (2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x) * Complex.I)

/-- The exponent of `e` is `2 π i` times the argument. -/
private theorem exp_arg (x : ℝ) :
    (2 * Real.pi * x) * Complex.I = (2 * Real.pi * Complex.I) * x := by
  ring

theorem e_zero : e 0 = 1 := by
  rw [e]
  norm_num

theorem e_ne_zero (x : ℝ) : e x ≠ 0 := by
  rw [e]
  exact Complex.exp_ne_zero _

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, exp_arg, exp_arg, exp_arg, ← Complex.exp_add]
  have hcast : ((x + y : ℝ) : ℂ) = (x : ℂ) + (y : ℂ) := by push_cast; rfl
  rw [hcast, mul_add]

theorem e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← e_add]
  simp [e_zero]

theorem e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

theorem e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  rw [e, exp_arg, Complex.ofReal_natCast, mul_comm, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow]

/-- `e` is `1` on the integers: its kernel is exactly `ℤ`. -/
theorem e_int (n : ℤ) : e (n : ℝ) = 1 := by
  obtain ⟨k, hk⟩ := Int.eq_nat_or_neg n
  rcases hk with rfl | rfl
  · exact e_nat k
  · rw [Int.cast_neg, e_neg]
    have h : ((k : ℤ) : ℝ) = (k : ℝ) := rfl
    rw [h, e_nat, inv_one]

theorem e_nat_mul (x : ℝ) (n : ℕ) : e (n * x) = e x ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

/-- Translating the argument by an integer leaves `e` unchanged. -/
theorem e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

theorem e_fract (x : ℝ) : e (x - ⌊x⌋) = e x := e_add_int x (-⌊x⌋)

/-- `e x` lies on the unit circle. -/
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  have hre : ((2 * Real.pi * x) * Complex.I).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

/-- Conjugation inverts `e`, because `e x` lies on the unit circle. -/
theorem e_conj (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  rw [e_neg]
  exact (Complex.inv_eq_conj (norm_e x)).symm

/-- The additive character of `ZMod m` written as a real phase. -/
noncomputable def eDiv (m : ℕ) (h a : ℕ) : ℂ := e ((h : ℝ) * (a : ℝ) / (m : ℝ))

/-- `eDiv` is Mathlib's standard additive character of `ZMod m`. -/
theorem eDiv_eq_stdAddChar (m h a : ℕ) [NeZero m] :
    eDiv m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch, eDiv, e, exp_arg]
  congr 1
  push_cast
  field_simp

/-- Trivial bound: each term has norm one. -/
theorem sum_e_le_card (x : ℝ) (M : ℕ) : ‖∑ m ∈ Finset.range M, e (x * m)‖ ≤ M := by
  calc
    ‖∑ m ∈ Finset.range M, e (x * m)‖ ≤ ∑ m ∈ Finset.range M, ‖e (x * m)‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range M, (1 : ℝ) := by simp [norm_e]
    _ = M := by simp

/-- The geometric-series identity behind the minor-arc bound. -/
theorem sum_e_mul_sub (x : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, e (x * m)) * (1 - e x) = 1 - e x ^ M := by
  have hterm : ∀ m : ℕ, e (x * m) = e x ^ m := by
    intro m
    rw [mul_comm, e_nat_mul]
  simp only [hterm]
  exact geom_sum_mul_neg (e x) M

/-- The Dirichlet-kernel bound away from resonance: the sum times the distance from `1` is at
most `2`. -/
theorem sum_e_mul_norm_le_two (x : ℝ) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, e (x * m)‖ * ‖1 - e x‖ ≤ 2 := by
  rw [← norm_mul, sum_e_mul_sub]
  calc
    ‖1 - e x ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖e x ^ M‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_e]; norm_num

/-- Away from resonance the geometric sum is bounded by both its length and `2 / ‖1 - e x‖`. -/
theorem sum_e_le_min (x : ℝ) (M : ℕ) (hx : e x ≠ 1) :
    ‖∑ m ∈ Finset.range M, e (x * m)‖ ≤ min (M : ℝ) (2 / ‖1 - e x‖) := by
  apply le_min
  · exact_mod_cast sum_e_le_card x M
  · have hpos : 0 < ‖1 - e x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
    exact (le_div_iff₀ hpos).mpr (sum_e_mul_norm_le_two x M)

end GoldbachCircleToolkit.NormalisedExp
