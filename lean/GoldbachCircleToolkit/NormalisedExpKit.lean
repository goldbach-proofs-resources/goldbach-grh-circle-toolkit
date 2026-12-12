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
  `eDiv_eq_stdAddChar` identifies it with Mathlib's `ZMod.stdAddChar`, `eDiv_modulus` reduces the
  residue modulo `m`, and `eDiv_pair` factors the character of `q * r` through CRT pairing.
* `sum_e_le_card`, `sum_e_mul_norm_le_two` and `sum_e_le_min` are the geometric-series bounds,
  the Dirichlet-kernel estimates that the circle method uses on every minor arc.
* `norm_e_sub_one` computes the distance of `e x` from `1`; `norm_e_sub_one_le` bounds it above,
  `norm_e_sub_one_ge` and its variants bound it below by Jordan's inequality, and
  `stdAddChar_sub_one_lower` restates that bound for `ZMod.stdAddChar`.

Everything is elementary and unconditional.  The module only collects identities that were
already being re-derived; it proves nothing about primes.

## Attribution

The list of statements is taken from what upstream tasks re-prove.  The proofs were written
against Mathlib's `Complex.exp_add`, `Complex.exp_two_pi_mul_I`, `geom_sum_mul_neg`,
`ZMod.stdAddChar_coe`, `Complex.norm_exp_I_mul_ofReal_sub_one` and `Real.mul_le_sin`.  Two of
them (`sin_pi_mul_lower` and `abs_sin_pi_mul_fract`) are two- and three-line corollaries of those
lemmas and have the same shape as the upstream private lemmas of the same name; the rest were
derived independently.  The three-argument bridge `eDiv_eq_stdAddChar`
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

/-- The residue may be reduced modulo the modulus. -/
theorem eDiv_modulus (m h a : ℕ) [NeZero m] : eDiv m h (a % m) = eDiv m h a := by
  rw [eDiv_eq_stdAddChar, eDiv_eq_stdAddChar, ZMod.natCast_mod]

/-- CRT pairing: the character of modulus `q * r` at the residue paired from `a` mod `q` and
`b` mod `r` is the product of the characters of moduli `q` and `r`. -/
theorem eDiv_pair (q r h a b : ℕ) [NeZero q] [NeZero r] :
    eDiv (q * r) h ((r * a + q * b) % (q * r)) = eDiv q h a * eDiv r h b := by
  have hqr : NeZero (q * r) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos q) (NeZero.pos r))⟩
  rw [eDiv_modulus, eDiv, eDiv, eDiv, ← e_add]
  congr 1
  have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hr : ((r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [Nat.cast_add, Nat.cast_mul]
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

/-! ### Distance from `1`

Minor-arc estimates are stated through the distance of `e x` from `1`, which upstream tasks
compute as `2 |sin πx|` in 36 independent proofs and then bound above and below: by `2 π |x|`,
and by Jordan's inequality `4 x ≤ ‖e x - 1‖` on a half period.  The same lower bound is restated
for the standard additive character of `ZMod q`. -/

/-- `e` written the way Mathlib's lemmas on `exp (I * x)` expect. -/
private theorem e_eq_exp (x : ℝ) : e x = Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) := by
  rw [e, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- The chord distance from `1`. -/
theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h : (2 * Real.pi * x) / 2 = Real.pi * x := by ring
  rw [h, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Lipschitz bound at the integers. -/
theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one]
  have h : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

/-- Jordan's inequality on a half period. -/
theorem sin_pi_mul_ge_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have hpi : Real.pi * x ≤ Real.pi / 2 := by
    calc
      Real.pi * x ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have h := Real.mul_le_sin (x := Real.pi * x) (mul_nonneg Real.pi_pos.le h0) hpi
  have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
  rw [heq] at h
  exact h

/-- Jordan's inequality over a whole period, symmetric about `1 / 2`. -/
theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [min_eq_left (by linarith)]
    exact sin_pi_mul_ge_two_mul h0 ht
  · rw [min_eq_right (by linarith)]
    have h := sin_pi_mul_ge_two_mul (x := 1 - t) (by linarith) (by linarith)
    have hs : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    rw [hs] at h
    exact h

/-- Uniform lower bound for the sine away from both ends of a period. -/
theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ) (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hm : δ ≤ min x (1 - x) := le_min hleft (by linarith)
  have hs := sin_pi_mul_lower (show 0 ≤ x by linarith) (show x ≤ 1 by linarith)
  linarith

/-- Lower bound for the chord distance on a half period. -/
theorem norm_e_sub_one_ge_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    4 * x ≤ ‖e x - 1‖ := by
  have hsin := sin_pi_mul_ge_two_mul h0 h1
  have hnn : 0 ≤ Real.sin (Real.pi * x) := le_trans (mul_nonneg (by norm_num) h0) hsin
  rw [norm_e_sub_one, abs_of_nonneg hnn]
  linarith

/-- Lower bound for the chord distance within half a unit of an integer. -/
theorem norm_e_sub_one_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖e x - 1‖ := by
  rcases lt_or_ge x 0 with h | h
  · have hsym : ‖e x - 1‖ = ‖e (-x) - 1‖ := by
      have hprod : e x - 1 = e x * (1 - e (-x)) := by
        rw [mul_sub, mul_one, ← e_add, add_neg_cancel, e_zero]
      rw [hprod, norm_mul, norm_e, one_mul, norm_sub_rev]
    have hhalf : -x ≤ 1 / 2 := by
      have := (abs_le.mp hx).1
      linarith
    rw [hsym, abs_of_neg h]
    exact norm_e_sub_one_ge_of_le_half (neg_nonneg.mpr h.le) hhalf
  · rw [abs_of_nonneg h]
    exact norm_e_sub_one_ge_of_le_half h (abs_le.mp hx).2

/-- Lower bound for the chord distance over a whole period. -/
theorem norm_e_sub_one_ge_period {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    4 * min x (1 - x) ≤ ‖e x - 1‖ := by
  have hsin := sin_pi_mul_lower h0 h1
  have hnn : 0 ≤ min x (1 - x) := le_min h0 (by linarith)
  rw [norm_e_sub_one, abs_of_nonneg (le_trans (mul_nonneg (by norm_num) hnn) hsin)]
  linarith

/-- Distance to the nearest integer: the chord distance is at least `4` times the distance of `x`
from resonance. -/
theorem norm_e_sub_one_ge_round (x : ℝ) : 4 * |x - round x| ≤ ‖e x - 1‖ := by
  have hle : |x - round x| ≤ 1 / 2 := by
    rw [abs_sub_round_eq_min]
    rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have h := norm_e_sub_one_ge (x := x - (round x : ℝ)) hle
  have he : e (x - (round x : ℝ)) = e x := by
    rw [sub_eq_add_neg]
    exact e_add_int x (-round x)
  rwa [he] at h

/-- The sine does not change when the integer part is dropped. -/
theorem abs_sin_pi_mul_fract (x : ℝ) :
    |Real.sin (Real.pi * Int.fract x)| = |Real.sin (Real.pi * x)| := by
  have he : Real.pi * Int.fract x = Real.pi * x - (⌊x⌋ : ℝ) * Real.pi := by
    simp only [Int.fract]
    ring
  rw [he, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

/-- The same lower bound for Mathlib's standard additive character of `ZMod q`. -/
theorem stdAddChar_sub_one_lower (q k : ℕ) [NeZero q] (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤ (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).mpr hkR
  have hs := norm_e_sub_one_ge_period ht0 ht1
  have hchar : ZMod.stdAddChar (k : ZMod q) = e ((k : ℝ) / (q : ℝ)) := by
    have h := eDiv_eq_stdAddChar (m := q) (h := 1) (a := k)
    simp only [Nat.cast_one, one_mul, eDiv] at h
    exact h.symm
  rw [hchar]
  have h1 : (q : ℝ) * ((k : ℝ) / q) = (k : ℝ) := by field_simp
  have h2 : (q : ℝ) * (1 - (k : ℝ) / q) = (q : ℝ) - (k : ℝ) := by field_simp
  have hmin : (q : ℝ) * min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min ((q : ℝ) * ((k : ℝ) / q)) ((q : ℝ) * (1 - (k : ℝ) / q)) := by
    rcases le_total ((k : ℝ) / q) (1 - (k : ℝ) / q) with hab | hab
    · rw [min_eq_left hab, min_eq_left (mul_le_mul_of_nonneg_left hab hq.le)]
    · rw [min_eq_right hab, min_eq_right (mul_le_mul_of_nonneg_left hab hq.le)]
  calc
    4 * min (k : ℝ) ((q : ℝ) - k) =
        4 * min ((q : ℝ) * ((k : ℝ) / q)) ((q : ℝ) * (1 - (k : ℝ) / q)) := by rw [h1, h2]
    _ = 4 * ((q : ℝ) * min ((k : ℝ) / q) (1 - (k : ℝ) / q)) := by rw [hmin]
    _ = (q : ℝ) * (4 * min ((k : ℝ) / q) (1 - (k : ℝ) / q)) := by ring
    _ ≤ (q : ℝ) * ‖e ((k : ℝ) / (q : ℝ)) - 1‖ :=
        mul_le_mul_of_nonneg_left hs hq.le

end GoldbachCircleToolkit.NormalisedExp
