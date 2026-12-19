import Mathlib

/-!
# Separation of fractional parts at a rational approximation

Let `α` be approximated by the reduced fraction `a / q` with error at most `1 / q ^ 2`, and
let `h` be a nonzero integer with `2 * |h| ≤ q`. Then `α * h` is at distance at least
`1 / (2 * q)` from every integer, and the fractional parts of `α * m` and `α * n` are
separated by the same amount when `2 * |m - n| ≤ q`.

The two main theorems distill, verbatim and at the same lines, a proof present in three
Apache-2.0 upstream `goldbach-proofs` files (see `docs/attribution.d/FractSeparationKit.md`).
The corollaries specialize the pair form to a single index, to both ends of the unit
interval, and to consecutive indices.
-/

noncomputable section

namespace GoldbachCircleToolkit.FractSeparation

/-- A reduced rational approximation with error at most `q⁻²` separates frequencies whose
index difference is at most `q / 2`, uniformly over the nearest integer. -/
theorem separation_of_rational_approximation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℤ) (hne : h ≠ 0) (hsmall : 2 * |h| ≤ (q : ℤ)) (k : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhpos : (0 : ℤ) < |h| := abs_pos.mpr hne
  have hnotdvd : ¬ (q : ℤ) ∣ h := by
    intro hd
    have hle := Int.le_of_dvd hhpos ((dvd_abs (q : ℤ) h).mpr hd)
    omega
  have hnonzero : a * h - k * (q : ℤ) ≠ 0 := by
    intro hz
    apply hnotdvd
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨k, ?_⟩
    linear_combination hz
  have hinteger : (1 : ℝ) ≤ |(a : ℝ) * h - (k : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hnonzero
  have hsmallR : (2 : ℝ) * |(h : ℝ)| ≤ q := by exact_mod_cast hsmall
  have herr : (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| ≤ 1 / 2 := by
    have hb := (le_div_iff₀ (sq_pos_of_pos hqR)).mp happrox
    have hc := mul_le_mul_of_nonneg_left hsmallR
      (mul_nonneg hqR.le (abs_nonneg (α - (a : ℝ) / q)))
    nlinarith
  have hid : (a : ℝ) * h - (k : ℝ) * q =
      (q : ℝ) * (α * h - k) - (q : ℝ) * (α - (a : ℝ) / q) * h := by
    field_simp
    ring
  have htri : |(a : ℝ) * h - (k : ℝ) * q| ≤
      (q : ℝ) * |α * h - k| + (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| := by
    rw [hid]
    calc
      _ ≤ |(q : ℝ) * (α * h - k)| + |(q : ℝ) * (α - (a : ℝ) / q) * h| :=
        abs_sub _ _
      _ = _ := by simp only [abs_mul, abs_of_pos hqR]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  nlinarith

/-- Fractional parts at two nearby distinct indices are separated by the same bound. -/
theorem fract_separation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (m n : ℤ) (hne : m ≠ n) (hsmall : 2 * |m - n| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ |Int.fract (α * m) - Int.fract (α * n)| := by
  have hs := separation_of_rational_approximation α a q hq hcop happrox
    (m - n) (sub_ne_zero.mpr hne) hsmall (⌊α * m⌋ - ⌊α * n⌋)
  simpa only [Int.fract, Int.cast_sub, mul_sub, sub_sub_sub_comm] using hs

/-- The one-index case: `fract (α * h)` is at least `1 / (2 * q)` away from `0`. -/
theorem fract_separation_from_zero
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℤ) (hne : h ≠ 0) (hsmall : 2 * |h| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ Int.fract (α * h) := by
  have hs := fract_separation α a q hq hcop happrox h 0 hne (by simpa using hsmall)
  have hz : Int.fract (α * (0 : ℤ)) = 0 := by simp
  rw [hz, sub_zero, abs_of_nonneg (Int.fract_nonneg (α * h))] at hs
  exact hs

/-- The one-index case at both unit-interval ends: `fract (α * h)` is also `1 / (2 * q)`
away from `1`. -/
theorem fract_separation_endpoints
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℤ) (hne : h ≠ 0) (hsmall : 2 * |h| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ Int.fract (α * h) ∧
      1 / (2 * (q : ℝ)) ≤ 1 - Int.fract (α * h) := by
  have hpos : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
  have hlow := fract_separation_from_zero α a q hq hcop happrox h hne hsmall
  have hne_fract : Int.fract (α * h) ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos hlow)
  refine ⟨hlow, ?_⟩
  have hs := fract_separation_from_zero α a q hq hcop happrox (-h) (by omega)
    (by simpa using hsmall)
  have hmul : α * ((-h : ℤ) : ℝ) = -(α * h) := by push_cast; ring
  rw [hmul, Int.fract_neg hne_fract] at hs
  exact hs

/-- The phase-bin case: consecutive indices are separated by the same bound if `2 ≤ q`. -/
theorem fract_separation_adjacent
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hq2 : 2 ≤ q) (n : ℤ) :
    1 / (2 * (q : ℝ)) ≤
      |Int.fract (α * ((n + 1 : ℤ) : ℝ)) - Int.fract (α * (n : ℝ))| := by
  have hne : (n + 1 : ℤ) ≠ n := by omega
  have hsmall : 2 * |((n + 1 : ℤ) - n)| ≤ (q : ℤ) := by
    have hcast : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    simpa using hcast
  exact fract_separation α a q hq hcop happrox (n + 1) n hne hsmall

end GoldbachCircleToolkit.FractSeparation
