import Mathlib
import GoldbachCircleToolkit.RegularizedLSeriesMellinKit

/-!
# Dirichlet characters as arithmetic functions

Upstream proofs that work with Dirichlet characters keep re-deriving the same interface facts
between a character `χ`, the arithmetic function `toArithmeticFunction (fun n => χ n)`, its
`LSeries`, Mathlib's `χ.LFunction`, and operations on the character itself (raising the level,
products of characters, the mean over a period).  A per-task scan of `lean/Conjectures` in
`CGandGameEngineLearner/goldbach-proofs` finds each of them proved independently in 31 or 32
tasks.

* `primePower_zeta`, `primePower_one`, `primePower_character`: values at a prime power;
* `arithmetic_convolution_nonneg`, `arithmetic_convolution_re_nonneg`: a convolution of
  nonnegative functions is nonnegative (over `ℝ`, and for real-valued functions over `ℂ`);
* `quadratic_character_im`, `quadratic_mul`, `quadratic_changeLevel`: quadratic characters;
* `LSeries_character_summable`, `LSeries_character_eq`, `LSeries_zeta_complex_eq`,
  `LSeries_zetaMul_eq`: the `LSeries` of a character is its `LFunction`, and `ζ` and `ζ * χ`;
* `changeLevel_natCast`, `productCharacter`, `productCharacter_apply`,
  `productCharacter_quadratic`, `productCharacter_ne_one_of_levels_ne`,
  `primitiveCharacter_eq_one_iff`: levels and products;
* `characterMean`, `characterMean_norm_le`, `characterMean_eq_zero`: the mean over a period.

`characterMean_eq_zero` uses `dirichletCharacter_sum_range_eq_zero` from
`RegularizedLSeriesMellinKit`, which is why this module imports it.

## Attribution

**Adapted.**  The statements and proofs of `primePower_zeta`, `primePower_one`,
`primePower_character`, `quadratic_character_im`, `LSeries_character_summable`,
`LSeries_character_eq`, `LSeries_zeta_complex_eq`, `LSeries_zetaMul_eq`, `changeLevel_natCast`,
`productCharacter`, `productCharacter_apply`, `productCharacter_ne_one_of_levels_ne`,
`primitiveCharacter_eq_one_iff`, `characterMean`, `characterMean_norm_le` and
`characterMean_eq_zero` are those of `lean/Conjectures/Goldbach/VinogradovThreePrimes.lean`
(`CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).  `arithmetic_convolution_nonneg` is
upstream's statement moved from the `ComplexOrder` ordering to `ℝ`, and
`arithmetic_convolution_re_nonneg`, `quadratic_mul`, `quadratic_changeLevel` and the proof of
`productCharacter_quadratic` are new.  `docs/attribution.d/DirichletCharacterArithmeticKit.md`
has the declaration-by-declaration account.
-/
namespace GoldbachCircleToolkit.DirichletCharacterArithmetic

open ArithmeticFunction DirichletCharacter Finset

/-! ### Values at prime powers -/

open Complex in
/-- `ζ` is `1` at every prime power. -/
theorem primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ k) = 1 := by
  simp [hp.ne_zero]

/-- The constant function `1` vanishes at every positive prime power. -/
theorem primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p ^ k) = (0 : ℂ) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p ^ (k + 1) ≠ 1 := by
      have h : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

/-- A character, seen as an arithmetic function, is multiplicative at prime powers. -/
theorem primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (fun n : ℕ => χ (n : ZMod q)) (p ^ k) = χ (p : ZMod q) ^ k := by
  rw [(χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero k hp.ne_zero)).symm, Nat.cast_pow, map_pow]

/-- A convolution of nonnegative real arithmetic functions is nonnegative. -/
theorem arithmetic_convolution_nonneg {f g : ArithmeticFunction ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f * g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)

/-- A convolution of real-valued arithmetic functions is real-valued, and nonnegative when both
factors are. -/
theorem arithmetic_convolution_re_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ (f n).re ∧ (f n).im = 0) (hg : ∀ n, 0 ≤ (g n).re ∧ (g n).im = 0) (n : ℕ) :
    0 ≤ ((f * g) n).re ∧ ((f * g) n).im = 0 := by
  have key : ∀ a b : ℕ, ∃ r : ℝ, 0 ≤ r ∧ f a * g b = (r : ℂ) := by
    intro a b
    obtain ⟨hfa, hfa0⟩ := hf a
    obtain ⟨hgb, hgb0⟩ := hg b
    have hm : (f a).re * (g b).re = (f a * g b).re := by
      simp [Complex.mul_re, hfa0, hgb0]
    refine ⟨(f a * g b).re, ?_, ?_⟩
    · rw [← hm]
      exact mul_nonneg hfa hgb
    · apply Complex.ext
      · rw [← hm, Complex.ofReal_re]
      · have him : (f a * g b).im = 0 := by simp [Complex.mul_im, hfa0, hgb0]
        rw [him, Complex.ofReal_im]
  rw [ArithmeticFunction.mul_apply]
  choose r hr0 hr using fun x : ℕ × ℕ => key x.1 x.2
  have hsum : (∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2) =
      ((∑ x ∈ n.divisorsAntidiagonal, r x) : ℝ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun x _ => hr x
  rw [hsum]
  exact ⟨by exact_mod_cast sum_nonneg fun x _ => hr0 x, Complex.ofReal_im _⟩

/-! ### Quadratic characters -/

/-- A quadratic character takes real values. -/
theorem quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h | h | h <;> simp [h]

/-- The product of two quadratic characters is quadratic. -/
theorem quadratic_mul {q : ℕ} {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    (χ * ψ) ^ 2 = 1 := by
  simp [mul_pow, -map_pow, hχ, hψ]

/-- Raising the level keeps a character quadratic. -/
theorem quadratic_changeLevel {q m : ℕ} (hqm : q ∣ m) {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) : (χ.changeLevel hqm) ^ 2 = 1 := by
  ext a
  have hsq : (χ ^ 2) (((a : ZMod m)).cast) =
      χ (((a : ZMod m)).cast) * χ (((a : ZMod m)).cast) := by
    rw [pow_two, MulChar.mul_apply]
  have hu : IsUnit (((a : ZMod m)).cast : ZMod q) :=
    (ZMod.castHom hqm (ZMod q)).isUnit_map a.isUnit
  rw [pow_two, MulChar.mul_apply, χ.changeLevel_eq_cast_of_dvd hqm a, ← hsq, hχ,
    MulChar.one_apply hu, MulChar.one_apply a.isUnit]

/-! ### `LSeries` of a character and its `LFunction` -/

/-- The coefficients of a character are summable right of the line `1`. -/
theorem LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => toArithmeticFunction (fun n : ℕ => χ (n : ZMod q)) n) s := by
  refine (LSeriesSummable_congr s fun {_} hn => ?_).mpr (ZMod.LSeriesSummable_of_one_lt_re χ hs)
  exact (χ.apply_eq_toArithmeticFunction_apply hn).symm

/-- The `LSeries` of a character is its `LFunction`. -/
theorem LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => toArithmeticFunction (fun n : ℕ => χ (n : ZMod q)) n) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun {_} hn => (χ.apply_eq_toArithmeticFunction_apply hn).symm) s

/-- The `LSeries` of `ζ` is the Riemann zeta function. -/
theorem LSeries_zeta_complex_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {_} hn => ?_) s
  simp [hn]

/-- `ζ * χ` has `L`-series `ζ (s) · L (s, χ)`. -/
theorem LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ.zetaMul n) s = riemannZeta s * χ.LFunction s := by
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by simp [hn]) hs
  rw [DirichletCharacter.zetaMul,
    ArithmeticFunction.LSeries_mul' hz (LSeries_character_summable χ hs),
    LSeries_character_eq χ hs, LSeries_zeta_complex_eq hs]

/-! ### Levels and products -/

/-- A character read at a natural number does not change when the level is raised. -/
theorem changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q ∣ m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m) = χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hqm] at h
  exact h

/-- The product of characters of levels `q` and `r`, as a character of level `q * r`. -/
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q * r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

theorem productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    productCharacter χ ψ (n : ZMod (q * r)) = χ (n : ZMod q) * ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q * r)
  · simp only [productCharacter, MulChar.mul_apply, changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

/-- The product of two quadratic characters is quadratic. -/
theorem productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    (productCharacter χ ψ) ^ 2 = 1 := by
  rw [productCharacter, mul_pow, quadratic_changeLevel _ hχ, quadratic_changeLevel _ hψ, one_mul]

/-- Two primitive characters of different levels do not multiply to `1`. -/
theorem productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ ^ 2 = 1) (hqr : q ≠ r) :
    productCharacter χ ψ ≠ 1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q)) ^ 2 = 1 := by rw [← map_pow, hψ2, map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      χ.changeLevel (dvd_mul_right q r) = (χ.changeLevel (dvd_mul_right q r) *
          ψ.changeLevel (dvd_mul_left r q)) * ψ.changeLevel (dvd_mul_left r q) := by
        rw [mul_assoc, ← pow_two, h2, mul_one]
      _ = ψ.changeLevel (dvd_mul_left r q) := by
        rw [show χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q) = 1 from h,
          one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel, hχ, hψ] at hc
  exact hqr hc

/-- Only the principal character has principal primitive character. -/
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h,
      DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

/-! ### The mean over a period -/

/-- The mean of a character over one period. -/
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ range q, χ (n : ZMod q)) / (q : ℂ)

theorem characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖ ≤ 1 := by
  rw [characterMean, norm_div, Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0 : ℝ) < q)).mpr
  calc
    ‖∑ n ∈ range q, χ (n : ZMod q)‖ ≤ ∑ n ∈ range q, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range q, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ = q := by simp

theorem characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    characterMean χ = 0 := by
  rw [characterMean, RegularizedLSeriesMellin.dirichletCharacter_sum_range_eq_zero hχ, zero_div]

end GoldbachCircleToolkit.DirichletCharacterArithmetic
