import GoldbachCircleToolkit.CharTwoPolynomialKit

/-!
# End-to-end demo for `CharTwoPolynomialKit`

Concrete instances over `ZMod 2` and `F₂[X]`, each one a call to a theorem of the kit followed by
`decide`, `norm_num` or `simp` on the remaining arithmetic.

* `prod_pow_two_pow` gives `X ^ 1 * X ^ 2 * X ^ 4 = X ^ 7`.
* `sum_range_two_pow_eq` gives `1 + 2 + 4 + 8 = 15`.
* `pow_two_pow_sum` is the Frobenius endomorphism: `(X + 1) ^ 4 = X ^ 4 + 1` in `F₂[X]`.
* `sum_eps_prod` is evaluated for a surjective and for a non-surjective map on `Fin 2`.
* `sum_moebius_sq_dvd` kills the Möbius sum over the square divisors of `X ^ 2`, and
  `abs_moebius_le_one` bounds the Möbius function.
* `coeff_truncation` reads a coefficient off a truncated sum, and `truncation_sub` is the
  additivity of that truncation in `F₂`, where `-` is `+`.
* `X_dvd_sub_C_iff`, `not_X_dvd_X_sub_C`, `not_X_dvd_C_mul_X_sub_C` and `not_dvd_mul_of_not_dvd`
  decide divisibility by `X` through the constant term.
* `zmod2_eq_zero_or_one` and `zmod2_add_self` give the idempotence of multiplication and the
  vanishing of `x + x + x + x`, and `isUnit_eq_one` says a unit of `F₂[X]` is `1`.
-/

namespace GoldbachCircleToolkit.CharTwoPolynomialDemo

open Polynomial Finset
open scoped BigOperators
open CharTwoPolynomial

/-- A product of powers `X ^ 2 ^ j` over `j < 3` collapses to `X ^ (1 + 2 + 4)`. -/
theorem charTwoPolynomialDemo_prod_pow :
    (∏ j ∈ Finset.range 3, (X : Polynomial (ZMod 2)) ^ (2 ^ j)) = X ^ 7 := by
  rw [prod_pow_two_pow]
  have h : (∑ j ∈ Finset.range 3, (2 : ℕ) ^ j) = 7 := by decide
  rw [h]

/-- The geometric sum of the first four powers of two. -/
theorem charTwoPolynomialDemo_sum_range : (∑ j ∈ Finset.range 4, (2 : ℕ) ^ j) = 15 := by
  rw [sum_range_two_pow_eq]
  norm_num

/-- The Frobenius endomorphism of `F₂[X]` on a sum of two terms. -/
theorem charTwoPolynomialDemo_frobenius :
    ((X : Polynomial (ZMod 2)) + C 1) ^ (2 ^ 2) = X ^ (2 ^ 2) + C 1 := by
  have h : (∑ i : Fin 2, (![X, C 1] : Fin 2 → Polynomial (ZMod 2)) i) = X + C 1 := by
    simp [Fin.sum_univ_two]
  rw [← h, pow_two_pow_sum, Fin.sum_univ_two]
  norm_num

/-- The sign-vector sum for the identity map on `Fin 2`: the only sign vector that survives
multiplies both entries, so the sum is the product `C 1 * X = X`. -/
theorem charTwoPolynomialDemo_sum_eps_prod_surj :
    (∑ ε : Fin 2 → Bool, ∏ j : Fin 2, (if ε j then (![C 1, X] : Fin 2 → Polynomial (ZMod 2)) j else 0))
      = X := by
  have h := sum_eps_prod (fun j : Fin 2 => j) (![C 1, X] : Fin 2 → Polynomial (ZMod 2))
  have hs : Function.Surjective (fun j : Fin 2 => j) := Function.surjective_id
  rw [ite_eq_left hs] at h
  rw [h]
  simp [Fin.prod_univ_two]

/-- The sign-vector sum for the constant map on `Fin 2`: every term carries a factor indexed by
the same image `0`, and the sum over the two signs of that factor is `0`. -/
theorem charTwoPolynomialDemo_sum_eps_prod_nonsurj :
    (∑ ε : Fin 2 → Bool, ∏ j : Fin 2, (if ε 0 then (![C 1, X] : Fin 2 → Polynomial (ZMod 2)) j else 0))
      = 0 := by
  have hns : ¬ Function.Surjective (fun _ : Fin 2 => (0 : Fin 2)) := by
    intro hs
    have := hs 1
    simp at this
  have h := sum_eps_prod (fun _ : Fin 2 => (0 : Fin 2)) (![C 1, X] : Fin 2 → Polynomial (ZMod 2))
  rw [ite_eq_right hns] at h
  rw [h]

/-- The Möbius sum over the square divisors of `X ^ 2`, taken over all monic polynomials of
degree at most `1`: the theorem applies with `P = X`, and the sum is `0`. -/
theorem charTwoPolynomialDemo_moebius_sq :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ (X : Polynomial (ZMod 2)) ^ 2)
        (Classical.decPred _) (GoldbachCircleToolkit.MonicPolynomialParam.MDle (F := ZMod 2) 1),
      UniqueFactorizationMonoid.moebius D) = 0 := by
  refine sum_moebius_sq_dvd (X ^ 2) (pow_ne_zero 2 Polynomial.X_ne_zero) _ (fun D hD => ?_) X
    Polynomial.irreducible_X (dvd_refl _)
  rw [GoldbachCircleToolkit.MonicPolynomialParam.mem_MDle]
  have hX2 : (X : Polynomial (ZMod 2)) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0] at hD
    simp at hD
  have hlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD0
  refine ⟨Polynomial.Monic.def.mpr ((zmod2_eq_zero_or_one D.leadingCoeff).resolve_left hlc), ?_⟩
  have hdeg := Polynomial.natDegree_le_of_dvd hD hX2
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg
  omega

/-- The Möbius function is bounded by one in absolute value. -/
theorem charTwoPolynomialDemo_abs_moebius :
    |UniqueFactorizationMonoid.moebius ((X : Polynomial (ZMod 2)) * (X + C 1))| ≤ 1 :=
  abs_moebius_le_one _

/-- The truncated sum of a coefficient vector has that vector as coefficients. -/
theorem charTwoPolynomialDemo_coeff :
    (∑ j : Fin 3, C ((![0, 1, 1] : Fin 3 → ZMod 2) j) * X ^ (j : ℕ)).coeff 1 = 1 :=
  coeff_truncation (fun j : Fin 3 => (![0, 1, 1] : Fin 3 → ZMod 2) j) (1 : Fin 3)

/-- In `F₂` the truncation map is additive, because `-` is `+` there. -/
theorem charTwoPolynomialDemo_truncation_sub :
    (∑ j : Fin 2, C ((![1, 0] - ![0, 1] : Fin 2 → ZMod 2) j) * X ^ (j : ℕ)) =
      (∑ j : Fin 2, C ((![1, 0] : Fin 2 → ZMod 2) j) * X ^ (j : ℕ)) -
        (∑ j : Fin 2, C ((![0, 1] : Fin 2 → ZMod 2) j) * X ^ (j : ℕ)) :=
  truncation_sub _ _

/-- Divisibility by `X` is the vanishing of the constant term. -/
theorem charTwoPolynomialDemo_X_dvd_iff :
    ¬ (X : Polynomial (ZMod 2)) ∣ (X ^ 2 + X + C 1) - C 0 := by
  rw [X_dvd_sub_C_iff]
  simp

/-- `X` divides no `X - C a` with `a = 1`. -/
theorem charTwoPolynomialDemo_not_X_dvd_sub : ¬ (X : Polynomial (ZMod 2)) ∣ X - C 1 :=
  not_X_dvd_X_sub_C one_ne_zero

/-- `X` divides no product `C b * (X - C a)` with `a = b = 1`. -/
theorem charTwoPolynomialDemo_not_X_dvd :
    ¬ (X : Polynomial (ZMod 2)) ∣ C 1 * (X - C 1) :=
  not_X_dvd_C_mul_X_sub_C one_ne_zero one_ne_zero

/-- Divisibility of `(X + 1) * (X ^ 2 + 1)` by `X` is divisibility of `X ^ 2 + 1`: both fail,
since the constant term is `1`. -/
theorem charTwoPolynomialDemo_not_dvd_mul :
    ¬ (X : Polynomial (ZMod 2)) ∣ (X + C 1) * (X ^ 2 + C 1) := by
  rw [not_dvd_mul_of_not_dvd X (X + C 1) (X ^ 2 + C 1) Polynomial.irreducible_X
    (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1))
    (by rw [X_dvd_iff]; simp)]
  rw [X_dvd_iff]
  simp

/-- Multiplication in `ZMod 2` is idempotent. -/
theorem charTwoPolynomialDemo_zmod2_mul (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num

/-- Four copies of `x` sum to `0`. -/
theorem charTwoPolynomialDemo_zmod2_add (x : ZMod 2) : x + x + x + x = 0 := by
  simp [zmod2_add_self]

/-- A unit of `F₂[X]` is `1`, so its fifth power is itself. -/
theorem charTwoPolynomialDemo_isUnit (D : Polynomial (ZMod 2)) (hD : IsUnit D) : D ^ 5 = D := by
  rw [isUnit_eq_one D hD, one_pow]

end GoldbachCircleToolkit.CharTwoPolynomialDemo
