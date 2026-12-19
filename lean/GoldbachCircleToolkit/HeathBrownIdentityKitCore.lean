import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import GoldbachCircleToolkit.VaughanHeathBrownKitCore

/-!
# Heath-Brown identity kit

This kit proves the general Heath-Brown identity for the von Mangoldt function on the
Dirichlet convolution ring `ArithmeticFunction Real`, together with its classical `K = 2`
and `K = 3` specialisations, the support vanishing of the remainder below `(U + 1) ^ K`,
and the weighted finite-sum form with and without the remainder.

Let `M_U = trunc U μ` be the truncated Möbius function (the public `trunc` from
`VaughanHeathBrownKitCore`) and `D_U = μ - M_U`. For every `K ≥ 1` and every `U : ℕ` the
identity is

  `Λ = -∑_{j=1}^{K} (-1)^j * C(K,j) * M_U^j * ζ^(j-1) * log + D_U^K * ζ^(K-1) * log`.

The proof follows the classical route: `D_U * ζ = 1 - M_U * ζ`, so
`(1 - M_U * ζ)^K = (D_U * ζ)^K`; multiplying by `Λ` and expanding the left side with the
binomial theorem, using `ζ * Λ = log`, gives the identity.

Note on the remainder term. The remainder is the `log` form above, not the `Λ` form
`(-1)^K * D_U^K * ζ^(K-1) * Λ`. The latter is not equal to the correct remainder: for
`K = 1`, `U = 1`, `n = 6` the left side is `Λ 6 = 0` while the `Λ`-form formula gives
`2 * log 6`. The `Λ`-form remainder nevertheless also vanishes for `n < (U + 1)^K`; that
support statement is kept as `heath_brown_remainder_zero_of_lt`, and the matching `log`
statement used by the finite-sum theorems is `heath_brown_remainder_zero_of_lt_log`.
-/

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction
open scoped zeta
open scoped Moebius

namespace GoldbachCircleToolkit.HeathBrownIdentity

open GoldbachCircleToolkit.VaughanHeathBrownKitCore (trunc trunc_apply_of_le trunc_apply_of_gt)

/-- Binomial expansion of `(1 - x) ^ K` with the terms grouped by the power of `x`. -/
private lemma one_sub_pow_expand {R : Type*} [CommRing R] (x : R) (K : ℕ) :
    (1 - x) ^ K = ∑ j ∈ Finset.range (K + 1),
      (-1 : R) ^ j * x ^ j * (Nat.choose K j : R) := by
  rw [sub_pow]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hKj : K + 1 - 1 - j = K - j := by omega
  have hsub : K - (K - j) = j := Nat.sub_sub_self hjK
  have hchoose : Nat.choose K (K - j) = Nat.choose K j := Nat.choose_symm hjK
  have hsign : (-1 : R) ^ (K - j + K) = (-1 : R) ^ j := by
    have h2 : K - j + K = j + 2 * (K - j) := by omega
    rw [h2, pow_add, pow_mul]
    norm_num
  simp only [one_pow, hKj, hsub, hsign, hchoose, mul_one]

/-- Reindex the sum over `Icc 1 K` as a sum over `range K` shifted by one. -/
private lemma sum_Icc_one_eq_sum_range {R : Type*} [AddCommMonoid R] (K : ℕ) (F : ℕ → R) :
    (∑ j ∈ Finset.Icc 1 K, F j) = ∑ j ∈ Finset.range K, F (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    omega
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Evaluate a sum over `Icc 1 2`. -/
private lemma sum_Icc_one_two {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j ∈ Finset.Icc 1 2, f j) = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by norm_num : (1 : ℕ) ≤ 1 + 1),
    Finset.sum_Icc_succ_top (by norm_num : (1 : ℕ) ≤ 0 + 1),
    Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, zero_add]

/-- Evaluate a sum over `Icc 1 3`. -/
private lemma sum_Icc_one_three {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j ∈ Finset.Icc 1 3, f j) = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by norm_num : (1 : ℕ) ≤ 2 + 1),
    Finset.sum_Icc_succ_top (by norm_num : (1 : ℕ) ≤ 1 + 1),
    Finset.sum_Icc_succ_top (by norm_num : (1 : ℕ) ≤ 0 + 1),
    Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, zero_add]

/-- General Heath-Brown identity for every `K ≥ 1` and every truncation parameter `U`. -/
theorem heath_brown_identity (K : ℕ) (hK : 1 ≤ K) (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((trunc U (μ : ArithmeticFunction Real)) ^ j *
              (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log))
        + (μ - trunc U (μ : ArithmeticFunction Real)) ^ K *
            (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log := by
  let M : ArithmeticFunction Real := trunc U (μ : ArithmeticFunction Real)
  let Z : ArithmeticFunction Real := (ζ : ArithmeticFunction Real)
  let Lg : ArithmeticFunction Real := ArithmeticFunction.log
  let L : ArithmeticFunction Real := (Λ : ArithmeticFunction Real)
  let D : ArithmeticFunction Real := (μ : ArithmeticFunction Real) - M
  have hμZ : (μ : ArithmeticFunction Real) * Z = 1 := by
    simp [Z]
  have hZL : Z * L = Lg := by
    simp [Z, L, Lg]
  have hDZ : D * Z = 1 - M * Z := by
    simp [D, Z, M, sub_mul, hμZ]
  have hpow : (1 - M * Z) ^ K = D ^ K * Z ^ K := by
    rw [← hDZ, mul_pow]
  have hZLpow : Z ^ K * L = Z ^ (K - 1) * Lg := by
    have hZpow : Z ^ K = Z ^ (K - 1) * Z := by
      nth_rw 1 [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
    calc
      Z ^ K * L = (Z ^ (K - 1) * Z) * L := by rw [hZpow]
      _ = Z ^ (K - 1) * (Z * L) := by rw [mul_assoc]
      _ = Z ^ (K - 1) * Lg := by rw [hZL]
  have hterm : ∀ j : ℕ, 1 ≤ j →
      ((-1 : ArithmeticFunction Real) ^ j * (M * Z) ^ j *
          (Nat.choose K j : ArithmeticFunction Real)) * L
        = ((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg) := by
    intro j hj
    have hMjZj : (M * Z) ^ j * L = (M ^ j * Z ^ (j - 1)) * Lg := by
      have hZj : Z ^ j = Z ^ (j - 1) * Z := by
        nth_rw 1 [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
      calc
        (M * Z) ^ j * L = (M ^ j * Z ^ j) * L := by rw [mul_pow]
        _ = M ^ j * (Z ^ j * L) := by rw [mul_assoc]
        _ = M ^ j * ((Z ^ (j - 1) * Z) * L) := by rw [hZj]
        _ = M ^ j * (Z ^ (j - 1) * (Z * L)) := by rw [mul_assoc]
        _ = M ^ j * (Z ^ (j - 1) * Lg) := by rw [hZL]
        _ = (M ^ j * Z ^ (j - 1)) * Lg := by rw [mul_assoc]
    calc
      ((-1 : ArithmeticFunction Real) ^ j * (M * Z) ^ j *
          (Nat.choose K j : ArithmeticFunction Real)) * L
          = ((-1 : ArithmeticFunction Real) ^ j *
              (Nat.choose K j : ArithmeticFunction Real)) * ((M * Z) ^ j * L) := by ring
      _ = ((-1 : ArithmeticFunction Real) ^ j *
              (Nat.choose K j : ArithmeticFunction Real)) * ((M ^ j * Z ^ (j - 1)) * Lg) := by
            rw [hMjZj]
      _ = algebraMap Real (ArithmeticFunction Real)
              ((-1 : Real) ^ j * (Nat.choose K j : Real)) * ((M ^ j * Z ^ (j - 1)) * Lg) := by
            congr 1
            rw [map_mul, map_pow, map_neg, map_one, map_natCast]
      _ = ((-1 : Real) ^ j * (Nat.choose K j : Real)) • ((M ^ j * Z ^ (j - 1)) * Lg) := by
            exact (Algebra.smul_def _ _).symm
  have hexp := one_sub_pow_expand (M * Z) K
  have hsplit : (1 - M * Z) ^ K * L =
      L + ∑ j ∈ Finset.range K,
        ((-1 : ArithmeticFunction Real) ^ (j + 1) * (M * Z) ^ (j + 1) *
          (Nat.choose K (j + 1) : ArithmeticFunction Real)) * L := by
    calc
      (1 - M * Z) ^ K * L
          = ∑ j ∈ Finset.range (K + 1),
              ((-1 : ArithmeticFunction Real) ^ j * (M * Z) ^ j *
                (Nat.choose K j : ArithmeticFunction Real)) * L := by
            rw [hexp, Finset.sum_mul]
      _ = (∑ j ∈ Finset.range K,
              ((-1 : ArithmeticFunction Real) ^ (j + 1) * (M * Z) ^ (j + 1) *
                (Nat.choose K (j + 1) : ArithmeticFunction Real)) * L)
            + ((-1 : ArithmeticFunction Real) ^ 0 * (M * Z) ^ 0 *
                (Nat.choose K 0 : ArithmeticFunction Real)) * L := by
            rw [Finset.sum_range_succ']
      _ = L + ∑ j ∈ Finset.range K,
              ((-1 : ArithmeticFunction Real) ^ (j + 1) * (M * Z) ^ (j + 1) *
                (Nat.choose K (j + 1) : ArithmeticFunction Real)) * L := by
            rw [add_comm]
            congr 1
            simp
  have hR : (1 - M * Z) ^ K * L = D ^ K * Z ^ (K - 1) * Lg := by
    calc
      (1 - M * Z) ^ K * L = (D ^ K * Z ^ K) * L := by rw [hpow]
      _ = D ^ K * (Z ^ K * L) := by rw [mul_assoc]
      _ = D ^ K * (Z ^ (K - 1) * Lg) := by rw [hZLpow]
      _ = D ^ K * Z ^ (K - 1) * Lg := by rw [mul_assoc]
  have hsum : ∑ j ∈ Finset.range K,
        ((-1 : ArithmeticFunction Real) ^ (j + 1) * (M * Z) ^ (j + 1) *
          (Nat.choose K (j + 1) : ArithmeticFunction Real)) * L
      = ∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg)) := by
    rw [sum_Icc_one_eq_sum_range K
      (fun j => (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
        ((M ^ j * Z ^ (j - 1)) * Lg)))]
    apply Finset.sum_congr rfl
    intro j _
    exact hterm (j + 1) (by omega)
  have hmain : L + ∑ j ∈ Finset.Icc 1 K,
        (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
          ((M ^ j * Z ^ (j - 1)) * Lg)) = D ^ K * Z ^ (K - 1) * Lg := by
    rw [← hsum, ← hsplit, hR]
  calc
    (Λ : ArithmeticFunction Real) = L := rfl
    _ = (L + ∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg))) -
        ∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg)) := by ring
    _ = D ^ K * Z ^ (K - 1) * Lg -
        ∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg)) := by rw [hmain]
    _ = -(∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((M ^ j * Z ^ (j - 1)) * Lg))) + D ^ K * Z ^ (K - 1) * Lg := by ring
    _ = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) •
            ((trunc U (μ : ArithmeticFunction Real)) ^ j *
              (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log))
        + (μ - trunc U (μ : ArithmeticFunction Real)) ^ K *
            (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log := by
        simp only [M, Z, Lg, D]

/-- Explicit `K = 2` expansion of the Heath-Brown identity. -/
theorem heath_brown_k2_identity (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      (2 : Real) • (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log)
        - ((trunc U (μ : ArithmeticFunction Real)) ^ 2 * (ζ : ArithmeticFunction Real) *
            ArithmeticFunction.log)
        + ((μ - trunc U (μ : ArithmeticFunction Real)) ^ 2 *
            (ζ : ArithmeticFunction Real) * ArithmeticFunction.log) := by
  have h := heath_brown_identity 2 (by norm_num) U
  rw [h, sum_Icc_one_two]
  norm_num
  module

/-- Explicit `K = 3` expansion of the Heath-Brown identity. -/
theorem heath_brown_k3_identity (U : ℕ) :
    (Λ : ArithmeticFunction Real) =
      (3 : Real) • (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log)
        - (3 : Real) • ((trunc U (μ : ArithmeticFunction Real)) ^ 2 *
            (ζ : ArithmeticFunction Real) * ArithmeticFunction.log)
        + ((trunc U (μ : ArithmeticFunction Real)) ^ 3 *
            (ζ : ArithmeticFunction Real) ^ 2 * ArithmeticFunction.log)
        + ((μ - trunc U (μ : ArithmeticFunction Real)) ^ 3 *
            (ζ : ArithmeticFunction Real) ^ 2 * ArithmeticFunction.log) := by
  have h := heath_brown_identity 3 (by norm_num) U
  rw [h, sum_Icc_one_three]
  norm_num
  module

/-- The truncated Möbius difference vanishes at every `m ≤ U`. -/
private lemma trunc_mobius_sub_apply_eq_zero {U : ℕ} {m : ℕ} (hm : m ≤ U) :
    ((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) m = 0 := by
  rw [sub_apply, trunc_apply_of_le (f := (μ : ArithmeticFunction Real)) hm,
    sub_self]

/-- The `K`-fold Dirichlet convolution power of `μ - M_U` vanishes below `(U + 1) ^ K`. -/
private lemma sub_trunc_mobius_pow_apply_eq_zero (U : ℕ) :
    ∀ K : ℕ, 1 ≤ K → ∀ m : ℕ, m < (U + 1) ^ K →
      (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K) m = 0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
      intro m hm
      have hmU : m ≤ U := by
        have hlt : m < U + 1 := by simpa using hm
        omega
      simpa [pow_one] using trunc_mobius_sub_apply_eq_zero hmU
  | succ K hK ih =>
      intro m hm
      rw [pow_succ, ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero
      intro x hx
      have hxprod : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
      by_cases hcase : x.1 < (U + 1) ^ K
      · rw [ih x.1 hcase, zero_mul]
      · have hx1 : (U + 1) ^ K ≤ x.1 := le_of_not_gt hcase
        have hApos : 0 < (U + 1) ^ K := pow_pos (Nat.succ_pos U) K
        have hx2lt : x.2 < U + 1 := by
          have hlt : (U + 1) ^ K * x.2 < (U + 1) ^ K * (U + 1) := by
            calc
              (U + 1) ^ K * x.2 ≤ x.1 * x.2 := Nat.mul_le_mul_right x.2 hx1
              _ = m := hxprod
              _ < (U + 1) ^ (K + 1) := hm
              _ = (U + 1) ^ K * (U + 1) := by rw [pow_succ]
          exact (Nat.mul_lt_mul_left hApos).mp hlt
        have hx2U : x.2 ≤ U := by omega
        rw [trunc_mobius_sub_apply_eq_zero hx2U, mul_zero]

/-- Any convolution with the `K`-fold difference `(μ - M_U) ^ K` vanishes below `(U + 1) ^ K`. -/
private lemma sub_trunc_mobius_pow_mul_apply_eq_zero (G : ArithmeticFunction Real)
    {K : ℕ} (hK : 1 ≤ K) {U : ℕ} {n : ℕ} (hn : n < (U + 1) ^ K) :
    (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K * G) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hxprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hn0 : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
  have hxle : x.1 ≤ n := by
    have hx2pos : 0 < x.2 := by
      by_contra hx2
      have hx20 : x.2 = 0 := by omega
      rw [hx20, mul_zero] at hxprod
      exact hn0 hxprod.symm
    calc
      x.1 = x.1 * 1 := (mul_one x.1).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 hx2pos
      _ = n := hxprod
  have hpow0 := sub_trunc_mobius_pow_apply_eq_zero U K hK x.1 (lt_of_le_of_lt hxle hn)
  rw [hpow0, zero_mul]

/-- The `Λ`-form of the remainder vanishes below `(U + 1) ^ K`. -/
theorem heath_brown_remainder_zero_of_lt {K : ℕ} (hK : 1 ≤ K) {U : ℕ} {n : ℕ}
    (hn : n < (U + 1) ^ K) :
    ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
        (ζ : ArithmeticFunction Real) ^ (K - 1)) * (Λ : ArithmeticFunction Real)) n = 0 := by
  rw [mul_assoc]
  exact sub_trunc_mobius_pow_mul_apply_eq_zero _ hK hn

/-- The `log`-form of the remainder vanishes below `(U + 1) ^ K`. -/
theorem heath_brown_remainder_zero_of_lt_log {K : ℕ} (hK : 1 ≤ K) {U : ℕ} {n : ℕ}
    (hn : n < (U + 1) ^ K) :
    ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
        (ζ : ArithmeticFunction Real) ^ (K - 1)) * ArithmeticFunction.log) n = 0 := by
  rw [mul_assoc]
  exact sub_trunc_mobius_pow_mul_apply_eq_zero _ hK hn

/-- Weighted finite-sum Heath-Brown decomposition, including the remainder term. -/
theorem heath_brown_finite_sum (K : ℕ) (hK : 1 ≤ K) (U : ℕ) (F : ℕ → Real) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
      = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
            ∑ n ∈ Finset.Icc 1 N,
              (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n))
        + ∑ n ∈ Finset.Icc 1 N,
            (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
              (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n) := by
  have hpoint : ∀ n : ℕ,
      (Λ : ArithmeticFunction Real) n * F n
        = (-∑ j ∈ Finset.Icc 1 K,
              (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
                (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                  (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n))) * F n
          + (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
              (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n) := by
    intro n
    have h := congrArg (fun g : ArithmeticFunction Real => g n) (heath_brown_identity K hK U)
    rw [h]
    simp only [add_apply, neg_apply]
    rw [add_mul, neg_mul]
    congr 2
    simp
  calc
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
        = ∑ n ∈ Finset.Icc 1 N,
            ((-∑ j ∈ Finset.Icc 1 K,
                (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
                  (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                    (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n))) * F n
              + (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
                  (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n)) :=
          Finset.sum_congr rfl (fun n _ => hpoint n)
    _ = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
            ∑ n ∈ Finset.Icc 1 N,
              (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n))
        + ∑ n ∈ Finset.Icc 1 N,
            (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
              (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n) := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [neg_mul]
        rw [Finset.sum_neg_distrib]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring

/-- Weighted finite-sum Heath-Brown decomposition with the remainder dropped for `N < (U + 1) ^ K`. -/
theorem heath_brown_finite_sum_of_lt (K : ℕ) (hK : 1 ≤ K) (U : ℕ) (F : ℕ → Real) (N : ℕ)
    (hN : N < (U + 1) ^ K) :
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
      = -∑ j ∈ Finset.Icc 1 K,
          (((-1 : Real) ^ j * (Nat.choose K j : Real)) *
            ∑ n ∈ Finset.Icc 1 N,
              (((trunc U (μ : ArithmeticFunction Real)) ^ j *
                (ζ : ArithmeticFunction Real) ^ (j - 1) * ArithmeticFunction.log) n * F n)) := by
  rw [heath_brown_finite_sum K hK U F N]
  have hrem : ∑ n ∈ Finset.Icc 1 N,
      (((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) ^ K *
        (ζ : ArithmeticFunction Real) ^ (K - 1) * ArithmeticFunction.log) n) * F n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnle : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hnlt : n < (U + 1) ^ K := lt_of_le_of_lt hnle hN
    rw [heath_brown_remainder_zero_of_lt_log hK hnlt, zero_mul]
  rw [hrem, add_zero]

end GoldbachCircleToolkit.HeathBrownIdentity
