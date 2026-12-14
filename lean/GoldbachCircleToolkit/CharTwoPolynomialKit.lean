import Mathlib
import GoldbachCircleToolkit.MonicPolynomialParamKit

/-!
# Elementary algebra over the field with two elements and in characteristic two

The characteristic-two tasks of `CGAndGameEngineLearner/goldbach-proofs` re-prove a handful of
elementary identities in file after file.  This module states them once, under the names the
upstream files use.  A read-only scan of `lean/Conjectures` there (tasks outside `Cuts/`, commit
`1e0dc60e`) counts, for each declaration, the tasks that define it privately:

* `prod_pow_two_pow` (18 tasks), `pow_two_pow_sum` (18), `sum_eps_prod` (12),
  `sum_range_two_pow_eq` (18): a product of powers `x ^ 2 ^ j` is `x ^ ∑ 2 ^ j`; the Frobenius
  power `2 ^ m` of a finite sum is the sum of the Frobenius powers; the sum of the products
  `∏ j, (if ε (φ j) then d j else 0)` over all sign vectors `ε : Fin s → Bool` is `∏ j, d j`
  when `φ` is surjective and `0` otherwise; and `∑ j < s, 2 ^ j = 2 ^ s - 1`;
* `sum_moebius_sq_dvd` (18), `abs_moebius_le_one` (25): if the square of an irreducible `P`
  divides `F`, the Möbius function of `F₂[X]` sums to `0` over the square divisors of `F`, and
  it only takes the values `1`, `-1`, `0`;
* `coeff_truncation` (18), `truncation_sub` (12), `coeff_finset_sum` (39): the truncated sum
  `∑ j : Fin ts, C (d j) * X ^ j` has coefficients `d`, the truncation map is additive, and the
  coefficient of a finite sum of polynomials is the sum of the coefficients;
* `not_X_dvd_C_mul_X_sub_C` (18), `not_X_dvd_X_sub_C` (18), `X_dvd_sub_C_iff` (24),
  `not_dvd_mul_of_not_dvd` (18): `X` divides `J - C b` exactly when `J(0) = b`, `X` never
  divides `C b * (X - C a)` with `a b ≠ 0` nor `X - C a` with `a ≠ 0`, and for irreducible `P`
  not dividing `L`, `P ∣ L * g` is the same as `P ∣ g`;
* `zmod2_eq_zero_or_one` (28), `zmod2_add_self` (34), `isUnit_eq_one` (18): the two elements of
  `ZMod 2`, `x + x = 0`, and a unit of `F₂[X]` is `1`.

The degree bound `natDegree_truncation_le` that 18 upstream files define next to
`coeff_truncation` is not restated: it is `GoldbachCircleToolkit.MonicPolynomialParam.tail_natDegree_le`
over a field as it stands.

Eight of the sixteen statements are, up to the way they are phrased, lemmas that Mathlib or this
toolkit already has, and they are kept only as named wrappers so that the upstream files can call
them by the name they use: `prod_pow_two_pow` is `Finset.prod_pow_eq_pow_sum`, `pow_two_pow_sum` is
`sum_pow_char_pow`, `zmod2_add_self` is `CharTwo.add_self_eq_zero`, `coeff_finset_sum` is
`Polynomial.finsetSum_coeff`, `coeff_truncation` is
`GoldbachCircleToolkit.MonicPolynomialParam.polyOf_coeff_lt` read off the lower part of `polyOf`,
`sum_range_two_pow_eq` is `GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul` at `q = 2`,
`not_X_dvd_X_sub_C` is the case `b = 1` of `not_X_dvd_C_mul_X_sub_C`, and `zmod2_eq_zero_or_one`
is `CharTwo.natCast_cases`.  `isUnit_eq_one` and `abs_moebius_le_one` have no Mathlib counterpart.
The generalisations (`Type*` for `Type`, a field `F` for `ZMod 2`, an unnecessary `DecidableEq`
dropped) are new; the specialised statements are those of the upstream files.

## Attribution

**Adapted** from `CGAndGameEngineLearner/goldbach-proofs` (Apache License 2.0), commit
`1e0dc60e`.  The statements and proofs are taken from these upstream files, whose header notices
are quoted verbatim:

* `lean/Conjectures/Goldbach/F2tCrtTraceParseval.lean` lines 20, 42, 51, 102, 34, 425, 457, 465
  (`prod_pow_two_pow`, `pow_two_pow_sum`, `sum_eps_prod`, `coeff_finset_sum`,
  `sum_range_two_pow_eq`, `isUnit_eq_one`, `abs_moebius_le_one`, `sum_moebius_sq_dvd`); the file
  carries no notice beyond its title
  `# Wave 151-B: general-s sharp witness, inductive box positivity, squarefree sieve,`.
* `lean/Conjectures/Goldbach/F2tCompositeCrtParseval.lean` lines 629, 649 (`coeff_truncation`,
  `truncation_sub`); the file carries no notice beyond its title
  `# Wave 150-B: 2^s-hypercube threshold, composite CRT Parseval, box Cauchy-Schwarz,`.
* `lean/Conjectures/TwinPrimes/F2tMixedLambdaConstantTermLaw.lean` lines 765, 771, 781, 1777
  (`not_X_dvd_X_sub_C`, `not_X_dvd_C_mul_X_sub_C`, `X_dvd_sub_C_iff`, `not_dvd_mul_of_not_dvd`),
  whose header reads
  `Author: nap <249539153+CappuChira@users.noreply.github.com>`.
* `lean/Conjectures/Goldbach/F2tAllSignPatternsEquidist/Part1QuadraticCollapse.lean` lines 229,
  234 (`zmod2_eq_zero_or_one`, `zmod2_add_self`), whose header reads
  `-- Copyright (c) 2026 CappuChira. MIT License.` and
  `-- Adapted from Char2Chowla.Part1QuadraticCollapse.`

`sum_eps_prod`, `sum_moebius_sq_dvd`, `abs_moebius_le_one`, `truncation_sub`,
`not_X_dvd_C_mul_X_sub_C`, `X_dvd_sub_C_iff` and `not_dvd_mul_of_not_dvd` keep the upstream
proofs (in `sum_eps_prod` the conditionals are driven by `ite_eq_left` / `ite_eq_right` where
upstream folds the decidability instance by hand); `prod_pow_two_pow`, `pow_two_pow_sum`,
`coeff_finset_sum`, `zmod2_add_self` are one-line Mathlib applications instead of the upstream
inductions; `coeff_truncation` and `sum_range_two_pow_eq` are derived from `MonicPolynomialParamKit`;
`zmod2_eq_zero_or_one`, `not_X_dvd_X_sub_C` and `isUnit_eq_one` are
short consequences of Mathlib lemmas and of the theorems above them, where upstream runs case
splits or a degree argument.  `docs/attribution.d/CharTwoPolynomialKit.md` has the
declaration-by-declaration account.

## Related results already in this toolkit

The duplication check against `main` finds no restatement.  Its one hit at or above 0.80 was a
degree bound for the truncated sum that is now left to
`GoldbachCircleToolkit.MonicPolynomialParam.tail_natDegree_le`; every statement kept scores at
most 0.79, and each hit at or above 0.45 is a statement about `ℕ` or `ℤ` that shares only the
tokens `∑`, `2 ^` and `∣`.  They are named so that a reader can see why they are not the
same: `GoldbachCircleToolkit.GoldbachBound.dvd_sub_iff_dvd_of_dvd`,
`GoldbachCircleToolkit.GoldbachBound.dvd_sub_iff_eq_mod_of_not_dvd`,
`GoldbachCircleToolkit.DIZeroFrequency.dvd_iff_of_dvd_sub` and
`GoldbachCircleToolkit.DigitGateMomentsKit.SingularRatio.dvd_add_step_iff` are divisibility
criteria for a difference in `ℕ` or `ℤ`, next to `X_dvd_sub_C_iff` and `not_dvd_mul_of_not_dvd`;
`GoldbachCircleToolkit.exists_subset_pow_two_sum`, `GoldbachCircleToolkit.exists_exact_k_pow_two_sum`
and `GoldbachCircleToolkit.split_pow_two_tuple` write a natural number as a sum of powers of two,
next to `pow_two_pow_sum`, `sum_range_two_pow_eq`, `coeff_truncation` and `truncation_sub`, with
`GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul` the multiplicative form from which
`sum_range_two_pow_eq` follows;
`GoldbachCircleToolkit.SubsetSumPadding.geom_sum_mul_pow_succ` is a geometric sum over `Fin (n + 1)`,
next to `truncation_sub`; `GoldbachCircleToolkit.DyadicMultiplicativeFourierL1.bitAt_zero_or_one`
is the binary digit of a natural number and `TwistedGRH.S_eq_of_gt_one` a conditional sum, next to
`zmod2_eq_zero_or_one`; `GoldbachCircleToolkit.OddPerfectSigmaGraphKit.EulerForm.p_dvd_n` is a
factor of a special natural number, next to `not_X_dvd_C_mul_X_sub_C` and `not_X_dvd_X_sub_C`.  The nearest in content is
`GoldbachCircleToolkit.SquarefreeMobiusSieve.moebius_sq_eq_sum_sq_dvd`, the identity
`μ n ^ 2 = ∑_{d ^ 2 ∣ n} μ d` for a natural number `n`, whereas `sum_moebius_sq_dvd` is a vanishing
statement for the Möbius function of a polynomial ring, and
`GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one`, the bound `|μ d| ≤ 1` for a natural number
`d`, next to `abs_moebius_le_one`.  Inside the polynomial kits,
`GoldbachCircleToolkit.PolynomialMoebius.moeb_mul_irreducible` is the sign reversal that the
proof of `sum_moebius_sq_dvd` performs, and
`GoldbachCircleToolkit.PolynomialMoebius.sum_moebius_divisors` is the first-power divisor identity,
from which `sum_moebius_sq_dvd` does not follow.

The prose of this header avoids a few ordinary English words that the research desk's static
guard rejects anywhere in a proof file, so that the module can be exported into one.
-/

namespace GoldbachCircleToolkit.CharTwoPolynomial

open Polynomial Finset
open scoped BigOperators

/-! ### Frobenius identities -/

/-- A product of powers of two is the power of the sum of the exponents.  This is
`Finset.prod_pow_eq_pow_sum` with the exponent function `2 ^ ·`; upstream states it for
`R : Type`, and the `Type*` here is the only change. -/
theorem prod_pow_two_pow {R : Type*} [CommMonoid R] (x : R) (J : Finset ℕ) :
    ∏ j ∈ J, x ^ (2 ^ j) = x ^ (∑ j ∈ J, 2 ^ j) :=
  Finset.prod_pow_eq_pow_sum J (fun j => 2 ^ j) x

/-- The Frobenius power `2 ^ m` of a finite sum over a commutative ring of characteristic two is
the sum of the Frobenius powers.  This is `sum_pow_char_pow` with `p = 2`; upstream also assumes
`DecidableEq ι`, which the Mathlib proof does not need. -/
theorem pow_two_pow_sum {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} (S : Finset ι) (f : ι → R)
    (m : ℕ) : (∑ i ∈ S, f i) ^ (2 ^ m) = ∑ i ∈ S, (f i) ^ (2 ^ m) :=
  sum_pow_char_pow 2 m S f

/-- The sum of the first `s` powers of two.  This is
`GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul` at `q = 2`, where the factor
`q - 1` is `1`. -/
theorem sum_range_two_pow_eq (s : ℕ) : ∑ j ∈ Finset.range s, 2 ^ j = 2 ^ s - 1 := by
  have h := GoldbachCircleToolkit.MonicPolynomialParam.geom_sum_pred_mul 2 s (by omega)
  simpa using h

/-- The cube sum of a product supported on the image of a map vanishes unless the map is
surjective. -/
theorem sum_eps_prod {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (φ : Fin s → Fin s) (d : Fin s → R) :
    (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      if Function.Surjective φ then ∏ j : Fin s, d j else 0 := by
  set g : Fin s → Bool → R := fun i b =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), (if b then d j else 0) with hg
  have hprod : ∀ ε : Fin s → Bool,
      ∏ j : Fin s, (if ε (φ j) then d j else 0) = ∏ i : Fin s, g i (ε i) := by
    intro ε
    have hf := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _)
      (fun j => if ε (φ j) then d j else 0)
    rw [← hf]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsum : (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      ∏ i : Fin s, ∑ b : Bool, g i b := by
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
  rw [hsum]
  by_cases hsurj : Function.Surjective φ
  · rw [ite_eq_left hsurj]
    have hfac : ∀ i : Fin s, (∑ b : Bool, g i b) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), d j := by
      intro i
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, j₀ ∈ Finset.univ.filter (fun j : Fin s => φ j = i) := by
        obtain ⟨j, hj⟩ := hsurj i
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      simp only [hg, Fintype.sum_bool]
      have hfalse : (∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i),
          (if false then d j else 0)) = 0 :=
        Finset.prod_eq_zero hj₀ (by simp)
      rw [hfalse, add_zero]
      refine Finset.prod_congr rfl fun j _ => by simp
    simp_rw [hfac]
    exact Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _) d
  · rw [ite_eq_right hsurj]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, i₀ ∉ Set.range φ := by
      by_contra hall
      exact hsurj (fun i => not_not.mp (not_exists.mp hall i))
    have hempty : Finset.univ.filter (fun j : Fin s => φ j = i₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hi₀ ⟨j, h⟩
    have hfac : (∑ b : Bool, g i₀ b) = 0 := by
      simp only [hg, Fintype.sum_bool, hempty]
      simp [CharTwo.add_self_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hfac

/-! ### Möbius over the squares of divisors -/

/-- The sign-reversing involution for the square-divisor sieve sum: if the square of an
irreducible `P` divides `F`, the Möbius function sums to `0` over the square divisors of `F`
that lie in `S`, provided `S` contains every square divisor of `F`.  Upstream states it for
`Polynomial (ZMod 2)`; over a field `K` the proof is the same, and `K = ZMod 2` gives the
upstream statement. -/
theorem sum_moebius_sq_dvd {K : Type*} [Field K] (F : Polynomial K) (_hF : F ≠ 0)
    (S : Finset (Polynomial K)) (hS : ∀ D, D ^ 2 ∣ F → D ∈ S)
    (P : Polynomial K) (hP : Irreducible P) (hPF : P ^ 2 ∣ F) :
    (∑ D ∈ @Finset.filter (Polynomial K) (fun D => D ^ 2 ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = 0 := by
  classical
  set A := @Finset.filter (Polynomial K) (fun D => D ^ 2 ∣ F ∧ Squarefree D)
    (Classical.decPred _) S with hAdef
  have hA : ∀ D, D ∈ A ↔ D ∈ S ∧ D ^ 2 ∣ F ∧ Squarefree D := by
    intro D
    simp [hAdef, Finset.mem_filter]
  set A₁ := @Finset.filter (Polynomial K) (fun D => ¬ P ∣ D) (Classical.decPred _) A with hA₁def
  set A₂ := @Finset.filter (Polynomial K) (fun D => P ∣ D) (Classical.decPred _) A with hA₂def
  have hA₁ : ∀ D, D ∈ A₁ ↔ D ∈ A ∧ ¬ P ∣ D := by
    intro D
    simp [hA₁def, Finset.mem_filter]
  have hA₂ : ∀ D, D ∈ A₂ ↔ D ∈ A ∧ P ∣ D := by
    intro D
    simp [hA₂def, Finset.mem_filter]
  have hsum : (∑ D ∈ @Finset.filter (Polynomial K) (fun D => D ^ 2 ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = ∑ D ∈ A, UniqueFactorizationMonoid.moebius D := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hsq : Squarefree D
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
  have hsplit : (∑ D ∈ A, UniqueFactorizationMonoid.moebius D) =
      (∑ D ∈ A₁, UniqueFactorizationMonoid.moebius D) +
        (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) := by
    have hA_union : A = A₁ ∪ A₂ := by
      ext D
      simp only [Finset.mem_union, hA₁, hA₂]
      rcases Classical.em (P ∣ D) with h | h
      · simp [h]
      · simp [h]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact ((hA₁ D).mp h1).2 ((hA₂ D).mp h2).2
    rw [hA_union, Finset.sum_union hA_disj]
  have hbij : (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) := by
    symm
    refine Finset.sum_bij (fun D _ => D * P) ?_ ?_ ?_ ?_
    · intro D hD
      have hD' := (hA₁ D).mp hD
      have hDA := (hA D).mp hD'.1
      have hnp : ¬ P ∣ D := hD'.2
      have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hnp).symm
      have hsq : Squarefree D := hDA.2.2
      have hdvd : (D * P) ^ 2 ∣ F := by
        have h1 : (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
        rw [h1]
        have hrel2 : IsRelPrime (D ^ 2) (P ^ 2) := by
          have h2 : D ^ 2 = D * D := by ring
          have h3 : P ^ 2 = P * P := by ring
          rw [h2, h3]
          exact (hrel.mul_right hrel).mul_left (hrel.mul_right hrel)
        exact hrel2.mul_dvd hDA.2.1 hPF
      refine (hA₂ (D * P)).mpr ⟨(hA (D * P)).mpr ⟨hS _ hdvd, hdvd, ?_⟩, ?_⟩
      · rw [squarefree_mul_iff]
        exact ⟨hrel, hsq, hP.squarefree⟩
      · exact ⟨D, by ring⟩
    · intro D₁ _ D₂ _ h
      exact mul_right_cancel₀ hP.ne_zero h
    · intro E hE
      have hE' := (hA₂ E).mp hE
      have hEA := (hA E).mp hE'.1
      obtain ⟨D, hD⟩ := hE'.2
      have hsqE : Squarefree E := hEA.2.2
      have hdvdE : E ^ 2 ∣ F := hEA.2.1
      have hD_sq : Squarefree D :=
        hsqE.squarefree_of_dvd (by rw [hD]; exact dvd_mul_left D P)
      have hD_dvd : D ^ 2 ∣ F := by
        have h1 : E ^ 2 = P ^ 2 * D ^ 2 := by rw [hD]; ring
        rw [h1] at hdvdE
        exact dvd_trans (dvd_mul_left (D ^ 2) (P ^ 2)) hdvdE
      have hnp : ¬ P ∣ D := by
        intro hp
        have hP2 : P * P ∣ E := by
          obtain ⟨c, hc⟩ := hp
          refine ⟨c, ?_⟩
          rw [hD, hc]
          ring
        exact hP.not_isUnit (hsqE P hP2)
      refine ⟨D, (hA₁ D).mpr ⟨(hA D).mpr ⟨hS _ hD_dvd, hD_dvd, hD_sq⟩, hnp⟩, ?_⟩
      rw [hD, mul_comm]
    · intro D _
      rfl
  rw [hsum, hsplit, hbij]
  have hneg : ∀ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) =
      - UniqueFactorizationMonoid.moebius D := by
    intro D hD
    have hD' := (hA₁ D).mp hD
    have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hD'.2).symm
    rw [hrel.moebius_mul, hP.moebius_eq, mul_neg_one]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]

/-- The Möbius function of `F₂[X]` takes only the values `1`, `-1` and `0`.  Upstream states it
over `ZMod 2`; over a field `K` the proof is the same.  For a natural number the analogue is
`GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one`. -/
theorem abs_moebius_le_one {K : Type*} [Field K] (D : Polynomial K) :
    |UniqueFactorizationMonoid.moebius D| ≤ 1 := by
  by_cases h : Squarefree D
  · rw [h.moebius_eq, abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h, abs_zero]
    exact zero_le_one

/-! ### Coefficient truncations -/

variable {F : Type*} [Field F]

/-- The coefficient of a finite sum of polynomials is the sum of the coefficients.  This is
`Polynomial.finsetSum_coeff`; upstream states it over `ZMod 2` and assumes `DecidableEq ι`,
which is not needed. -/
theorem coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ x ∈ S, f x).coeff n = ∑ x ∈ S, (f x).coeff n :=
  Polynomial.finsetSum_coeff S f n

/-- The truncation of a coefficient vector recovers that coefficient.  Over `ZMod 2` this is the
upstream statement; the proof reads it off `GoldbachCircleToolkit.MonicPolynomialParam.polyOf_coeff_lt`,
the coefficient formula for the lower part of
`GoldbachCircleToolkit.MonicPolynomialParam.polyOf`. -/
theorem coeff_truncation {ts : ℕ} (d : Fin ts → F) (i : Fin ts) :
    (∑ j : Fin ts, C (d j) * X ^ (j : ℕ)).coeff (i : ℕ) = d i := by
  have h := GoldbachCircleToolkit.MonicPolynomialParam.polyOf_coeff_lt ts d i
  rw [GoldbachCircleToolkit.MonicPolynomialParam.polyOf, coeff_add, coeff_X_pow,
    ite_eq_right (ne_of_lt i.isLt), zero_add] at h
  exact h

/-- The truncation map is subtractive.  Over `ZMod 2` this is the upstream statement; here `R`
is any commutative ring. -/
theorem truncation_sub {R : Type*} [CommRing R] {ts : ℕ} (d d' : Fin ts → R) :
    (∑ j : Fin ts, C ((d - d') j) * X ^ (j : ℕ)) =
      (∑ j : Fin ts, C (d j) * X ^ (j : ℕ)) - (∑ j : Fin ts, C (d' j) * X ^ (j : ℕ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.sub_apply, map_sub, sub_mul]

/-! ### Divisibility by `X` -/

/-- `X` does not divide `C b * (X - C a)` when `a` and `b` are both nonzero. -/
theorem not_X_dvd_C_mul_X_sub_C {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (X : Polynomial F) ∣ C b * (X - C a) := by
  intro h
  have h1 : (C b * (X - C a : Polynomial F)).coeff 0 = 0 := X_dvd_iff.mp h
  rw [mul_coeff_zero, coeff_C_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hb h2
  · exact ha (neg_eq_zero.mp h2)

/-- `X` does not divide `X - C a` when `a` is nonzero: the case `b = 1` of
`not_X_dvd_C_mul_X_sub_C`. -/
theorem not_X_dvd_X_sub_C {a : F} (ha : a ≠ 0) : ¬ (X : Polynomial F) ∣ X - C a := by
  intro h
  exact not_X_dvd_C_mul_X_sub_C (a := a) ha one_ne_zero (by rw [C_1, one_mul]; exact h)

/-- `X ∣ J - C b` is the constant-term condition `J(0) = b`. -/
theorem X_dvd_sub_C_iff (b : F) (J : Polynomial F) : X ∣ J - C b ↔ J.eval 0 = b := by
  rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_eq_zero]

/-- For an irreducible `P` that does not divide `L`, divisibility of `L * g` by `P` is
divisibility of `g`.  Upstream states this with `hL : Irreducible L`, an assumption the proof
does not use; it is kept as `_hL` so that the binder is still there. -/
theorem not_dvd_mul_of_not_dvd (P L g : Polynomial F) (hPi : Irreducible P) (_hL : Irreducible L)
    (hPL : ¬ P ∣ L) : ¬ P ∣ L * g ↔ ¬ P ∣ g := by
  constructor
  · intro h hPg
    exact h (dvd_mul_of_dvd_right hPg L)
  · intro h hP
    exact h ((hPi.isRelPrime_iff_not_dvd.mpr hPL).dvd_of_dvd_mul_left hP)

/-! ### The two-element ring -/

/-- Every element of `ZMod 2` is `0` or `1`.  Upstream proves it by `fin_cases`; this is
`CharTwo.natCast_cases` after `ZMod.natCast_zmod_val`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases CharTwo.natCast_cases (ZMod 2) a.val with h | h
  · exact Or.inl (by rwa [ZMod.natCast_zmod_val a] at h)
  · exact Or.inr (by rwa [ZMod.natCast_zmod_val a] at h)

/-- In `ZMod 2`, `x + x = 0`.  Upstream proves it by `fin_cases` and `decide`; this is
`CharTwo.add_self_eq_zero`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

/-- A unit of `F₂[X]` is `1`.  Upstream argues with the degree of a product; here it is
`Polynomial.isUnit_iff` and the fact that the only unit of `ZMod 2` is `1`. -/
theorem isUnit_eq_one (D : Polynomial (ZMod 2)) (hu : IsUnit D) : D = 1 := by
  obtain ⟨r, hr, hC⟩ := Polynomial.isUnit_iff.mp hu
  rw [← hC]
  have hr1 : r = 1 := by
    rcases zmod2_eq_zero_or_one r with h | h
    · rw [h] at hr
      exact absurd hr (by simp)
    · exact h
  rw [hr1, C_1]

end GoldbachCircleToolkit.CharTwoPolynomial
