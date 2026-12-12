/-
Sum of the primitive `n`-th roots of unity.

For a natural number `n`, the sum of the primitive `n`-th roots of unity is the Möbius
value `μ n`:

  ∑ z ∈ primitiveRoots n ℂ, z = (ArithmeticFunction.moebius n : ℂ)

This is the `c_n(1) = μ(n)` Ramanujan-sum identity in root-of-unity form.  Mathlib records the
cardinality of the finset (`Complex.card_primitiveRoots`) and the single-root geometric sum
(`IsPrimitiveRoot.geom_sum_eq_zero`), but has no statement about the sum over the whole finset
`primitiveRoots n R`; the cardinality statement is not a sum and does not imply this one.

The proof stratifies the `n`-th roots of unity by exact order.  By
`IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots`, the finset `nthRootsFinset n 1`
is the disjoint union of `primitiveRoots d R` over `d ∣ n`.  Hence, writing `S n` for the
sum of the primitive roots and `T n` for the sum of all `n`-th roots,
`∑_{d ∣ n} S d = T n`.  Möbius inversion
(`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`) turns this into
`S n = ∑_{d ∣ n} μ d * T (n / d)`.  Finally `T d = 1` for `d = 1` and `T d = 0` for
`d > 1` (a geometric sum over a primitive `d`-th root), so only the term `d = n`
survives and `S n = μ n`.

Main results:

* `sum_primitiveRoots_eq_moebius_of_isPrimitiveRoot` : the identity in any integral domain
  that contains a primitive `n`-th root of unity;
* `sum_primitiveRoots_eq_moebius` : the complex case.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/
import Mathlib

noncomputable section

open Finset Polynomial
open scoped BigOperators

namespace GoldbachCircleToolkit.PrimitiveRootsSum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The sum of all `n`-th roots of unity in an integral domain. -/
private def nthRootSum (n : ℕ) : R :=
  ∑ z ∈ Polynomial.nthRootsFinset n (1 : R), z

/-- The sum of all `1`-st roots of unity is `1`. -/
private lemma nthRootSum_one : nthRootSum (R := R) 1 = 1 := by
  classical
  rw [nthRootSum]
  have h : Polynomial.nthRootsFinset 1 (1 : R) = {1} := by
    ext x
    rw [Polynomial.mem_nthRootsFinset (by norm_num : (0 : ℕ) < 1)]
    simp
  rw [h, Finset.sum_singleton]

/-- If `1 < m` and `R` contains a primitive `m`-th root of unity, the sum of all `m`-th
roots of unity in `R` is zero. -/
private lemma nthRootSum_eq_zero {m : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ m) (hm : 1 < m) :
    nthRootSum (R := R) m = 0 := by
  classical
  rw [nthRootSum]
  have : NeZero m := ⟨by omega⟩
  have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, ζ ^ a = ζ ^ b → a = b := by
    intro a ha b hb hab
    exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have himg : Polynomial.nthRootsFinset m (1 : R) = (Finset.range m).image (fun i => ζ ^ i) := by
    ext x
    rw [Polynomial.mem_nthRootsFinset (by omega : 0 < m), Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [← pow_mul, mul_comm i m, pow_mul, hζ.pow_eq_one, one_pow]
  rw [himg, Finset.sum_image hinj]
  exact hζ.geom_sum_eq_zero hm

/-- The `n`-th roots of unity, stratified by exact order, add up to the sum of all `n`-th
roots of unity. -/
private lemma sum_divisors_primitiveRoots (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ z ∈ primitiveRoots d R, z) = nthRootSum (R := R) n := by
  classical
  have hdisj : (↑n.divisors : Set ℕ).PairwiseDisjoint (fun i => primitiveRoots i R) := by
    intro i _ j _ hne
    exact IsPrimitiveRoot.disjoint hne
  rw [nthRootSum, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    Finset.sum_biUnion hdisj]

/-- **Sum of primitive roots of unity in a domain containing a primitive `n`-th root.**
The sum of the primitive `n`-th roots of unity in an integral domain is the Möbius value
`μ n`. -/
theorem sum_primitiveRoots_eq_moebius_of_isPrimitiveRoot {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ z ∈ primitiveRoots n R, z) = (ArithmeticFunction.moebius n : R) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  have hST : ∀ m > 0, (∑ d ∈ m.divisors, ∑ z ∈ primitiveRoots d R, z) = nthRootSum (R := R) m :=
    fun m _ => sum_divisors_primitiveRoots m
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => ∑ z ∈ primitiveRoots d R, z)
    (g := nthRootSum (R := R))).mp hST n hn
  have hsingle : (∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : R) * nthRootSum (R := R) (n / d))
      = (ArithmeticFunction.moebius n : R) := by
    calc
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : R) * nthRootSum (R := R) (n / d))
          = (ArithmeticFunction.moebius n : R) * nthRootSum (R := R) (n / n) :=
            Finset.sum_eq_single n (fun d hd hdn => by
              have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
              have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
              have hndvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
              have hpos : 0 < n / d := Nat.pos_of_dvd_of_pos hndvd hn
              have hne : n / d ≠ 1 := by
                intro h
                apply hdn
                have h1 : n / d * d = n := Nat.div_mul_cancel hdvd
                rw [h, one_mul] at h1
                exact h1
              have hgt : 1 < n / d := by omega
              have hprim : IsPrimitiveRoot (ζ ^ d) (n / d) :=
                hζ.pow_of_dvd (p := d) hdpos.ne' hdvd
              rw [nthRootSum_eq_zero hprim hgt, mul_zero])
            (fun hmem => by
              exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩) hmem)
      _ = (ArithmeticFunction.moebius n : R) := by
            rw [Nat.div_self hn, nthRootSum_one, mul_one]
  rw [← key, Nat.sum_divisorsAntidiagonal
    (fun a b => (ArithmeticFunction.moebius a : R) * nthRootSum (R := R) b)]
  exact hsingle

/-- **Sum of the primitive `n`-th roots of unity is `μ n`.** -/
theorem sum_primitiveRoots_eq_moebius (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · exact sum_primitiveRoots_eq_moebius_of_isPrimitiveRoot
      (Complex.isPrimitiveRoot_exp n hn.ne')

end GoldbachCircleToolkit.PrimitiveRootsSum
