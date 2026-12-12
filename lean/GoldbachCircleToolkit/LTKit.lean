/-
Lifting-the-exponent (LTE) for odd primes, on the `padicValNat` interface.

Mathlib proves the two classical forms of LTE for `multiplicity`
(`Nat.multiplicity_pow_sub_pow` and `Nat.multiplicity_pow_add_pow`, both for an odd
prime `p`).  This module re-exposes them on the `padicValNat` interface used across the
toolkit, adds the `y = 1` specialisation and the coprime-parameter form, and records
two `padicValNat` bookkeeping lemmas.  It then derives three applications that are not
restatements of the Mathlib inputs:

* `padicValNat_pow_mul_pow_sub_pow`: iterating the subtractive form gives the
  valuation of `a ^ (k * n) - b ^ (k * n)` when `p ∣ a - b` and `p ∤ a * b`;
* `padicValNat_geom_sum_prime`: `v_p (1 + a + ⋯ + a ^ (p - 1)) = 1` when `a ≡ 1
  (mod p)` and `p ∤ a`, i.e. the valuation of the `p`-th cyclotomic polynomial `Φ_p`
  at `a`;
* `padicValNat_sigma_prime_pow_of_dvd_sub_one`: `v_p (σ(q ^ e)) = v_p (e + 1)` for a
  prime `q` with `p ∣ q - 1` and `p ∤ q`, the geometric-sum application used for the
  divisor sum `σ(q ^ e) = (q ^ (e + 1) - 1) / (q - 1)`.

Attribution: independent formalisation layering on Mathlib's
`Nat.multiplicity_pow_sub_pow` / `Nat.multiplicity_pow_add_pow`; the mathematical
statements are the standard LTE lemmas (cf. the odd-perfect workspace's use of
`RedBPadicThree`).  See `docs/attribution.d/LTKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.LTKit

/-! ### The two classical forms, on `padicValNat` -/

/-- Lifting-the-exponent, subtractive form: for an odd prime `p`, natural numbers
`b < a` with `p ∣ a - b` and `p ∤ a`, and `n ≠ 0`,
`v_p (a ^ n - b ^ n) = v_p (a - b) + v_p n`.
This is `Nat.multiplicity_pow_sub_pow` rewritten through `Nat.padicValNat_def`. -/
lemma padicValNat_pow_sub_pow {p a b n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hba : b < a) (hpab : p ∣ a - b) (hpa : ¬ p ∣ a) (hn : n ≠ 0) :
    padicValNat p (a ^ n - b ^ n) = padicValNat p (a - b) + padicValNat p n := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_pow_sub_pow (hp := ⟨hp⟩) hp_odd hba hpab hpa hn

/-- Lifting-the-exponent, additive form: for an odd prime `p`, natural numbers `a, b`
with `p ∣ a + b` and `p ∤ a`, and odd `n`,
`v_p (a ^ n + b ^ n) = v_p (a + b) + v_p n`.
This is `Nat.multiplicity_pow_add_pow` rewritten through `Nat.padicValNat_def`. -/
lemma padicValNat_pow_add_pow {p a b n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpab : p ∣ a + b) (hpa : ¬ p ∣ a) (hn : Odd n) :
    padicValNat p (a ^ n + b ^ n) = padicValNat p (a + b) + padicValNat p n := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_pow_add_pow (hp := ⟨hp⟩) hp_odd hpab hpa hn

/-! ### Specialisations and bookkeeping -/

/-- The `y = 1` specialisation of `padicValNat_pow_sub_pow`:
`v_p (a ^ n - 1) = v_p (a - 1) + v_p n` whenever `1 < a`, `p ∣ a - 1`, `p ∤ a` and
`n ≠ 0`. -/
lemma padicValNat_pow_sub_one {p a n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (h1a : 1 < a) (hp1 : p ∣ a - 1) (hpa : ¬ p ∣ a) (hn : n ≠ 0) :
    padicValNat p (a ^ n - 1) = padicValNat p (a - 1) + padicValNat p n := by
  simpa using padicValNat_pow_sub_pow (p := p) (b := 1) hp hp_odd h1a hp1 hpa hn

/-- A parameter form of `padicValNat_pow_sub_pow`: the hypothesis `p ∤ a` is replaced
by `p.Coprime (a * b)`, which implies it whenever `p` is prime. -/
lemma padicValNat_pow_sub_pow_of_coprime {p a b n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpab : p.Coprime (a * b)) (hba : b < a) (hdiv : p ∣ a - b) (hn : n ≠ 0) :
    padicValNat p (a ^ n - b ^ n) = padicValNat p (a - b) + padicValNat p n := by
  refine padicValNat_pow_sub_pow hp hp_odd hba hdiv ?_ hn
  intro hpa
  have h2 : p ∣ 1 := hpab.dvd_of_dvd_mul_left (by simpa using dvd_mul_of_dvd_left hpa b)
  exact hp.not_dvd_one h2

/-- Additivity of `padicValNat` over a product: for a prime `p` and nonzero `a, b`,
`v_p (a * b) = v_p a + v_p b`.  This is `Nat.multiplicity_mul` on the `padicValNat`
interface. -/
lemma padicValNat_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul (hp := ⟨hp⟩) ha hb

/-- `p ^ k` divides `n ≠ 0` if and only if `k ≤ v_p n` (for `p ≠ 1`).  This is
`Nat.pow_dvd_iff_le_multiplicity` on the `padicValNat` interface. -/
lemma padicValNat_dvd_iff_le {p n k : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp hn

/-- Division by a divisor subtracts valuations: for a prime `p` and `b ∣ a`,
`v_p (a / b) = v_p a - v_p b`.  This is `Nat.multiplicity_div_of_dvd` on the
`padicValNat` interface. -/
lemma padicValNat_div_of_dvd {p a b : ℕ} (hp : p.Prime) (h : b ∣ a) :
    padicValNat p (a / b) = padicValNat p a - padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_div_of_dvd (hp := ⟨hp⟩) h

/-! ### Applications -/

/-- Iterated lifting-the-exponent.  For an odd prime `p`, coprime `a, b` with `b < a`
and `p ∣ a - b`, and exponents `k, n ≠ 0`,
`v_p (a ^ (k * n) - b ^ (k * n)) = v_p (a - b) + v_p k + v_p n`.

This is not a restatement of `padicValNat_pow_sub_pow`: apply the subtractive form
first to the `k`-th powers, then again to their `n`-th powers. -/
lemma padicValNat_pow_mul_pow_sub_pow {p a b k n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpab : p.Coprime (a * b)) (hba : b < a) (hdiv : p ∣ a - b) (hk : k ≠ 0)
    (hn : n ≠ 0) :
    padicValNat p (a ^ (k * n) - b ^ (k * n)) =
      padicValNat p (a - b) + padicValNat p k + padicValNat p n := by
  have hpa : ¬ p ∣ a := by
    intro h
    exact hp.not_dvd_one
      (hpab.dvd_of_dvd_mul_left (by simpa using dvd_mul_of_dvd_left h b))
  have hkval := padicValNat_pow_sub_pow hp hp_odd hba hdiv hpa hk
  have hlt : b ^ k < a ^ k := Nat.pow_lt_pow_left hba hk
  have hdvd : p ∣ a ^ k - b ^ k := dvd_trans hdiv (Nat.sub_dvd_pow_sub_pow a b k)
  have hpka : ¬ p ∣ a ^ k := fun h => hpa (hp.dvd_of_dvd_pow h)
  have hnval := padicValNat_pow_sub_pow (a := a ^ k) (b := b ^ k) (n := n) hp hp_odd
    hlt hdvd hpka hn
  rw [← pow_mul, ← pow_mul] at hnval
  rw [hnval, hkval]

/-- The `p`-th cyclotomic polynomial at `a`.  For an odd prime `p` and `a > 1` with
`p ∣ a - 1` and `p ∤ a`,
`v_p (1 + a + ⋯ + a ^ (p - 1)) = 1`.

Indeed `(1 + a + ⋯ + a ^ (p - 1)) * (a - 1) = a ^ p - 1`, and the `y = 1` form of
LTE gives `v_p (a ^ p - 1) = v_p (a - 1) + v_p p = v_p (a - 1) + 1`. -/
lemma padicValNat_geom_sum_prime {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (h1a : 1 < a) (hp1 : p ∣ a - 1) (hpa : ¬ p ∣ a) :
    padicValNat p (∑ i ∈ Finset.range p, a ^ i) = 1 := by
  have hgeom : ∑ i ∈ Finset.range p, a ^ i = (a ^ p - 1) / (a - 1) :=
    Nat.geomSum_eq (m := a) (by omega) p
  have hdvd : a - 1 ∣ a ^ p - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow a 1 p
  have hval : padicValNat p (a ^ p - 1) = padicValNat p (a - 1) + 1 := by
    have h := padicValNat_pow_sub_one hp hp_odd h1a hp1 hpa hp.ne_zero
    rwa [show padicValNat p p = 1 by
      rw [Nat.padicValNat_def]
      exact Nat.Prime.multiplicity_self (hp := ⟨hp⟩)] at h
  rw [hgeom, Nat.padicValNat_def, Nat.multiplicity_div_of_dvd (hp := ⟨hp⟩) hdvd,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def, hval]
  omega

/-- The divisor-sum application.  For a prime `q`, an odd prime `p` with `p ∣ q - 1`
and `p ∤ q`, and any exponent `e`,
`v_p (σ(q ^ e)) = v_p (e + 1)`.

Since `σ(q ^ e) = (q ^ (e + 1) - 1) / (q - 1)`, dividing by `q - 1` (whose valuation
is `v_p (q - 1)`) cancels the `v_p (q - 1)` produced by the `y = 1` form of LTE. -/
lemma padicValNat_sigma_prime_pow_of_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hpq : p ∣ q - 1) (hnot : ¬ p ∣ q) (e : ℕ) :
    padicValNat p (∑ d ∈ (q ^ e).divisors, d) = padicValNat p (e + 1) := by
  have h1q : 1 < q := by have := hq.two_le; omega
  have hgeom : ∑ d ∈ (q ^ e).divisors, d = (q ^ (e + 1) - 1) / (q - 1) := by
    rw [Nat.divisors_prime_pow hq]
    simp
    exact Nat.geomSum_eq (m := q) (by omega) (e + 1)
  have hdvd : q - 1 ∣ q ^ (e + 1) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 (e + 1)
  have hval : padicValNat p (q ^ (e + 1) - 1) =
      padicValNat p (q - 1) + padicValNat p (e + 1) :=
    padicValNat_pow_sub_one hp hp_odd h1q hpq hnot (by omega)
  rw [hgeom, padicValNat_div_of_dvd hp hdvd, hval]
  omega

end GoldbachCircleToolkit.LTKit
