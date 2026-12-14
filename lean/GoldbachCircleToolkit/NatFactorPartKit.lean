/-
Positive-integer factorization toolkit (pure Mathlib).

This module collects two kinds of general `ℕ` facts that are useful when factoring a positive
integer into a chosen prime part and a coprime remainder, and when comparing monomials over an
ordered base:

* `coprime_div_pow_factorization`: after dividing `x ≠ 0` by the full `p`-part `p ^ v_p(x)`,
  the remainder is coprime to `p`;
* `prime_factor_part_decomp`: for distinct primes `p`, `q`, the `{p, q}`-part
  `p ^ v_p(x) · q ^ v_q(x)` divides `x` and the cofactor is coprime to both `p` and `q`;
* `monomial_compare`: for an ordered base `1 ≤ a ≤ b ≤ c`, a monomial `a^p₁ b^q₁ c^r₁` is
  bounded by `a^p₂ b^q₂ c^r₂` under the three exponent-sum inequalities
  `r₁ ≤ r₂`, `q₁ + r₁ ≤ q₂ + r₂`, `p₁ + q₁ + r₁ ≤ p₂ + q₂ + r₂`;
* `odd_prime_ge_three`, `odd_lt_add_two`, `sq_add_self_add_one_lt_sq`,
  `lt_two_and_sum_gt_one`, `odd_eq_three`: small parity / arithmetic lemmas.

Nothing here imports any `GoldbachCircleToolkit.*` module; the statements are all general facts
about natural numbers and assume no odd-perfect-number hypothesis.

Mathematical source: elementary `p`-adic-factorization and ordered-monomial arithmetic.

Attribution: the Lean statements and proofs are adapted (not an independent rewrite) from the
workspace-local platform module `Conjectures.OddPerfect.RedBEulerTopThreeProduct`
(Apache-2.0, `goldbach-proofs`; see the repository `LICENSE`), whose auxiliary cluster already
states these eight lemmas as general `ℕ` facts.  The platform-specific context and vocabulary
have been removed; only the general statements are retained.  No third-party source is copied
wholesale; full attribution lives in `docs/attribution.d/NatFactorPartKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.NatFactorPartKit

/-- For a prime `p` and a nonzero `x`, the cofactor `x / p ^ v_p(x)` obtained by removing the
full `p`-part of `x` is coprime to `p`. -/
lemma coprime_div_pow_factorization {x p : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    Nat.Coprime (x / p ^ x.factorization p) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hpow : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have hmul : p ^ (x.factorization p + 1) ∣ x := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc x = p ^ x.factorization p * (x / p ^ x.factorization p) := (Nat.mul_div_cancel' hpow).symm
      _ = p ^ x.factorization p * (p * k) := by rw [hk]
      _ = p ^ (x.factorization p + 1) * k := by rw [pow_succ]; ring
  have hle := (hp.pow_dvd_iff_le_factorization hx).1 hmul
  omega

/-- For distinct primes `p`, `q` and a nonzero `x`, writing `ep = v_p(x)`, `eq = v_q(x)` and
`mx = x / (p ^ ep * q ^ eq)` yields the decomposition `mx * (p ^ ep * q ^ eq) = x` with `mx`
coprime to both `p` and `q`. -/
lemma prime_factor_part_decomp {x p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : x ≠ 0) :
    let ep := x.factorization p
    let eq := x.factorization q
    let mx := x / (p ^ ep * q ^ eq)
    mx * (p ^ ep * q ^ eq) = x ∧ Nat.Coprime mx p ∧ Nat.Coprime mx q := by
  intro ep eq mx
  have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) :=
    ((Nat.coprime_primes hp hq).2 hpq).pow ep eq
  have hp_dvd : p ^ ep ∣ x := Nat.ordProj_dvd x p
  have hq_dvd : q ^ eq ∣ x := Nat.ordProj_dvd x q
  have hpq_dvd : p ^ ep * q ^ eq ∣ x := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hmul : mx * (p ^ ep * q ^ eq) = x := Nat.div_mul_cancel hpq_dvd
  have hmx_cop_p : Nat.Coprime mx p := by
    have hdiv : mx ∣ x / p ^ ep := by
      refine ⟨q ^ eq, ?_⟩
      have h1 : p ^ ep * (mx * q ^ eq) = p ^ ep * (x / p ^ ep) := by
        rw [Nat.mul_div_cancel' hp_dvd, ← hmul]; ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ep) h1.symm
    exact (coprime_div_pow_factorization hp hx).coprime_dvd_left hdiv
  have hmx_cop_q : Nat.Coprime mx q := by
    have hdiv : mx ∣ x / q ^ eq := by
      refine ⟨p ^ ep, ?_⟩
      have h1 : q ^ eq * (mx * p ^ ep) = q ^ eq * (x / q ^ eq) := by
        rw [Nat.mul_div_cancel' hq_dvd, ← hmul]; ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos eq) h1.symm
    exact (coprime_div_pow_factorization hq hx).coprime_dvd_left hdiv
  exact ⟨hmul, hmx_cop_p, hmx_cop_q⟩

/-- Monomial comparison over an ordered base `1 ≤ a ≤ b ≤ c`: under the three exponent-sum
inequalities `r₁ ≤ r₂`, `q₁ + r₁ ≤ q₂ + r₂`, `p₁ + q₁ + r₁ ≤ p₂ + q₂ + r₂`, one has
`a ^ p₁ * b ^ q₁ * c ^ r₁ ≤ a ^ p₂ * b ^ q₂ * c ^ r₂`. -/
lemma monomial_compare {a b c p1 q1 r1 p2 q2 r2 : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : r1 ≤ r2) (hqr : q1 + r1 ≤ q2 + r2) (hpqr : p1 + q1 + r1 ≤ p2 + q2 + r2) :
    a ^ p1 * b ^ q1 * c ^ r1 ≤ a ^ p2 * b ^ q2 * c ^ r2 := by
  have hb : 1 ≤ b := ha.trans hab
  set dr := r2 - r1
  have hr2 : r2 = r1 + dr := by omega
  set dq := (q2 + dr) - q1
  have hq2dr : q2 + dr = q1 + dq := by omega
  have hp1_le : p1 ≤ p2 + dq := by omega
  have h1 : b ^ dr ≤ c ^ dr := Nat.pow_le_pow_left hbc dr
  have h2 : a ^ dq ≤ b ^ dq := Nat.pow_le_pow_left hab dq
  have h3 : a ^ p1 ≤ a ^ (p2 + dq) := Nat.pow_le_pow_right ha hp1_le
  calc a ^ p1 * b ^ q1 * c ^ r1
      ≤ a ^ (p2 + dq) * b ^ q1 * c ^ r1 := by gcongr
    _ = a ^ p2 * (a ^ dq * b ^ q1) * c ^ r1 := by rw [pow_add]; ring
    _ ≤ a ^ p2 * (b ^ dq * b ^ q1) * c ^ r1 := by gcongr
    _ = a ^ p2 * b ^ (q1 + dq) * c ^ r1 := by rw [pow_add]; ring
    _ = a ^ p2 * b ^ (q2 + dr) * c ^ r1 := by rw [← hq2dr]
    _ = a ^ p2 * b ^ q2 * (b ^ dr * c ^ r1) := by rw [pow_add]; ring
    _ ≤ a ^ p2 * b ^ q2 * (c ^ dr * c ^ r1) := by gcongr
    _ = a ^ p2 * b ^ q2 * c ^ r2 := by rw [hr2, pow_add]; ring

/-- An odd prime is at least `3`. -/
lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  have hne2 : p ≠ 2 := by
    intro h
    subst h
    rcases hodd with ⟨k, hk⟩
    omega
  omega

/-- Two odd naturals with `x < y` differ by at least `2`: `x + 2 ≤ y`. -/
lemma odd_lt_add_two {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x + 2 ≤ y := by
  rcases hx with ⟨k, rfl⟩
  rcases hy with ⟨l, rfl⟩
  omega

/-- For `3 ≤ a` and `a + 2 ≤ b`, one has `a ^ 2 + a + 1 < b ^ 2`. -/
lemma sq_add_self_add_one_lt_sq {a b : ℕ} (ha : 3 ≤ a) (hab : a + 2 ≤ b) :
    a ^ 2 + a + 1 < b ^ 2 := by
  nlinarith

/-- If `¬ x + y ≤ 1`, `¬ 2 ≤ x` and `y ≤ 1`, then both `x` and `y` are `≥ 1` (hence
`x = y = 1`). -/
lemma lt_two_and_sum_gt_one {x y : ℕ} (hgt : ¬ x + y ≤ 1) (hx : ¬ 2 ≤ x) (hy : y ≤ 1) :
    1 ≤ x ∧ 1 ≤ y := by
  omega

/-- An odd natural `a` with `3 ≤ a` and `¬ 5 ≤ a` is `3`. -/
lemma odd_eq_three {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) (ha5 : ¬ 5 ≤ a) : a = 3 := by
  rcases ha with ⟨k, rfl⟩
  omega

end GoldbachCircleToolkit.NatFactorPartKit
