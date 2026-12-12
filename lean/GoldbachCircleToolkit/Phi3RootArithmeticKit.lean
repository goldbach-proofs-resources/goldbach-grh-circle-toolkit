/-
Arithmetic of the third cyclotomic value `Φ₃(p) = p ^ 2 + p + 1` written directly
(no `phi3` definition is introduced here).

For a natural number `p` this module proves the primitive (non-`3`) prime divisor
existence of `p ^ 2 + p + 1`, the exclusion `q ∤ p - 1` for such a prime `q ≠ 3`,
the equal-or-inverse relation between two roots of `X ^ 2 + X + 1` in `ZMod q`, the
agreement of the `q`-adic `factorization` of `p ^ 2 + p + 1` with that of `p ^ 3 - 1`,
the `3`-adic upper bound and exact criterion for `p ^ 2 + p + 1` (never divisible by
`9`, and divisible by `3` exactly when `p % 3 = 1`), and the exponent criterion
`σ(r ^ 2) ∣ σ(r ^ (2 * k)) ↔ 2 * k % 6 = 2` for a prime `r`.

Everything is pure Mathlib; no external axiom is used and no toolkit module is
imported.  Five small arithmetic helpers are kept private to this namespace; four of
them are the direct-writing (`p ^ 2 + p + 1`) versions of identities that
`GoldbachCircleToolkit.SigmaCycleKit` also records via its `phi3` definition, and the
fifth (`sigma_prime_pow`) inlines the same closed form as `PadicThreeKit`.  Full
attribution lives in `docs/attribution.d/Phi3RootArithmeticKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.Phi3RootArithmeticKit

open scoped BigOperators

/-! ## Private arithmetic helpers -/

/-- `p ^ 2 + p + 1` modulo `3` depends only on `p` modulo `3`: if `p = 3 * k + r`,
then `(p ^ 2 + p + 1) % 3 = (r ^ 2 + r + 1) % 3`. -/
private lemma sq_add_self_add_one_mod_three {p k r : ℕ} (hp : p = 3 * k + r) :
    (p ^ 2 + p + 1) % 3 = (r ^ 2 + r + 1) % 3 := by
  have h : (3 * k + r) ^ 2 + (3 * k + r) + 1 = 3 * (3 * k ^ 2 + 2 * k * r + k) + (r ^ 2 + r + 1) := by
    ring
  rw [hp, h, Nat.mul_add_mod]

/-- `(p - 1) * (p + 2) + 3 = p ^ 2 + p + 1` for `1 ≤ p`. -/
private lemma sq_add_self_add_one_eq_sub_mul_add_three {p : ℕ} (hp1 : 1 ≤ p) :
    (p - 1) * (p + 2) + 3 = p ^ 2 + p + 1 := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk]
  ring

/-- `p ^ 3 = (p - 1) * (p ^ 2 + p + 1) + 1` for `1 ≤ p`. -/
private lemma cube_eq_sub_mul_add_one {p : ℕ} (hp1 : 1 ≤ p) :
    p ^ 3 = (p - 1) * (p ^ 2 + p + 1) + 1 := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk]
  ring

/-- `3 ∣ p ^ 2 + p + 1` iff `p ≡ 1 (mod 3)`. -/
private lemma three_dvd_sigma_sq_iff (p : ℕ) :
    3 ∣ p ^ 2 + p + 1 ↔ p % 3 = 1 := by
  have hlt : p % 3 < 3 := Nat.mod_lt p (by decide : 0 < 3)
  have hdec : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  constructor
  · intro h3
    have hmod0 : (p ^ 2 + p + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
    rw [sq_add_self_add_one_mod_three hdec] at hmod0
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · rw [h] at hmod0
      norm_num at hmod0
    · exact h
    · rw [h] at hmod0
      norm_num at hmod0
  · intro hmod1
    refine Nat.dvd_iff_mod_eq_zero.mpr ?_
    rw [sq_add_self_add_one_mod_three hdec, hmod1]
    norm_num

/-- Closed form of the divisor sum of a prime power: `σ(p ^ e) = (p ^ (e + 1) - 1) / (p - 1)`. -/
private lemma sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = (p ^ (e + 1) - 1) / (p - 1) := by
  rw [Nat.divisors_prime_pow hp]
  simp
  exact Nat.geomSum_eq hp.two_le (e + 1)

/-! ## Primitive prime divisors -/

/-- For a prime `p` with `3 ≤ p`, the value `p ^ 2 + p + 1` has a prime divisor `q ≠ 3`. -/
lemma exists_prime_dvd_phi3_ne_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p ^ 2 + p + 1 ∧ q ≠ 3 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp21 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  have hn1 : p ^ 2 + p + 1 ≠ 1 := by omega
  by_cases h3 : 3 ∣ p ^ 2 + p + 1
  · have hpmod : p % 3 = 1 := (three_dvd_sigma_sq_iff p).mp h3
    have hdec : p = 3 * (p / 3) + 1 := by
      have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
      rwa [hpmod] at hdiv
    have hn_eq : p ^ 2 + p + 1 = 3 * (3 * (p / 3) ^ 2 + 3 * (p / 3) + 1) := by
      conv_lhs => rw [hdec]
      ring
    have hpdiv_pos : 0 < p / 3 := Nat.div_pos hp3 (by norm_num : 0 < 3)
    have hpdiv : 1 ≤ p / 3 := by omega
    have hpdiv2 : 1 ≤ (p / 3) ^ 2 := one_le_pow₀ hpdiv
    have hmne1 : 3 * (p / 3) ^ 2 + 3 * (p / 3) + 1 ≠ 1 := by omega
    have hnd3 : ¬ 3 ∣ 3 * (p / 3) ^ 2 + 3 * (p / 3) + 1 := by
      intro h3m
      have h3k : 3 ∣ 3 * ((p / 3) ^ 2 + p / 3) := ⟨(p / 3) ^ 2 + p / 3, rfl⟩
      have hmk : 3 * (p / 3) ^ 2 + 3 * (p / 3) + 1 = 3 * ((p / 3) ^ 2 + p / 3) + 1 := by
        ring
      have h3one : 3 ∣ 1 := (Nat.dvd_add_right h3k).1 (hmk ▸ h3m)
      have : 1 % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3one
      norm_num at this
    obtain ⟨q, hq, hqdm⟩ := Nat.exists_prime_and_dvd hmne1
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_right hqdm 3
    · intro hq3
      subst hq3
      exact hnd3 hqdm
  · obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hn1
    refine ⟨q, hq, hqdvd, ?_⟩
    intro hq3
    subst hq3
    exact h3 hqdvd

/-- A prime `q ≠ 3` dividing `p ^ 2 + p + 1` does not divide `p - 1`. -/
lemma phi3_not_dvd_sub_one {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) (h3 : q ≠ 3) : ¬ q ∣ p - 1 := by
  have hp1 : 1 ≤ p := by
    by_contra hle
    have hp0 : p = 0 := by omega
    rw [hp0] at h
    exact hq.not_dvd_one h
  intro hqp1
  have hprod : q ∣ (p - 1) * (p + 2) := dvd_mul_of_dvd_left hqp1 (p + 2)
  have heq : (p - 1) * (p + 2) + 3 = p ^ 2 + p + 1 := sq_add_self_add_one_eq_sub_mul_add_three hp1
  have hsum : q ∣ (p - 1) * (p + 2) + 3 := by
    rwa [heq]
  have h3dvd : q ∣ 3 := (Nat.dvd_add_right hprod).1 hsum
  have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1 h3dvd
  exact h3 hq3

/-- In `ZMod q`, two roots of `X ^ 2 + X + 1` are equal or inverse to each other. -/
lemma phi3_root_pair_relation {a b q : ℕ} (hq : q.Prime)
    (ha : q ∣ a ^ 2 + a + 1) (hb : q ∣ b ^ 2 + b + 1) :
    (a : ZMod q) = (b : ZMod q) ∨ (a : ZMod q) * (b : ZMod q) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ^ 2 + (a : ZMod q) + 1 = 0 := by
    have h : ((a ^ 2 + a + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (a ^ 2 + a + 1) q).mpr ha
    push_cast at h
    exact h
  have hb0 : (b : ZMod q) ^ 2 + (b : ZMod q) + 1 = 0 := by
    have h : ((b ^ 2 + b + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (b ^ 2 + b + 1) q).mpr hb
    push_cast at h
    exact h
  have hzero : ((a : ZMod q) - (b : ZMod q)) * ((a : ZMod q) + (b : ZMod q) + 1) = 0 := by
    have h1 : ((a : ZMod q) - (b : ZMod q)) * ((a : ZMod q) + (b : ZMod q) + 1)
        = ((a : ZMod q) ^ 2 + (a : ZMod q) + 1) - ((b : ZMod q) ^ 2 + (b : ZMod q) + 1) := by
      ring
    rw [h1, ha0, hb0]
    ring
  rcases mul_eq_zero.mp hzero with hdiff | hsum
  · left
    exact sub_eq_zero.mp hdiff
  · right
    have hab1 : (a : ZMod q) * (b : ZMod q) = 1 := by
      have h : (a : ZMod q) * (b : ZMod q) - 1 =
          ((a : ZMod q) + (b : ZMod q) + 1) * (b : ZMod q) - ((b : ZMod q) ^ 2 + (b : ZMod q) + 1) := by
        ring
      have hz : (a : ZMod q) * (b : ZMod q) - 1 = 0 := by
        rw [h, hsum, hb0]
        ring
      exact sub_eq_zero.mp hz
    exact hab1

/-! ## `factorization` agreement with `p ^ 3 - 1` -/

/-- For a prime `q ≠ 3` dividing `p ^ 2 + p + 1`, the `q`-adic valuation of
`p ^ 2 + p + 1` equals that of `p ^ 3 - 1`. -/
lemma phi3_factorization_eq_cube_sub_one {p q : ℕ} (hq : q.Prime) (h3 : q ≠ 3)
    (h : q ∣ p ^ 2 + p + 1) :
    (p ^ 2 + p + 1).factorization q = (p ^ 3 - 1).factorization q := by
  have hp1 : 1 ≤ p := by
    by_contra hle
    have hp0 : p = 0 := by omega
    rw [hp0] at h
    exact hq.not_dvd_one h
  have hpne1 : p ≠ 1 := by
    intro h1
    rw [h1] at h
    norm_num at h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1 h)
  have hnotdvd : ¬ q ∣ p - 1 := phi3_not_dvd_sub_one hq h h3
  have hfac0 : (p - 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnotdvd
  have hsub_ne0 : p - 1 ≠ 0 := by omega
  have hp21 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  have hn_ne0 : p ^ 2 + p + 1 ≠ 0 := by omega
  have hp31 : 1 ≤ p ^ 3 := one_le_pow₀ hp1
  have hcube : p ^ 3 = (p - 1) * (p ^ 2 + p + 1) + 1 := cube_eq_sub_mul_add_one hp1
  have hp3_eq : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by omega
  have hfac_mul : ((p - 1) * (p ^ 2 + p + 1)).factorization q =
      (p - 1).factorization q + (p ^ 2 + p + 1).factorization q := by
    rw [Nat.factorization_mul hsub_ne0 hn_ne0]
    simp
  calc
    (p ^ 2 + p + 1).factorization q
        = (p - 1).factorization q + (p ^ 2 + p + 1).factorization q := by simp [hfac0]
    _ = ((p - 1) * (p ^ 2 + p + 1)).factorization q := hfac_mul.symm
    _ = (p ^ 3 - 1).factorization q := by rw [hp3_eq]

/-! ## The `3`-adic valuation of `p ^ 2 + p + 1` -/

/-- `p ^ 2 + p + 1` is never divisible by `9`. -/
lemma not_nine_dvd_phi3 (p : ℕ) : ¬ 9 ∣ p ^ 2 + p + 1 := by
  intro h9
  have h3 : 3 ∣ p ^ 2 + p + 1 := dvd_trans (by norm_num : 3 ∣ 9) h9
  have hpmod : p % 3 = 1 := (three_dvd_sigma_sq_iff p).mp h3
  have hdec : p = 3 * (p / 3) + 1 := by
    have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
    rwa [hpmod] at hdiv
  have h9k : 9 ∣ 9 * ((p / 3) ^ 2 + p / 3) := ⟨(p / 3) ^ 2 + p / 3, rfl⟩
  have hsum : p ^ 2 + p + 1 = 9 * ((p / 3) ^ 2 + p / 3) + 3 := by
    conv_lhs => rw [hdec]
    ring
  have h9dvd3 : 9 ∣ 3 := (Nat.dvd_add_right h9k).1 (hsum ▸ h9)
  have : 3 % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h9dvd3
  norm_num at this

/-- The `3`-adic valuation of `p ^ 2 + p + 1` is at most `1`. -/
lemma phi3_factorization_three_le_one (p : ℕ) : (p ^ 2 + p + 1).factorization 3 ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ (p ^ 2 + p + 1).factorization 3 := by omega
  have h9 : 3 ^ 2 ∣ p ^ 2 + p + 1 := by
    exact (Nat.Prime.pow_dvd_iff_le_factorization (p := 3) (k := 2) (n := p ^ 2 + p + 1)
      (by decide : Nat.Prime 3) (Nat.succ_ne_zero (p ^ 2 + p))).2 h2
  have h9' : 9 ∣ p ^ 2 + p + 1 := by
    simpa using h9
  exact not_nine_dvd_phi3 p h9'

/-- The `3`-adic valuation of `p ^ 2 + p + 1` is exactly `1` iff `p ≡ 1 (mod 3)`. -/
lemma phi3_factorization_three_eq_one_iff (p : ℕ) :
    (p ^ 2 + p + 1).factorization 3 = 1 ↔ p % 3 = 1 := by
  constructor
  · intro h1
    have hdvd : 3 ∣ p ^ 2 + p + 1 := by
      exact (Nat.Prime.dvd_iff_one_le_factorization (p := 3) (n := p ^ 2 + p + 1)
        (by decide : Nat.Prime 3) (Nat.succ_ne_zero (p ^ 2 + p))).2
        (by omega : 1 ≤ (p ^ 2 + p + 1).factorization 3)
    exact (three_dvd_sigma_sq_iff p).mp hdvd
  · intro hmod1
    have hdvd : 3 ∣ p ^ 2 + p + 1 := (three_dvd_sigma_sq_iff p).mpr hmod1
    have hge1 : 1 ≤ (p ^ 2 + p + 1).factorization 3 := by
      exact (Nat.Prime.dvd_iff_one_le_factorization (p := 3) (n := p ^ 2 + p + 1)
        (by decide : Nat.Prime 3) (Nat.succ_ne_zero (p ^ 2 + p))).1 hdvd
    have hle1 : (p ^ 2 + p + 1).factorization 3 ≤ 1 := phi3_factorization_three_le_one p
    omega

/-! ## The `σ(r ^ 2) ∣ σ(r ^ (2 * k))` criterion -/

/-- For a prime `r`, `σ(r ^ 2) ∣ σ(r ^ (2 * k))` iff `2 * k % 6 = 2`. -/
lemma sigma_sq_dvd_sigma_pow_two_mul_iff {r k : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ 2).divisors, d) ∣ (∑ d ∈ (r ^ (2 * k)).divisors, d) ↔ 2 * k % 6 = 2 := by
  have hsig2 : ∑ d ∈ (r ^ 2).divisors, d = (r ^ 3 - 1) / (r - 1) :=
    sigma_prime_pow (p := r) (e := 2) hr
  have hsigk : ∑ d ∈ (r ^ (2 * k)).divisors, d = (r ^ (2 * k + 1) - 1) / (r - 1) :=
    sigma_prime_pow (p := r) (e := 2 * k) hr
  rw [hsig2, hsigk]
  have hdvd1 : r - 1 ∣ r ^ 3 - 1 := Nat.sub_one_dvd_pow_sub_one r 3
  have hdvd2 : r - 1 ∣ r ^ (2 * k + 1) - 1 := Nat.sub_one_dvd_pow_sub_one r (2 * k + 1)
  rw [Nat.div_dvd_div_iff_right hdvd1 hdvd2]
  rw [Nat.pow_sub_one_dvd_pow_sub_one_iff hr.one_lt]
  omega

end GoldbachCircleToolkit.Phi3RootArithmeticKit
