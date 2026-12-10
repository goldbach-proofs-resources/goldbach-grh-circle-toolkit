/-
The 3-adic valuation of σ(q^e) in all four residue cases (Fathi Lemma 3.1).

For a prime `q` and `e : ℕ`, the `3`-adic valuation of `σ(q^e) = Σ_{i ≤ e} q^i` is
`0` if `q = 3`, `v₃(e+1)` if `q ≡ 1 (mod 3)`, `0` if `q ≡ 2 (mod 3)` and `e` even, and
`v₃(q+1) + v₃(e+1)` if `q ≡ 2 (mod 3)` and `e` odd.  Each case is a separate lemma
(`padicValNat_three_sigma_three`, `padicValNat_three_sigma_mod_three_one`,
`padicValNat_three_sigma_mod_three_two_even`,
`padicValNat_three_sigma_mod_three_two_odd`); the two nontrivial cases use
lifting-the-exponent (`Nat.multiplicity_pow_sub_pow`).

Attribution: adapted (not an independent rewrite) from the workspace-local
goldbach-proofs module `Conjectures.OddPerfect.RedBPadicThree` (Apache-2.0, see the
repository LICENSE), which is an original Lean formalization of Fathi Lemma 3.1 from
Fathi's Zenodo preprints (records 21794507 / 21776157 / 21970592) and BVZ
arXiv:1908.09420v3.  The two
geometric-sum lemmas `sigma_prime_pow_eq_geom_sum` and `sigma_prime_pow` are inlined
from `Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0).  No third-party source is
copied wholesale; full attribution lives in `docs/attribution.d/PadicThreeKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.PadicThreeKit

open scoped BigOperators

/-- `σ(p^e) = 1 + p + ⋯ + p^e` (the divisor sum of a prime power is a geometric sum;
inlined from `Conjectures.OddPerfect.RedBPhi3Primitive`). -/
lemma sigma_prime_pow_eq_geom_sum {p e : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp]
  simp

/-- Closed form of the divisor sum of a prime power: `σ(p^e) = (p^(e+1) - 1)/(p - 1)`
(inlined from `Conjectures.OddPerfect.RedBPhi3Primitive`). -/
lemma sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = (p ^ (e + 1) - 1) / (p - 1) := by
  rw [sigma_prime_pow_eq_geom_sum hp]
  exact Nat.geomSum_eq hp.two_le (e + 1)

lemma four_pow_mod_three (m : ℕ) : (4 ^ m) % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma two_pow_even_mod_three (m : ℕ) : (2 ^ (2 * m)) % 3 = 1 := by
  rw [show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
  exact four_pow_mod_three m

lemma two_pow_odd_mod_three (m : ℕ) : (2 ^ (2 * m + 1)) % 3 = 2 := by
  rw [show 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) by rw [pow_succ]; ring]
  rw [Nat.mul_mod]
  rw [two_pow_even_mod_three m]

-- q = 3 : σ(3^e) ≡ 1 (mod 3), so v₃ = 0.
lemma padicValNat_three_sigma_three (e : ℕ) :
    padicValNat 3 (∑ d ∈ (3 ^ e).divisors, d) = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd]
  rw [sigma_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  intro h
  have hsum : ∑ i ∈ Finset.range (e + 1), 3 ^ i = 1 + 3 * (∑ i ∈ Finset.range e, 3 ^ i) := by
    rw [Finset.sum_range_succ']
    have hfac : (∑ i ∈ Finset.range e, 3 ^ (i + 1)) = 3 * (∑ i ∈ Finset.range e, 3 ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [pow_succ, Nat.mul_comm]
    rw [hfac]
    simp [pow_zero, add_comm]
  rw [hsum] at h
  have h3 : 3 ∣ 3 * (∑ i ∈ Finset.range e, 3 ^ i) := dvd_mul_right 3 _
  have h1 : 3 ∣ 1 := (Nat.dvd_add_left h3).1 h
  exact (by decide : Nat.Prime 3).not_dvd_one h1

-- q ≡ 1 (mod 3): v₃(σ(q^e)) = v₃(e+1).
lemma padicValNat_three_sigma_mod_three_one {q e : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) :
    padicValNat 3 (∑ d ∈ (q ^ e).divisors, d) = padicValNat 3 (e + 1) := by
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq.two_le
    have hqne3 : q ≠ 3 := by intro h; subst h; norm_num at hmod
    have hqne2 : q ≠ 2 := by intro h; subst h; norm_num at hmod
    omega
  have h3dvd_q1 : 3 ∣ q - 1 := by
    have h : (q - 1) % 3 = 0 := by omega
    exact Nat.dvd_iff_mod_eq_zero.mpr h
  have h3ndvd_q : ¬ 3 ∣ q := by
    intro hd
    have hq_eq3 : q = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).1 hd).symm
    rw [hq_eq3] at hmod
    norm_num at hmod
  have hlt : 1 < q := by omega
  have hne : e + 1 ≠ 0 := by omega
  have hlte := Nat.multiplicity_pow_sub_pow (by decide : Odd 3) hlt h3dvd_q1 h3ndvd_q
    (n := e + 1) hne
  have hdvd_q1 : q - 1 ∣ q ^ (e + 1) - 1 := by
    simpa using (Nat.sub_dvd_pow_sub_pow q 1 (e + 1))
  have hsig_eq : ∑ d ∈ (q ^ e).divisors, d = (q ^ (e + 1) - 1) / (q - 1) :=
    sigma_prime_pow hq
  rw [Nat.padicValNat_def, Nat.padicValNat_def, hsig_eq]
  rw [Nat.multiplicity_div_of_dvd hdvd_q1]
  rw [show multiplicity 3 (q ^ (e + 1) - 1) = multiplicity 3 (q - 1) + multiplicity 3 (e + 1)
    by simpa [one_pow] using hlte]
  omega

-- q ≡ 2 (mod 3), e even: v₃(σ(q^e)) = 0.
lemma padicValNat_three_sigma_mod_three_two_even {q e : ℕ} (hq : q.Prime) (hmod : q % 3 = 2)
    (heven : Even e) :
    padicValNat 3 (∑ d ∈ (q ^ e).divisors, d) = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd]
  intro h3div
  have hsig_eq : ∑ d ∈ (q ^ e).divisors, d = (q ^ (e + 1) - 1) / (q - 1) :=
    sigma_prime_pow hq
  rw [hsig_eq] at h3div
  have h3div_num : 3 ∣ q ^ (e + 1) - 1 := by
    rcases h3div with ⟨k, hk⟩
    refine ⟨k * (q - 1), ?_⟩
    rw [show q ^ (e + 1) - 1 = (q - 1) * ((q ^ (e + 1) - 1) / (q - 1)) by
      simpa using (Nat.mul_div_cancel' (Nat.sub_dvd_pow_sub_pow q 1 (e + 1))).symm]
    rw [hk]
    ring
  have h3ndvd_num : ¬ 3 ∣ q ^ (e + 1) - 1 := by
    rcases heven with ⟨m, hm⟩
    rw [hm, ← two_mul m] at h3div_num
    rw [Nat.dvd_iff_mod_eq_zero] at h3div_num
    have hqpow : (q ^ (2 * m + 1)) % 3 = 2 := by
      rw [Nat.pow_mod, hmod]
      exact two_pow_odd_mod_three m
    have : (q ^ (2 * m + 1) - 1) % 3 = 1 := by omega
    omega
  exact h3ndvd_num h3div_num

-- q ≡ 2 (mod 3), e odd: v₃(σ(q^e)) = v₃(q+1) + v₃(e+1).
lemma padicValNat_three_sigma_mod_three_two_odd {q e : ℕ} (hq : q.Prime) (hmod : q % 3 = 2)
    (hodd : Odd e) :
    padicValNat 3 (∑ d ∈ (q ^ e).divisors, d) = padicValNat 3 (q + 1) + padicValNat 3 (e + 1) := by
  rcases hodd with ⟨k, hk⟩
  have he : e + 1 = 2 * (k + 1) := by omega
  have h3ndvd_q : ¬ 3 ∣ q := by
    intro hd
    have hq3 : q = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).1 hd).symm
    rw [hq3] at hmod
    norm_num at hmod
  have h3ndvd_q1 : ¬ 3 ∣ q - 1 := by
    intro hd
    have h0 : (q - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have h1 : q % 3 = 1 := by omega
    rw [h1] at hmod
    norm_num at hmod
  have hsig_eq : ∑ d ∈ (q ^ e).divisors, d = (q ^ (e + 1) - 1) / (q - 1) :=
    sigma_prime_pow hq
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, hsig_eq]
  have hdvd_q1 : q - 1 ∣ q ^ (e + 1) - 1 := by
    simpa using (Nat.sub_dvd_pow_sub_pow q 1 (e + 1))
  rw [Nat.multiplicity_div_of_dvd hdvd_q1]
  have hq1_mul : multiplicity 3 (q ^ (e + 1) - 1) =
      multiplicity 3 (q + 1) + multiplicity 3 (k + 1) + multiplicity 3 (q - 1) := by
    have hsq : q ^ (e + 1) - 1 = (q ^ 2) ^ (k + 1) - 1 := by
      rw [he]
      rw [pow_mul]
    rw [hsq]
    have hlt : 1 < q ^ 2 := by nlinarith [hq.two_le]
    have h3dvd_q2_1 : 3 ∣ q ^ 2 - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hq2 : (q ^ 2) % 3 = 1 := by
        simpa [Nat.pow_mod, hmod]
      omega
    have h3ndvd_q2 : ¬ 3 ∣ q ^ 2 := by
      intro hd
      exact h3ndvd_q ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have hkn : k + 1 ≠ 0 := by omega
    have hlte := Nat.multiplicity_pow_sub_pow (by decide : Odd 3) hlt h3dvd_q2_1 h3ndvd_q2
      (n := k + 1) hkn
    rw [one_pow] at hlte
    rw [hlte]
    have hq2_1_mul : multiplicity 3 (q ^ 2 - 1) = multiplicity 3 (q - 1) + multiplicity 3 (q + 1) := by
      rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by
        simpa [one_pow, Nat.mul_comm] using (Nat.sq_sub_sq q 1)]
      rw [Nat.multiplicity_mul (by omega : q - 1 ≠ 0) (by omega : q + 1 ≠ 0)]
    rw [hq2_1_mul]
    rw [multiplicity_eq_zero_of_not_dvd h3ndvd_q1]
    omega
  rw [hq1_mul]
  rw [multiplicity_eq_zero_of_not_dvd h3ndvd_q1]
  have hmul : multiplicity 3 (e + 1) = multiplicity 3 (k + 1) := by
    rw [he]
    rw [Nat.multiplicity_mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : k + 1 ≠ 0)]
    rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2)]
    simp
  rw [hmul]
  simp

end GoldbachCircleToolkit.PadicThreeKit
