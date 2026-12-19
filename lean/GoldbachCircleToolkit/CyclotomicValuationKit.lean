/-
Cyclotomic-classified `q`-adic valuation of the prime-power divisor sum `σ(p^e)`.

For primes `q`, `p` and `e : ℕ`, the `q`-adic valuation of `σ(p^e) = 1 + p + ⋯ + p^e`
is classified by the multiplicative order `d = orderOf (p : ZMod q)`:

* `q ∣ p` (so `q = p`): `v_q(σ(p^e)) = 0` (`padicValNat_sumDivisors_eq_zero_of_dvd`);
* `d = 1` (that is `p ≡ 1 (mod q)`): `v_q(σ(p^e)) = v_q(e + 1)`
  (`padicValNat_sumDivisors_eq_of_order_one`);
* `2 ≤ d` and `d ∤ e + 1`: `v_q(σ(p^e)) = 0`
  (`padicValNat_sumDivisors_eq_zero_of_not_dvd`);
* `2 ≤ d` and `d ∣ e + 1`: `v_q(σ(p^e)) = v_q(p^d - 1) + v_q((e + 1)/d)`
  (`padicValNat_sumDivisors_eq_of_dvd`, the main theorem).

The two nontrivial cases are one application each of the lifting-the-exponent lemma
(`Nat.multiplicity_pow_sub_pow`): to `(p, 1)` in the `d = 1` case, and to `(p^d, 1)` in
the `d ∣ e + 1` case.  Consequently `q ≠ 2` is required there (`hq_odd : Odd q`); the
`q = 2` boundary is deliberately excluded.

The intermediate valuation `v_q(p^d - 1)` is not simplified to `1`: doing so would
assert the non-existence of base-`p` Wieferich primes, which is false in general
(`q = 1093`, `p = 2` is a counterexample, `1093² ∣ 2^1092 - 1`).  Only the
unconditional bound `1 ≤ v_q(p^d - 1)` is provided
(`one_le_padicValNat_pow_sub_one`).

`PadicThreeKit` is the specialisation `q = 3`: its four lemmas
`padicValNat_three_sigma_three`, `padicValNat_three_sigma_mod_three_one`,
`padicValNat_three_sigma_mod_three_two_even` and
`padicValNat_three_sigma_mod_three_two_odd` are the corresponding specialisations of the
four cases below (`q ∣ p`, `d = 1`, and `d = 2` with `2 ∤ e + 1`, resp. `2 ∣ e + 1`);
they are not restated here.

Mathematical source: standard cyclotomic / lifting-the-exponent theory of
`v_q(p^m - 1)` for `d = ord_q(p)`.  No external axiom is used.

Attribution: independent Lean formalization; the `ZMod`/`orderOf` bridge and the
geometric-sum patterns follow `GoldbachCircleToolkit.SigmaKit` and
`GoldbachCircleToolkit.SigmaCycleKit` in this repository (Apache-2.0).  Full
attribution lives in `docs/attribution.d/CyclotomicValuationKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.SigmaKit

namespace GoldbachCircleToolkit.CyclotomicValuationKit

open scoped BigOperators

/-! ## The order/`ZMod` bridge -/

/-- For a prime `p`, `q ∣ p^m - 1` holds exactly when `m` is a multiple of the
multiplicative order of `p` in `ZMod q`: `q ∣ p^m - 1 ↔ orderOf (p : ZMod q) ∣ m`. -/
lemma dvd_pow_sub_one_iff_orderOf_dvd {q p d m : ℕ} (hp : p.Prime)
    (hd : orderOf (p : ZMod q) = d) :
    q ∣ p ^ m - 1 ↔ d ∣ m := by
  have hge : 1 ≤ p ^ m := one_le_pow₀ hp.one_le
  constructor
  · intro h
    have hmod : 1 ≡ p ^ m [MOD q] := (Nat.modEq_iff_dvd' hge).2 h
    have hcast : ((p ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff (p ^ m) 1 q).mpr hmod.symm
    have hpow : (p : ZMod q) ^ m = 1 := by
      simpa using hcast
    have hdvd : orderOf (p : ZMod q) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hpow
    simpa [hd] using hdvd
  · intro h
    have hpow : (p : ZMod q) ^ m = 1 := by
      have hdvd : orderOf (p : ZMod q) ∣ m := by rwa [hd]
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hcast : ((p ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simpa using hpow
    have hmod : p ^ m ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff (p ^ m) 1 q).mp hcast
    exact (Nat.modEq_iff_dvd' hge).1 hmod.symm

/-! ## Four cases -/

/-- Case `q ∣ p` (with `p` prime, hence `q = p`): `v_q(σ(p^e)) = 0`. -/
lemma padicValNat_sumDivisors_eq_zero_of_dvd {q p e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q ∣ p) :
    padicValNat q (SigmaKit.sumDivisors (p ^ e)) = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd]
  intro hdvd
  have hsum : SigmaKit.sumDivisors (p ^ e) = 1 + p * ∑ i ∈ Finset.range e, p ^ i := by
    rw [SigmaKit.sumDivisors_prime_pow hp, Finset.sum_range_succ']
    have hfac : (∑ i ∈ Finset.range e, p ^ (i + 1)) = p * ∑ i ∈ Finset.range e, p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [pow_succ, Nat.mul_comm]
    rw [hfac]
    simp [pow_zero, add_comm]
  rw [hsum] at hdvd
  have hq_dvd : q ∣ p * ∑ i ∈ Finset.range e, p ^ i := dvd_mul_of_dvd_left h _
  exact hq.not_dvd_one ((Nat.dvd_add_left hq_dvd).1 hdvd)

/-- Case `d = 1` (that is `p ≡ 1 (mod q)`, with `q` odd): `v_q(σ(p^e)) = v_q(e + 1)`. -/
lemma padicValNat_sumDivisors_eq_of_order_one {q p e : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hp : p.Prime) (hpq : p.Coprime q) (hord : orderOf (p : ZMod q) = 1) :
    padicValNat q (SigmaKit.sumDivisors (p ^ e)) = padicValNat q (e + 1) := by
  have hqn : ¬ q ∣ p := (hq.coprime_iff_not_dvd).1 hpq.symm
  have hpeq : (p : ZMod q) = 1 := orderOf_eq_one_iff.mp hord
  have hmod : p ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hpeq
  have hq1 : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).1 hmod.symm
  have hlte := Nat.multiplicity_pow_sub_pow (p := q) (hp := ⟨hq⟩) hq_odd hp.one_lt hq1 hqn
    (n := e + 1) (by omega : e + 1 ≠ 0)
  rw [one_pow] at hlte
  have hsig : SigmaKit.sumDivisors (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
    rw [SigmaKit.sumDivisors_prime_pow hp]
    exact Nat.geomSum_eq hp.two_le (e + 1)
  have hdvd : p - 1 ∣ p ^ (e + 1) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 (e + 1)
  rw [Nat.padicValNat_def, Nat.padicValNat_def, hsig,
    Nat.multiplicity_div_of_dvd (hp := ⟨hq⟩) hdvd, hlte]
  omega

/-- Case `2 ≤ d` and `d ∤ e + 1`: `v_q(σ(p^e)) = 0`. -/
lemma padicValNat_sumDivisors_eq_zero_of_not_dvd {q p e d : ℕ} (hp : p.Prime)
    (hd : orderOf (p : ZMod q) = d) (h2 : 2 ≤ d) (hnd : ¬ d ∣ e + 1) :
    padicValNat q (SigmaKit.sumDivisors (p ^ e)) = 0 := by
  have hq_num : ¬ q ∣ p ^ (e + 1) - 1 := by
    rw [dvd_pow_sub_one_iff_orderOf_dvd hp hd]
    exact hnd
  have hq_den : ¬ q ∣ p - 1 := by
    intro h
    have h1 : d ∣ 1 :=
      (dvd_pow_sub_one_iff_orderOf_dvd hp hd).mp (by simpa using h)
    have hd1 : d = 1 := Nat.dvd_one.mp h1
    omega
  have hsig : SigmaKit.sumDivisors (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
    rw [SigmaKit.sumDivisors_prime_pow hp]
    exact Nat.geomSum_eq hp.two_le (e + 1)
  have hdvd : p - 1 ∣ p ^ (e + 1) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 (e + 1)
  have hnum_eq : SigmaKit.sumDivisors (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
    rw [hsig, Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hq_sigma : ¬ q ∣ SigmaKit.sumDivisors (p ^ e) := by
    intro h
    exact hq_num (hnum_eq ▸ dvd_mul_of_dvd_left h (p - 1))
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hq_sigma

/-- **Main theorem** (case `2 ≤ d` and `d ∣ e + 1`):
`v_q(σ(p^e)) = v_q(p^d - 1) + v_q((e + 1)/d)`. -/
lemma padicValNat_sumDivisors_eq_of_dvd {q p e d : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hp : p.Prime) (hpq : p.Coprime q) (hd : orderOf (p : ZMod q) = d) (h2 : 2 ≤ d)
    (hde : d ∣ e + 1) :
    padicValNat q (SigmaKit.sumDivisors (p ^ e)) =
      padicValNat q (p ^ d - 1) + padicValNat q ((e + 1) / d) := by
  have hqn : ¬ q ∣ p := (hq.coprime_iff_not_dvd).1 hpq.symm
  have hq_den : ¬ q ∣ p - 1 := by
    intro h
    have h1 : d ∣ 1 :=
      (dvd_pow_sub_one_iff_orderOf_dvd hp hd).mp (by simpa using h)
    have hd1 : d = 1 := Nat.dvd_one.mp h1
    omega
  have hq_pow : q ∣ p ^ d - 1 := (dvd_pow_sub_one_iff_orderOf_dvd hp hd).mpr (dvd_refl d)
  have hk : d * ((e + 1) / d) = e + 1 := Nat.mul_div_cancel' hde
  have hk0 : (e + 1) / d ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hk
    omega
  have hpow : p ^ (e + 1) = (p ^ d) ^ ((e + 1) / d) := by
    rw [← pow_mul, hk]
  have hlt : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega : d ≠ 0)
  have hq_nd_pd : ¬ q ∣ p ^ d := fun h => hqn (hq.dvd_of_dvd_pow h)
  have hlte := Nat.multiplicity_pow_sub_pow (p := q) (hp := ⟨hq⟩) hq_odd hlt hq_pow hq_nd_pd
    (n := (e + 1) / d) hk0
  rw [one_pow] at hlte
  have hsig : SigmaKit.sumDivisors (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
    rw [SigmaKit.sumDivisors_prime_pow hp]
    exact Nat.geomSum_eq hp.two_le (e + 1)
  have hdvd : p - 1 ∣ p ^ (e + 1) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 (e + 1)
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, hsig,
    Nat.multiplicity_div_of_dvd (hp := ⟨hq⟩) hdvd,
    multiplicity_eq_zero_of_not_dvd hq_den, hpow, hlte]
  simp

/-- Unconditional lower bound for the intermediate valuation: if `q ∣ p` fails and
`d = orderOf (p : ZMod q) > 0`, then `1 ≤ v_q(p^d - 1)`.  This is the provable part of
the (false in general) claim `v_q(p^d - 1) = 1`. -/
lemma one_le_padicValNat_pow_sub_one {q p d : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : orderOf (p : ZMod q) = d) (hdpos : 0 < d) :
    1 ≤ padicValNat q (p ^ d - 1) := by
  have hdvd : q ∣ p ^ d - 1 := (dvd_pow_sub_one_iff_orderOf_dvd hp hd).mpr (dvd_refl d)
  have hnd : p ^ d - 1 ≠ 0 := by
    have hlt : 1 < p ^ d := one_lt_pow₀ hp.one_lt hdpos.ne'
    omega
  have h : 1 ≤ multiplicity q (p ^ d - 1) :=
    (Nat.pow_dvd_iff_le_multiplicity (p := q) (k := 1) (n := p ^ d - 1) hq.ne_one
        hnd).mp (by simpa using hdvd)
  rwa [Nat.padicValNat_def]

end GoldbachCircleToolkit.CyclotomicValuationKit
