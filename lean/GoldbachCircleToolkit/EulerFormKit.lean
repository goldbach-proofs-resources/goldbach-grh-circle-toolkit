/-
Euler-form toolkit: Euler's structure theorem for odd perfect numbers, in existence form.

For an odd perfect number `n` there is a unique prime `p` with an odd exponent `α` (the
*special* or *Euler* prime); this `p` satisfies `p % 4 = 1` and `α % 4 = 1`, and the cofactor
`n / p ^ α` is a perfect square that is coprime to `p`.  The bundled witness is
`GoldbachCircleToolkit.PerfectNumberKit.EulerForm`.

This module consumes the in-repo divisor-sum toolkit `GoldbachCircleToolkit.SigmaKit`
(`sumDivisors`, `sumDivisors_mul_coprime`, `sumDivisors_prime_pow`,
`sumDivisors_eq_prod_primeFactors`, `sumDivisors_prime_pow_odd_iff_even`) and the
perfect-number module `GoldbachCircleToolkit.PerfectNumberKit` (`isPerfect`, `EulerForm`,
`isPerfect_ne_zero`, `sumDivisors_even_of_odd_perfect`,
`sumDivisors_mod_four_of_odd_perfect`, `not_four_dvd_sumDivisors_of_odd_perfect`,
`isSquare_of_sumDivisors_odd`); nothing here restates a lemma of either module.  The file adds
only the mod-4 geometric-sum analysis, the 2-adic splitting at the special prime, the
uniqueness of the odd-exponent prime, and the existence theorem.

Main results:
* `geom_sum_mod_four_eq_of_p_mod_one`: if `p ≡ 1 (mod 4)` then `1 + ⋯ + p ^ α ≡ α + 1 (mod 4)`;
* `geom_sum_mod_four_zero_of_p_mod_three`: if `p ≡ 3 (mod 4)` and `α` is odd then
  `4 ∣ 1 + ⋯ + p ^ α`;
* `sigma_mul_ordCompl`: `σ(n) = σ(p ^ v_p(n)) * σ(n / p ^ v_p(n))`, the factors being coprime;
* `sigma_ordProj_mod_four_and_ordCompl_odd`: at a prime with odd exponent, `σ(p ^ v_p(n))` is
  `2 (mod 4)` and the divisor sum of the complementary part is odd;
* `special_prime_mod_four`: the special prime and its exponent are both `1 (mod 4)`;
* `cofactor_isSquare`: the cofactor `n / p ^ v_p(n)` is a square;
* `special_prime_coprime_cofactor`: `p` does not divide that cofactor;
* `exists_unique_odd_exponent_prime`: an odd perfect number has exactly one prime factor with
  an odd exponent;
* `exists_euler_form`: every odd perfect number has an Euler form.

Mathematical source: Euler's structure theorem for odd perfect numbers (classical elementary
number theory).  The Lean statements `special_prime_mod_four`, the geometric-sum parity split
and the cofactor-is-a-square argument are adapted (not an independent rewrite, and no source
file is copied wholesale) from the workspace-local platform module
`Conjectures.OddPerfect.RedBOddPerfectStructure` (Apache-2.0, `goldbach-proofs`), which proves
the same structure lemmas for Mathlib's `Nat.Perfect`.  The full existence statement
`exists_euler_form` was first proved as the self-contained PRO artifact
`_scratch_pro/p7b/PerfectEulerForm.lean` (419 lines, `lean` exit 0) and is adapted here to the
`SigmaKit` / `PerfectNumberKit` API.  No external axiom is used.  Full attribution lives in
`docs/attribution.d/EulerFormKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.SigmaKit
import GoldbachCircleToolkit.PerfectNumberKit

namespace GoldbachCircleToolkit.EulerFormKit

open GoldbachCircleToolkit.SigmaKit
open GoldbachCircleToolkit.PerfectNumberKit

open scoped BigOperators

/-! ## Geometric sums modulo 4 -/

/-- If `p ≡ 1 (mod 4)`, then `1 + p + ⋯ + p ^ α ≡ α + 1 (mod 4)`, because every term of the
geometric sum is `1 (mod 4)`. -/
lemma geom_sum_mod_four_eq_of_p_mod_one {p α : ℕ} (hp : p % 4 = 1) :
    (∑ k ∈ Finset.range (α + 1), p ^ k) ≡ (α + 1) [MOD 4] := by
  have hp_m : p ≡ 1 [MOD 4] := by
    rw [Nat.ModEq]
    simpa using hp
  have hsum : (∑ k ∈ Finset.range (α + 1), p ^ k) ≡
      ∑ k ∈ Finset.range (α + 1), 1 [MOD 4] := by
    apply Nat.ModEq.sum
    intro k _
    simpa using hp_m.pow k
  have hsum1 : (∑ k ∈ Finset.range (α + 1), 1) = α + 1 := by
    rw [← Finset.card_eq_sum_ones, Finset.card_range]
  rw [hsum1] at hsum
  exact hsum

/-- For `p ≡ 3 (mod 4)`, the geometric sum `1 + p + ⋯ + p ^ (2 * t + 1)` over an even number
of terms is divisible by `4`: consecutive terms come in pairs `p ^ j + p ^ (j + 1)` with
`p ^ j * (1 + p)` divisible by `4`. -/
lemma four_dvd_geom_sum_pow_odd {p t : ℕ} (hp : p % 4 = 3) :
    4 ∣ ∑ k ∈ Finset.range (2 * t + 2), p ^ k := by
  have h4 : 4 ∣ 1 + p := by
    have hp_m : p ≡ 3 [MOD 4] := by
      rw [Nat.ModEq]
      simpa using hp
    have h : 1 + p ≡ 1 + 3 [MOD 4] := hp_m.add_left 1
    have h0 : 1 + p ≡ 0 [MOD 4] := by
      rw [Nat.ModEq] at h ⊢
      omega
    exact Nat.modEq_zero_iff_dvd.mp h0
  induction t with
  | zero =>
      have hsum : ∑ k ∈ Finset.range 2, p ^ k = 1 + p := by
        simp [Finset.sum_range_succ]
      rw [hsum]
      exact h4
  | succ t ih =>
      have hpair : 4 ∣ p ^ (2 * t + 2) + p ^ (2 * t + 3) := by
        have hfac : p ^ (2 * t + 2) + p ^ (2 * t + 3) = p ^ (2 * t + 2) * (1 + p) := by
          ring
        rw [hfac]
        exact dvd_mul_of_dvd_right h4 _
      have hstep : (∑ k ∈ Finset.range (2 * t + 4), p ^ k) =
          (∑ k ∈ Finset.range (2 * t + 2), p ^ k) + (p ^ (2 * t + 2) + p ^ (2 * t + 3)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [show 2 * (t + 1) + 2 = 2 * t + 4 by ring]
      rw [hstep]
      exact dvd_add ih hpair

/-- If `p ≡ 3 (mod 4)` and `α` is odd, then `4 ∣ 1 + p + ⋯ + p ^ α`, so the geometric sum is
`0 (mod 4)`. -/
lemma geom_sum_mod_four_zero_of_p_mod_three {p α : ℕ} (hp : p % 4 = 3) (hα : Odd α) :
    (∑ k ∈ Finset.range (α + 1), p ^ k) % 4 = 0 := by
  rcases hα with ⟨t, ht⟩
  subst α
  have hdvd : 4 ∣ ∑ k ∈ Finset.range (2 * t + 2), p ^ k := four_dvd_geom_sum_pow_odd hp
  exact Nat.dvd_iff_mod_eq_zero.mp hdvd

/-! ## Splitting `σ` at a prime and counting factors of 2 -/

/-- Splitting the divisor sum at a prime: with `α = v_p(n)`, the factors `p ^ α` and
`n / p ^ α` are coprime, so `σ(n) = σ(p ^ α) * σ(n / p ^ α)`. -/
lemma sigma_mul_ordCompl {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    sumDivisors n = sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) := by
  have hcop : Nat.Coprime (p ^ n.factorization p) (ordCompl[p] n) :=
    (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  calc
    sumDivisors n = sumDivisors (ordProj[p] n * ordCompl[p] n) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self n p]
    _ = sumDivisors (p ^ n.factorization p * ordCompl[p] n) := rfl
    _ = sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) :=
      sumDivisors_mul_coprime hcop

/-- The 2-adic count at the special prime: for an odd perfect number `n`, a prime `p` with
`v_p(n)` odd has `σ(p ^ v_p(n)) ≡ 2 (mod 4)` (so it contributes exactly one factor of `2` to
`σ(n) = 2n`) and the divisor sum of the complementary part `n / p ^ v_p(n)` is odd. -/
lemma sigma_ordProj_mod_four_and_ordCompl_odd {n p : ℕ} (hn : Odd n) (h : isPerfect n)
    (hp : p.Prime) (hαodd : Odd (n.factorization p)) :
    sumDivisors (p ^ n.factorization p) % 4 = 2 ∧ Odd (sumDivisors (ordCompl[p] n)) := by
  have hn_ne : n ≠ 0 := isPerfect_ne_zero h
  have hp_dvd : p ∣ n := by
    have hα_pos : 0 < n.factorization p := by
      rw [Nat.odd_iff] at hαodd
      omega
    exact (hp.dvd_iff_one_le_factorization hn_ne).mpr (Nat.succ_le_of_lt hα_pos)
  have hp_odd : Odd p := hn.of_dvd_nat hp_dvd
  have hσp_even : Even (sumDivisors (p ^ n.factorization p)) := by
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have he : Even (n.factorization p) :=
      (sumDivisors_prime_pow_odd_iff_even hp hp_odd).mp hodd
    exact (Nat.not_even_iff_odd.mpr hαodd) he
  have hσn : sumDivisors n = sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) :=
    sigma_mul_ordCompl hn_ne hp
  have hσn_mod : sumDivisors n ≡ 2 [MOD 4] := by
    rw [Nat.ModEq]
    exact sumDivisors_mod_four_of_odd_perfect hn h
  have hprod : sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) ≡ 2 [MOD 4] := by
    rwa [hσn] at hσn_mod
  have hσp_mod_or : sumDivisors (p ^ n.factorization p) % 4 = 0 ∨
      sumDivisors (p ^ n.factorization p) % 4 = 2 := by
    rcases hσp_even with ⟨k, hk⟩
    rw [hk]
    omega
  have hσp_ne0 : sumDivisors (p ^ n.factorization p) % 4 ≠ 0 := by
    intro h0
    have hprod0 : (sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n)) % 4 = 0 := by
      rw [Nat.mul_mod, h0, Nat.zero_mul]
    have hprod_mod : sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) ≡ 0 [MOD 4] := by
      rw [Nat.ModEq]
      simpa using hprod0
    have h2 : 2 ≡ 0 [MOD 4] := hprod.symm.trans hprod_mod
    rw [Nat.ModEq] at h2
    norm_num at h2
  have hσp_mod2 : sumDivisors (p ^ n.factorization p) % 4 = 2 := by
    rcases hσp_mod_or with h0 | h2
    · exact (hσp_ne0 h0).elim
    · exact h2
  have hσp_mod2' : sumDivisors (p ^ n.factorization p) ≡ 2 [MOD 4] := by
    rw [Nat.ModEq]
    simpa using hσp_mod2
  have h2σc : 2 * sumDivisors (ordCompl[p] n) ≡ 2 [MOD 4] := by
    have hmul : sumDivisors (p ^ n.factorization p) * sumDivisors (ordCompl[p] n) ≡
        2 * sumDivisors (ordCompl[p] n) [MOD 4] :=
      hσp_mod2'.mul (Nat.ModEq.refl (sumDivisors (ordCompl[p] n)))
    exact hmul.symm.trans hprod
  have hσc_odd : Odd (sumDivisors (ordCompl[p] n)) := by
    rw [Nat.odd_iff]
    have h2σc_mod : (2 * sumDivisors (ordCompl[p] n)) % 4 = 2 := by
      rw [Nat.ModEq] at h2σc
      simpa using h2σc
    omega
  exact ⟨hσp_mod2, hσc_odd⟩

/-! ## The special prime and its exponent are `1 (mod 4)` -/

/-- The special prime `p` and its exponent `α = v_p(n)` are both `1 (mod 4)`: if `p ≡ 3 (mod 4)`
then `σ(p ^ α) ≡ 0 (mod 4)`, contradicting the 2-adic count; if `p ≡ 1 (mod 4)` then
`σ(p ^ α) ≡ α + 1 (mod 4)`, so `α ≡ 1 (mod 4)`. -/
lemma special_prime_mod_four {n p : ℕ} (hn : Odd n) (h : isPerfect n)
    (hp : p.Prime) (hp_dvd : p ∣ n) (hαodd : Odd (n.factorization p)) :
    p % 4 = 1 ∧ n.factorization p % 4 = 1 := by
  let α := n.factorization p
  have hσp_mod2 : sumDivisors (p ^ α) % 4 = 2 :=
    (sigma_ordProj_mod_four_and_ordCompl_odd hn h hp hαodd).1
  have hgeom_mod : (∑ k ∈ Finset.range (α + 1), p ^ k) % 4 = 2 := by
    rw [← sumDivisors_prime_pow hp]
    exact hσp_mod2
  have hp_odd : Odd p := hn.of_dvd_nat hp_dvd
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := (Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd))
  have hp1 : p % 4 = 1 := by
    rcases hp_mod with h1 | h3
    · exact h1
    · exfalso
      have h0 : (∑ k ∈ Finset.range (α + 1), p ^ k) % 4 = 0 :=
        geom_sum_mod_four_zero_of_p_mod_three (α := α) h3 hαodd
      rw [h0] at hgeom_mod
      norm_num at hgeom_mod
  have hα1 : α % 4 = 1 := by
    have hαp1_mod : (∑ k ∈ Finset.range (α + 1), p ^ k) % 4 = (α + 1) % 4 := by
      have hcong := geom_sum_mod_four_eq_of_p_mod_one (α := α) hp1
      rw [Nat.ModEq] at hcong
      exact hcong
    have hαp1_eq : (α + 1) % 4 = 2 := by
      rw [← hαp1_mod, hgeom_mod]
    omega
  exact ⟨hp1, by simpa [α] using hα1⟩

/-! ## The cofactor is a square and is coprime to the special prime -/

/-- For the special prime `p`, the cofactor `n / p ^ v_p(n)` has odd divisor sum, hence is a
perfect square (Euler's square part of the odd-perfect-number structure). -/
lemma cofactor_isSquare {n p : ℕ} (hn : Odd n) (h : isPerfect n)
    (hp : p.Prime) (hαodd : Odd (n.factorization p)) :
    IsSquare (n / p ^ n.factorization p) := by
  have hσc_odd : Odd (sumDivisors (ordCompl[p] n)) :=
    (sigma_ordProj_mod_four_and_ordCompl_odd hn h hp hαodd).2
  have hc_odd : Odd (ordCompl[p] n) := hn.of_dvd_nat (Nat.ordCompl_dvd n p)
  exact isSquare_of_sumDivisors_odd hc_odd hσc_odd

/-- The special prime `p` does not divide the cofactor `n / p ^ v_p(n)`: the exponent of `p`
in `n` is exactly `v_p(n)`. -/
lemma special_prime_coprime_cofactor {n p : ℕ} (_hn : Odd n) (h : isPerfect n)
    (hp : p.Prime) (_hαodd : Odd (n.factorization p)) :
    ¬ p ∣ (n / p ^ n.factorization p) := by
  have hn_ne : n ≠ 0 := isPerfect_ne_zero h
  exact Nat.not_dvd_ordCompl hp hn_ne

/-! ## Uniqueness of the odd-exponent prime -/

/-- A product of naturals is odd iff every factor is odd. -/
lemma odd_prod_iff {s : Finset ℕ} (f : ℕ → ℕ) :
    Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
  classical
  constructor
  · intro h p hp
    exact h.of_dvd_nat (Finset.dvd_prod_of_mem f hp)
  · refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a t hat ih h
      rw [Finset.prod_insert hat, Nat.odd_mul]
      refine ⟨h a (Finset.mem_insert_self a t), ih ?_⟩
      intro p hp
      exact h p (Finset.mem_insert_of_mem hp)

/-- If two distinct factors of a product are even, the product is divisible by `4`. -/
lemma four_dvd_prod_of_two_even {s : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (ha_even : Even (f a)) (hb_even : Even (f b)) :
    4 ∣ ∏ x ∈ s, f x := by
  classical
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h2 : (∏ x ∈ (s.erase a).erase b, f x) * f b = ∏ x ∈ s.erase a, f x :=
    Finset.prod_erase_mul (s.erase a) f hb'
  have h1 : (∏ x ∈ s.erase a, f x) * f a = ∏ x ∈ s, f x :=
    Finset.prod_erase_mul s f ha
  rw [← h1, ← h2, mul_assoc]
  refine dvd_mul_of_dvd_right ?_ _
  rcases ha_even with ⟨ka, hka⟩
  rcases hb_even with ⟨kb, hkb⟩
  rw [hka, hkb]
  exact ⟨kb * ka, by ring⟩

/-- An odd perfect number has a unique prime factor with an odd exponent: existence follows
because otherwise all factors `σ(p ^ v_p(n))` would be odd while `σ(n) = 2n` is even;
uniqueness because two even factors would make `σ(n)` divisible by `4`, contradicting
`σ(n) ≡ 2 (mod 4)`. -/
lemma exists_unique_odd_exponent_prime {n : ℕ} (hn : Odd n) (h : isPerfect n) :
    ∃! p, p ∈ n.primeFactors ∧ Odd (n.factorization p) := by
  have hn_ne : n ≠ 0 := isPerfect_ne_zero h
  have hex : ∃ p, p ∈ n.primeFactors ∧ Odd (n.factorization p) := by
    by_contra hnone
    push Not at hnone
    have hσ_odd : Odd (sumDivisors n) := by
      rw [sumDivisors_eq_prod_primeFactors hn_ne]
      exact (odd_prod_iff (fun p => sumDivisors (p ^ n.factorization p))).mpr (by
        intro p hp
        have hpo : Odd p := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have heven : Even (n.factorization p) := hnone p hp
        exact (sumDivisors_prime_pow_odd_iff_even (Nat.prime_of_mem_primeFactors hp) hpo).mpr heven)
    have hσ_even : Even (sumDivisors n) := sumDivisors_even_of_odd_perfect hn h
    exact (Nat.not_odd_iff_even.mpr hσ_even) hσ_odd
  have huniq : ∀ p, p ∈ n.primeFactors → ∀ q, q ∈ n.primeFactors →
      Odd (n.factorization p) → Odd (n.factorization q) → p = q := by
    intro p hp q hq hop hoq
    by_contra hpq
    have hpo : Odd p := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hqo : Odd q := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hσp_even : Even (sumDivisors (p ^ n.factorization p)) := by
      apply Nat.not_odd_iff_even.mp
      intro hodd
      exact (Nat.not_even_iff_odd.mpr hop)
        ((sumDivisors_prime_pow_odd_iff_even (Nat.prime_of_mem_primeFactors hp) hpo).mp hodd)
    have hσq_even : Even (sumDivisors (q ^ n.factorization q)) := by
      apply Nat.not_odd_iff_even.mp
      intro hodd
      exact (Nat.not_even_iff_odd.mpr hoq)
        ((sumDivisors_prime_pow_odd_iff_even (Nat.prime_of_mem_primeFactors hq) hqo).mp hodd)
    have h4 : 4 ∣ sumDivisors n := by
      rw [sumDivisors_eq_prod_primeFactors hn_ne]
      exact four_dvd_prod_of_two_even (s := n.primeFactors)
        (f := fun r => sumDivisors (r ^ n.factorization r)) hp hq hpq hσp_even hσq_even
    exact (not_four_dvd_sumDivisors_of_odd_perfect hn h) h4
  rcases hex with ⟨p, hp_mem, hp_odd⟩
  refine ⟨p, ⟨hp_mem, hp_odd⟩, ?_⟩
  intro q hq
  exact (huniq p hp_mem q hq.1 hp_odd hq.2).symm

/-! ## Main theorem: existence of the Euler form -/

/-- Euler's theorem (existence form): every odd perfect number has an Euler form, i.e. there
are `p`, `α`, `m` with `p` prime, `α` odd, `p % 4 = 1`, `α % 4 = 1`, `n = p ^ α * m ^ 2` and
`¬ p ∣ m`. -/
theorem exists_euler_form {n : ℕ} (hn : Odd n) (h : isPerfect n) : Nonempty (EulerForm n) := by
  rcases exists_unique_odd_exponent_prime hn h with ⟨p, hp, _huniq⟩
  let α := n.factorization p
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
  have hαodd : Odd α := hp.2
  have hp4 : p % 4 = 1 ∧ n.factorization p % 4 = 1 :=
    special_prime_mod_four hn h hpp hp_dvd hp.2
  have hsquare : IsSquare (n / p ^ α) := cofactor_isSquare hn h hpp hp.2
  have hcop : ¬ p ∣ (n / p ^ α) := special_prime_coprime_cofactor hn h hpp hp.2
  rcases hsquare with ⟨m, hm⟩
  have hform : n = p ^ α * m ^ 2 := by
    have hdiv : p ^ α ∣ n := by
      simpa [α] using (Nat.ordProj_dvd n p)
    have hm2 : n / p ^ α = m ^ 2 := by
      simpa [pow_two] using hm
    calc
      n = p ^ α * (n / p ^ α) := (Nat.mul_div_cancel' hdiv).symm
      _ = p ^ α * m ^ 2 := by rw [hm2]
  have hp_cop : ¬ p ∣ m := by
    intro hpm
    have hpm2 : p ∣ m * m := dvd_mul_of_dvd_left hpm m
    have hpmq : p ∣ n / p ^ α := by
      rwa [hm]
    exact hcop hpmq
  exact ⟨⟨p, α, m, hpp, hαodd, hp4.1, hp4.2, hform, hp_cop⟩⟩

end GoldbachCircleToolkit.EulerFormKit
