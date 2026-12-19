/-
Copyright (c) 2026 who123again. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Sigma multiplicativity and abundancy-ratio bounds (with a proof of Zelinsky's Theorem 2)

Tools around `sigma n = n.divisors.sum id` (the sum of positive divisors) and the
abundancy ratio `sigma n / n`, together with a complete formalization of
Zelinsky's Theorem 2: a primitive non-deficient number always has a prime power
below `2 * omega n * rad n`.

## Main contents

* `sigma_mul_coprime`, `sigma_prod_pow`: multiplicativity of `sigma` over coprime
  products and over products of prime powers;
* `sigma_prime_pow_mul`, `geom_nat_add`: the closed form
  `sigma (p^a) * (p - 1) = p^(a+1) - 1`;
* `h_eq`: `sigma n / n = (R / phi R) * prod (1 - p^(-(a+1)))` over the radical;
* `prim_bound`, `h_upper`, `h_lower`, `B_bound`: the two-sided bounds coming from
  primitivity of `n` and from non-deficiency;
* `prod_one_sub_ge`: the Bernoulli-type lower bound `prod (1 - x) >= 1 - sum x`;
* `delta_algebra`, `delta_bound`: squeezing the two bounds into an estimate on
  `R - 2 * phi R`;
* `prod_split`, `prod_le_pow`, `f_le_*`, `prod_le_prod_nonneg`: reusable Finset
  product splitting and termwise comparison idioms;
* `h_lt_H`, `telescoping_prod`, `f_antitone`, `min_prime_le_card` (Servais'
  theorem), `prod_div_prod`: the ingredients of the main theorem;
* `zelinsky_thm2_even`, `zelinsky_theorem_2`: the even case and the main theorem.

## Sources

The main theorem is Theorem 2 of J. Zelinsky, *Must a Primitive Non-Deficient
Number Always Have a Small Component?* (arXiv:2005.12115). The sharpened statement
with the constant `2` instead of `2 * omega n` is a still-open conjecture and is
**not** proved here. The Servais bound step follows the standard gap-product
argument for the abundancy ratio. This is an independent formalization using only
Mathlib.
-/

namespace SigmaAbundancyKit


open Finset


/-- σ 在互素乘积上的乘性。 -/
theorem sigma_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    (m * n).divisors.sum id = (m.divisors.sum id) * (n.divisors.sum id) :=
  Nat.Coprime.sum_divisors_mul h

/-- σ(p^a) 展开成等比和。 -/
theorem sigma_prime_pow_eq_sum {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id = ∑ x ∈ range (a + 1), p ^ x := by
  rw [Nat.divisors_prime_pow hp]
  simp

/-- 等比和恒等式（加一形式，回避 Nat 减法）。 -/
theorem geom_nat_add {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ x ∈ range n, p ^ x) * (p - 1) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, pow_succ]
    have h1 : 1 + (p - 1) = p := by omega
    calc (∑ x ∈ range k, p ^ x) * (p - 1) + p ^ k * (p - 1) + 1
        = ((∑ x ∈ range k, p ^ x) * (p - 1) + 1) + p ^ k * (p - 1) := by ring
      _ = p ^ k + p ^ k * (p - 1) := by rw [ih]
      _ = p ^ k * 1 + p ^ k * (p - 1) := by rw [Nat.mul_one]
      _ = p ^ k * (1 + (p - 1)) := by rw [Nat.mul_add]
      _ = p ^ k * p := by rw [h1]

/-- σ(p^a)·(p-1) = p^(a+1)-1。 -/
theorem sigma_prime_pow_mul {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id * (p - 1) = p ^ (a + 1) - 1 := by
  rw [sigma_prime_pow_eq_sum hp]
  have h2 : 2 ≤ p := hp.two_le
  have key := geom_nat_add h2 (a + 1)
  omega

/-- σ 在「两两互素的一族素数幂之积」上可分解。 -/
theorem sigma_prod_pow (s : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ e p).divisors.sum id = ∏ p ∈ s, (p ^ e p).divisors.sum id := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_prime : a.Prime := hp a (Finset.mem_insert_self a s)
    have ih' : ((∏ p ∈ s, p ^ e p)).divisors.sum id = ∏ p ∈ s, (p ^ e p).divisors.sum id :=
      ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp'))
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      have h1 : Nat.Coprime a (∏ p ∈ s, p ^ e p) := by
        refine Nat.Coprime.prod_right fun p hps => ?_
        have hpp : p.Prime := hp p (Finset.mem_insert_of_mem hps)
        have hne : a ≠ p := fun h => ha (h ▸ hps)
        exact ((Nat.coprime_primes ha_prime hpp).2 hne).pow_right (e p)
      exact h1.pow_left (e a)
    rw [sigma_mul_coprime hcop, ih']

/-- σ 与 φ(rad) 的乘积恒等式：σ(∏p^e)·∏(p-1) = ∏(p^(e+1)-1)。 -/
theorem sigma_prod_pow_mul_prod_pred (s : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ e p).divisors.sum id * ∏ p ∈ s, (p - 1)
      = ∏ p ∈ s, (p ^ (e p + 1) - 1) := by
  rw [sigma_prod_pow s e hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hps => sigma_prime_pow_mul (hp p hps)

/-- p^a ∥ n 时：σ(n/p)·(p^(a+1)-1) = σ(n)·(p^a-1)。 -/
theorem sigma_div_mul (s : Finset ℕ) (e : ℕ → ℕ) (p : ℕ) (hp : p ∈ s)
    (hprime : ∀ q ∈ s, q.Prime) (he : 0 < e p) :
    ((∏ q ∈ s, q ^ e q) / p).divisors.sum id * (p ^ (e p + 1) - 1)
      = (∏ q ∈ s, q ^ e q).divisors.sum id * (p ^ e p - 1) := by
  classical
  set M := ∏ q ∈ s.erase p, q ^ e q with hM
  have hpP : p.Prime := hprime p hp
  have hsplit : ∏ q ∈ s, q ^ e q = p ^ e p * M := by
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [Finset.prod_insert (Finset.notMem_erase p s), hM]
  have hHp : ∀ q ∈ s.erase p, q.Prime := fun q hq => hprime q (Finset.mem_of_mem_erase hq)
  have hcopP : Nat.Coprime p M := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp : q.Prime := hHp q hq
    have hne : p ≠ q := fun h => Finset.notMem_erase p s (h ▸ hq)
    exact ((Nat.coprime_primes hpP hqp).2 hne).pow_right (e q)
  have hNdiv : (∏ q ∈ s, q ^ e q) / p = p ^ (e p - 1) * M := by
    rw [hsplit]
    have hpk : p ^ e p = p ^ (e p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    rw [hpk]
    rw [show p ^ (e p - 1) * p * M = p * (p ^ (e p - 1) * M) by ring]
    exact Nat.mul_div_right (p ^ (e p - 1) * M) hpP.pos
  have hA : (p ^ (e p - 1)).divisors.sum id * (p - 1) = p ^ e p - 1 := by
    have h := sigma_prime_pow_mul hpP (a := e p - 1)
    rwa [Nat.sub_add_cancel he] at h
  have hB : (p ^ e p).divisors.sum id * (p - 1) = p ^ (e p + 1) - 1 := sigma_prime_pow_mul hpP
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hpP.one_lt
  have key : (p ^ (e p - 1)).divisors.sum id * M.divisors.sum id * (p ^ (e p + 1) - 1) * (p - 1)
      = (p ^ e p).divisors.sum id * M.divisors.sum id * (p ^ e p - 1) * (p - 1) := by
    calc (p ^ (e p - 1)).divisors.sum id * M.divisors.sum id * (p ^ (e p + 1) - 1) * (p - 1)
        = M.divisors.sum id * (p ^ (e p + 1) - 1)
            * ((p ^ (e p - 1)).divisors.sum id * (p - 1)) := by ring
      _ = M.divisors.sum id * (p ^ (e p + 1) - 1) * (p ^ e p - 1) := by rw [hA]
      _ = M.divisors.sum id * (p ^ e p - 1) * (p ^ (e p + 1) - 1) := by ring
      _ = M.divisors.sum id * (p ^ e p - 1) * ((p ^ e p).divisors.sum id * (p - 1)) := by rw [hB]
      _ = (p ^ e p).divisors.sum id * M.divisors.sum id * (p ^ e p - 1) * (p - 1) := by ring
  rw [hNdiv, hsplit, sigma_mul_coprime (hcopP.pow_left (e p - 1)),
    sigma_mul_coprime (hcopP.pow_left (e p))]
  exact Nat.eq_of_mul_eq_mul_right hp1 key

/-- Bernoulli 型下界（ℚ 版本，对应 `GoldbachCircleToolkit.FiniteProductBounds.one_sub_sum_le_prod_one_sub` 的有理数版本）：∏(1-x) ≥ 1 - Σx，当 0 ≤ x ≤ 1。 -/
theorem prod_one_sub_ge (s : Finset ℕ) (x : ℕ → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih h0' h1'
    have hxa1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hxa0 : 0 ≤ x a := h0 a (Finset.mem_insert_self a s)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg h0'
    have hstep : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hfin : 1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
      nlinarith [mul_nonneg hxa0 hsum]
    linarith

/-- h(n) = (R/φ(R))·∏(1 - p^{-(a+1)})，ℚ 形式。 -/
theorem h_eq (s : Finset ℕ) (e : ℕ → ℕ) (hprime : ∀ p ∈ s, p.Prime) :
    (((∏ p ∈ s, p ^ e p).divisors.sum id : ℕ) : ℚ) / (((∏ p ∈ s, p ^ e p) : ℕ) : ℚ)
      = (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) *
        ∏ p ∈ s, (((p : ℚ) ^ (e p + 1) - 1) / ((p : ℚ) ^ (e p + 1))) := by
  classical
  have hcast : (((∏ p ∈ s, (p ^ e p).divisors.sum id : ℕ)) : ℚ)
      = ∏ p ∈ s, (((p ^ e p).divisors.sum id : ℕ) : ℚ) := by simp
  have hden : (((∏ p ∈ s, p ^ e p) : ℕ) : ℚ) = ∏ p ∈ s, ((p : ℚ) ^ (e p)) := by simp
  rw [sigma_prod_pow s e hprime, hcast, hden]
  rw [← Finset.prod_div_distrib]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpP : p.Prime := hprime p hp
  have hp0 : (0:ℚ) < (p:ℚ) := by exact_mod_cast hpP.pos
  have hp1 : (1:ℚ) < (p:ℚ) := by exact_mod_cast hpP.one_lt
  have hpe : ((p:ℚ) ^ (e p)) ≠ 0 := by positivity
  have hp1ne : ((p:ℚ) - 1) ≠ 0 := by intro h; linarith
  have hkey : (((p ^ e p).divisors.sum id : ℕ) : ℚ) * ((p:ℚ) - 1) = (p:ℚ) ^ (e p + 1) - 1 := by
    have h := sigma_prime_pow_mul (p := p) (a := e p) hpP
    have h2 : ((p - 1 : ℕ) : ℚ) = (p:ℚ) - 1 := by
      rw [Nat.cast_sub hpP.one_le, Nat.cast_one]
    have hge : 1 ≤ p ^ (e p + 1) := Nat.one_le_pow _ _ hpP.pos
    have h4 : ((p ^ (e p + 1) - 1 : ℕ) : ℚ) = (p:ℚ) ^ (e p + 1) - 1 := by
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one]
    have h3 : (((p ^ e p).divisors.sum id * (p - 1) : ℕ) : ℚ) = ((p ^ (e p + 1) - 1 : ℕ) : ℚ) := by
      rw [h]
    rw [Nat.cast_mul, h2, h4] at h3
    exact h3
  rw [← hkey]
  field_simp
  ring

/-- 本原性给出的界：σ(n)·p·(p^a-1) < 2n·(p^(a+1)-1)，其中 p^a ∥ n。 -/
theorem prim_bound (n : ℕ) (hn : 0 < n)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d)
    (p : ℕ) (hp : p ∈ n.primeFactors) :
    n.divisors.sum id * p * (p ^ n.factorization p - 1)
      < 2 * n * (p ^ (n.factorization p + 1) - 1) := by
  classical
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < n.factorization p := hpP.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hproper : n / p ∣ n := Nat.div_dvd_of_dvd hdvd
  have hlt : n / p < n := Nat.div_lt_self hn hpP.one_lt
  have h1 : (n / p).divisors.sum id < 2 * (n / p) := hprim (n / p) hproper hlt
  have hratio : (n / p).divisors.sum id * (p ^ (n.factorization p + 1) - 1)
      = n.divisors.sum id * (p ^ n.factorization p - 1) := by
    have h := sigma_div_mul (n.primeFactors) (n.factorization) p hp
      (fun q hq => Nat.prime_of_mem_primeFactors hq) he
    rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at h
  have hpos : 0 < p ^ (n.factorization p + 1) - 1 := by
    have : 1 < p ^ (n.factorization p + 1) := Nat.one_lt_pow (by omega : n.factorization p + 1 ≠ 0) hpP.one_lt
    omega
  have h2 : (n / p).divisors.sum id * (p ^ (n.factorization p + 1) - 1)
      < 2 * (n / p) * (p ^ (n.factorization p + 1) - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 hpos
  rw [hratio] at h2
  calc n.divisors.sum id * p * (p ^ n.factorization p - 1)
      = n.divisors.sum id * (p ^ n.factorization p - 1) * p := by ring
    _ < 2 * (n / p) * (p ^ (n.factorization p + 1) - 1) * p :=
        Nat.mul_lt_mul_of_pos_right h2 hpP.pos
    _ = 2 * n * (p ^ (n.factorization p + 1) - 1) := by
        rw [show 2 * (n / p) * (p ^ (n.factorization p + 1) - 1) * p
              = 2 * ((n / p) * p) * (p ^ (n.factorization p + 1) - 1) by ring]
        rw [Nat.div_mul_cancel hdvd]

/-- 非亏性 + 反例假设给出的下界：
h(n) ≥ (R/φ(R))·(1 - k/(2R))，全 ℚ 形式。 -/
theorem h_lower (s : Finset ℕ) (e : ℕ → ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hce : ∀ p ∈ s, 2 * (∏ q ∈ s, (q:ℚ)) ≤ (p:ℚ) ^ (e p + 1)) :
    (∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1))) *
        (1 - (s.card : ℚ) / (2 * (∏ q ∈ s, (q:ℚ))))
      ≤ (((∏ p ∈ s, p ^ e p).divisors.sum id : ℕ) : ℚ) / (((∏ p ∈ s, p ^ e p) : ℕ) : ℚ) := by
  classical
  rw [h_eq s e hprime]
  have hR : (0:ℚ) < ∏ q ∈ s, (q:ℚ) := by
    apply Finset.prod_pos
    intro q hq
    exact_mod_cast (hprime q hq).pos
  have hterm : ∀ p ∈ s, (1 - (((p:ℚ) ^ (e p + 1))⁻¹))
      = (((p:ℚ) ^ (e p + 1) - 1) / ((p:ℚ) ^ (e p + 1))) := by
    intro p hp
    have hp1 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (hprime p hp).one_lt
    have hpos : (0:ℚ) < (p:ℚ) ^ (e p + 1) := by positivity
    field_simp
  have hprod : (∏ p ∈ s, (((p:ℚ) ^ (e p + 1) - 1) / ((p:ℚ) ^ (e p + 1))))
      = ∏ p ∈ s, (1 - (((p:ℚ) ^ (e p + 1))⁻¹)) :=
    Finset.prod_congr rfl fun p hp => (hterm p hp).symm
  rw [hprod]
  have hbern : 1 - ∑ p ∈ s, (((p:ℚ) ^ (e p + 1))⁻¹)
      ≤ ∏ p ∈ s, (1 - (((p:ℚ) ^ (e p + 1))⁻¹)) := by
    refine prod_one_sub_ge s (fun p => ((p:ℚ) ^ (e p + 1))⁻¹) ?_ ?_
    · intro p hp
      positivity
    · intro p hp
      have hp2 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (hprime p hp).one_lt
      have h1 : (1:ℚ) < (p:ℚ) ^ (e p + 1) := one_lt_pow₀ hp2 (Nat.succ_ne_zero _)
      calc ((p:ℚ) ^ (e p + 1))⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            exact le_of_lt h1
        _ = 1 := rfl
  have hsum_le : ∑ p ∈ s, (((p:ℚ) ^ (e p + 1))⁻¹)
      ≤ (s.card : ℚ) / (2 * (∏ q ∈ s, (q:ℚ))) := by
    have hb : ∀ p ∈ s, (((p:ℚ) ^ (e p + 1))⁻¹) ≤ 1 / (2 * (∏ q ∈ s, (q:ℚ))) := by
      intro p hp
      have hge : 2 * (∏ q ∈ s, (q:ℚ)) ≤ (p:ℚ) ^ (e p + 1) := hce p hp
      have hp0 : (0:ℚ) < (p:ℚ) := by exact_mod_cast (hprime p hp).pos
      have h1 : (0:ℚ) < (p:ℚ) ^ (e p + 1) := pow_pos hp0 _
      have h2 : (0:ℚ) < 2 * (∏ q ∈ s, (q:ℚ)) := mul_pos two_pos hR
      have h3 : ((p:ℚ) ^ (e p + 1))⁻¹ ≤ (2 * (∏ q ∈ s, (q:ℚ)))⁻¹ := (inv_le_inv₀ h1 h2).2 hge
      rwa [one_div]
    calc ∑ p ∈ s, (((p:ℚ) ^ (e p + 1))⁻¹)
        ≤ ∑ p ∈ s, (1 / (2 * (∏ q ∈ s, (q:ℚ)))) := Finset.sum_le_sum hb
      _ = (s.card : ℚ) / (2 * (∏ q ∈ s, (q:ℚ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
  have hPhi : (0:ℚ) ≤ ∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp1 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (hprime p hp).one_lt
    have hpos : (0:ℚ) < (p:ℚ) - 1 := by linarith
    positivity
  calc (∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1))) *
        (1 - (s.card : ℚ) / (2 * (∏ q ∈ s, (q:ℚ))))
      ≤ (∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1))) *
        (1 - ∑ p ∈ s, (((p:ℚ) ^ (e p + 1))⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hPhi
        linarith
    _ ≤ (∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1))) *
        ∏ p ∈ s, (1 - (((p:ℚ) ^ (e p + 1))⁻¹)) :=
        mul_le_mul_of_nonneg_left hbern hPhi

/-- 本原性给出的 ℚ 上界：h(n) < 2(p^(a+1)-1)/(p(p^a-1))。 -/
theorem h_upper (n : ℕ) (hn : 0 < n)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d)
    (p : ℕ) (hp : p ∈ n.primeFactors) :
    (((n.divisors.sum id : ℕ)) : ℚ) / (n : ℚ)
      < 2 * (((p:ℚ) ^ (n.factorization p + 1) - 1)
              / ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1))) := by
  have hb := prim_bound n hn hprim p hp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < n.factorization p := hpP.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hca : ((p ^ n.factorization p - 1 : ℕ) : ℚ) = (p:ℚ) ^ n.factorization p - 1 := by
    have h1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpP.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hcb : ((p ^ (n.factorization p + 1) - 1 : ℕ) : ℚ) = (p:ℚ) ^ (n.factorization p + 1) - 1 := by
    have h1 : 1 ≤ p ^ (n.factorization p + 1) := Nat.one_le_pow _ _ hpP.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hcast : ((n.divisors.sum id : ℕ) : ℚ) * (p:ℚ) * ((p:ℚ) ^ n.factorization p - 1)
      < 2 * (n:ℚ) * ((p:ℚ) ^ (n.factorization p + 1) - 1) := by
    have hnat : ((n.divisors.sum id * p * (p ^ n.factorization p - 1) : ℕ) : ℚ)
        < ((2 * n * (p ^ (n.factorization p + 1) - 1) : ℕ) : ℚ) := by exact_mod_cast hb
    push_cast at hnat
    rw [hca, hcb] at hnat
    simpa [Nat.cast_sum] using hnat
  have hp0 : (0:ℚ) < (p:ℚ) := by exact_mod_cast hpP.pos
  have hn0 : (0:ℚ) < (n:ℚ) := by exact_mod_cast hn
  have hpe : (0:ℚ) < (p:ℚ) ^ n.factorization p - 1 := by
    have h1 : (1:ℚ) < (p:ℚ) ^ n.factorization p :=
      one_lt_pow₀ (by exact_mod_cast hpP.one_lt) he.ne'
    linarith
  have hpos2 : (0:ℚ) < (p:ℚ) * ((p:ℚ) ^ n.factorization p - 1) := mul_pos hp0 hpe
  rw [div_lt_iff₀ hn0]
  have hgoal : ((n.divisors.sum id : ℕ) : ℚ) * ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1))
      < (2 * ((p:ℚ) ^ (n.factorization p + 1) - 1)) * (n:ℚ) := by
    nlinarith [hcast]
  calc ((n.divisors.sum id : ℕ) : ℚ)
      = ((n.divisors.sum id : ℕ) : ℚ) * ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1))
          / ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1)) := by field_simp
    _ < (2 * ((p:ℚ) ^ (n.factorization p + 1) - 1) * (n:ℚ))
          / ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1)) :=
        div_lt_div_of_pos_right hgoal hpos2
    _ = 2 * (((p:ℚ) ^ (n.factorization p + 1) - 1)
          / ((p:ℚ) * ((p:ℚ) ^ n.factorization p - 1))) * (n:ℚ) := by
        field_simp

/-- 上界的简化：2(p^(a+1)-1)/(p(p^a-1)) ≤ 2 + 2(p-1)/R，当 2R ≤ p^(a+1) 且 p ≤ R。 -/
theorem B_bound {p a R : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hR : 2 * R ≤ p ^ (a + 1)) (hRp : p ≤ R) :
    2 * (((p:ℚ) ^ (a + 1) - 1) / ((p:ℚ) * ((p:ℚ) ^ a - 1)))
      ≤ 2 + 2 * ((p:ℚ) - 1) / (R:ℚ) := by
  have hp0 : (0:ℚ) < (p:ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (by omega : 1 < p)
  have hR0 : (0:ℚ) < (R:ℚ) := by exact_mod_cast (by omega : 0 < R)
  have hpa : (1:ℚ) < (p:ℚ) ^ a := one_lt_pow₀ hp1 (by omega)
  have hpa1 : (0:ℚ) < (p:ℚ) ^ a - 1 := by linarith
  have hden : (0:ℚ) < (p:ℚ) * ((p:ℚ) ^ a - 1) := mul_pos hp0 hpa1
  have hle : (2:ℚ) * (R:ℚ) ≤ (p:ℚ) ^ (a + 1) := by exact_mod_cast hR
  have hRp' : (p:ℚ) ≤ (R:ℚ) := by exact_mod_cast hRp
  have hpow : (p:ℚ) ^ (a + 1) = (p:ℚ) ^ a * (p:ℚ) := pow_succ _ _
  have hkey : (R:ℚ) ≤ (p:ℚ) ^ (a + 1) - (p:ℚ) := by
    rw [hpow]; nlinarith
  have hpos : (0:ℚ) < (p:ℚ) ^ (a + 1) - 1 := by
    have h2 : (1:ℚ) < (p:ℚ) ^ (a + 1) := one_lt_pow₀ hp1 (by omega)
    linarith
  have hX : (p:ℚ) ^ (a + 1) - 1 = (p:ℚ) * ((p:ℚ) ^ a - 1) + ((p:ℚ) - 1) := by
    rw [pow_succ]; ring
  rw [show (2:ℚ) * (((p:ℚ) ^ (a + 1) - 1) / ((p:ℚ) * ((p:ℚ) ^ a - 1)))
        = (2 * ((p:ℚ) ^ (a + 1) - 1)) / ((p:ℚ) * ((p:ℚ) ^ a - 1)) by ring]
  rw [div_le_iff₀ hden]
  rw [show (2 + 2 * ((p:ℚ) - 1) / (R:ℚ))
        = (2 * (R:ℚ) + 2 * ((p:ℚ) - 1)) / (R:ℚ) by field_simp]
  rw [show ((2 * (R:ℚ) + 2 * ((p:ℚ) - 1)) / (R:ℚ)) * ((p:ℚ) * ((p:ℚ) ^ a - 1))
        = ((2 * (R:ℚ) + 2 * ((p:ℚ) - 1)) * ((p:ℚ) * ((p:ℚ) ^ a - 1))) / (R:ℚ) by ring]
  rw [le_div_iff₀ hR0]
  nlinarith [hkey, hX, hp0, hR0, hden]

/-- 纯代数收尾：夹逼式 ⇒ Δ 的上界。 -/
theorem delta_algebra {R Phi k p : ℚ} (hR : 0 < R) (hPhi : 0 < Phi) (_hp : 1 < p)
    (h : (R / Phi) * (1 - k / (2 * R)) < 2 + 2 * (p - 1) / R) :
    R - 2 * Phi < k / 2 + 2 * (p - 1) * Phi / R := by
  have h' := h
  field_simp at h' ⊢
  nlinarith [h', hR, hPhi]

/-- h_lower 的 n 形式。 -/
theorem h_lower_n (n : ℕ) (hn : 0 < n)
    (hce : ∀ p ∈ n.primeFactors, 2 * (∏ q ∈ n.primeFactors, (q:ℚ)) ≤ (p:ℚ) ^ (n.factorization p + 1)) :
    (∏ p ∈ n.primeFactors, ((p:ℚ) / ((p:ℚ) - 1))) *
        (1 - (n.primeFactors.card : ℚ) / (2 * (∏ q ∈ n.primeFactors, (q:ℚ))))
      ≤ ((n.divisors.sum id : ℕ) : ℚ) / (n : ℚ) := by
  have h := h_lower (n.primeFactors) (n.factorization)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hce
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at h

/-- 夹逼得出 Δ 的上界（n 形式）。 -/
theorem delta_bound (n : ℕ) (hn : 0 < n)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d)
    (hce : ∀ p ∈ n.primeFactors, 2 * (∏ q ∈ n.primeFactors, (q:ℚ)) ≤ (p:ℚ) ^ (n.factorization p + 1))
    (p : ℕ) (hp : p ∈ n.primeFactors)
    (hp2 : 2 ≤ p) (hRp : p ≤ ∏ q ∈ n.primeFactors, q)
    (hfac : 2 * (∏ q ∈ n.primeFactors, q) ≤ p ^ (n.factorization p + 1)) :
    (∏ q ∈ n.primeFactors, (q:ℚ)) - 2 * (∏ q ∈ n.primeFactors, ((q:ℚ) - 1))
      < (n.primeFactors.card : ℚ) / 2
        + 2 * ((p:ℚ) - 1) * (∏ q ∈ n.primeFactors, ((q:ℚ) - 1)) / (∏ q ∈ n.primeFactors, (q:ℚ)) := by
  classical
  have hR : (0:ℚ) < ∏ q ∈ n.primeFactors, (q:ℚ) := by
    apply Finset.prod_pos
    intro q hq
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have hPhi : (0:ℚ) < ∏ q ∈ n.primeFactors, ((q:ℚ) - 1) := by
    apply Finset.prod_pos
    intro q hq
    have h2 : (2:ℕ) ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have : (1:ℚ) < (q:ℚ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hp1 : (1:ℚ) < (p:ℚ) := by exact_mod_cast (by omega : 1 < p)
  have hlo := h_lower_n n hn hce
  have hhi := h_upper n hn hprim p hp
  have hepos : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have ha1 : 1 ≤ n.factorization p := hepos
  have hB := B_bound hp2 ha1 hfac hRp
  have hkey : (∏ q ∈ n.primeFactors, ((q:ℚ) / ((q:ℚ) - 1)))
      = (∏ q ∈ n.primeFactors, (q:ℚ)) / (∏ q ∈ n.primeFactors, ((q:ℚ) - 1)) := by
    rw [Finset.prod_div_distrib]
  rw [hkey] at hlo
  have hRcast : ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) = ∏ q ∈ n.primeFactors, (q:ℚ) := by
    push_cast; ring
  rw [hRcast] at hB
  have hmain : ((∏ q ∈ n.primeFactors, (q:ℚ)) / (∏ q ∈ n.primeFactors, ((q:ℚ) - 1))) *
      (1 - (n.primeFactors.card : ℚ) / (2 * (∏ q ∈ n.primeFactors, (q:ℚ))))
      < 2 + 2 * ((p:ℚ) - 1) / (∏ q ∈ n.primeFactors, (q:ℚ)) := lt_of_le_of_lt hlo (lt_of_lt_of_le hhi hB)
  exact delta_algebra hR hPhi hp1 hmain

/-- 奇数素因子的个数 ≤ 2 时，H = ∏p/(p-1) < 2（故非亏性强制 k ≥ 3）。 -/
theorem H_lt_two_of_card_le_two (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hodd : ∀ p ∈ s, p ≠ 2) (hc : s.card ≤ 2) :
    ∏ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1)) < 2 := by
  classical
  have h3N : ∀ p ∈ s, 3 ≤ p := by
    intro p hps
    have h2 : 2 ≤ p := (hp p hps).two_le
    have hne : p ≠ 2 := hodd p hps
    omega
  have h5N : ∀ p ∈ s, 3 < p → 5 ≤ p := by
    intro p hps h3
    have hp2 : p.Prime := hp p hps
    have h4 : p ≠ 4 := by
      intro h
      rw [h] at hp2
      exact absurd hp2 (by decide)
    omega
  have hf3 : ∀ p ∈ s, ((p:ℚ) / ((p:ℚ) - 1)) ≤ 3/2 := by
    intro p hps
    have h3 : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast h3N p hps
    have h1 : (0:ℚ) < (p:ℚ) - 1 := by linarith
    rw [div_le_iff₀ h1]
    linarith
  have hf5 : ∀ p ∈ s, 3 < p → ((p:ℚ) / ((p:ℚ) - 1)) ≤ 5/4 := by
    intro p hps h3
    have h5 : (5:ℚ) ≤ (p:ℚ) := by exact_mod_cast h5N p hps h3
    have h1 : (0:ℚ) < (p:ℚ) - 1 := by linarith
    rw [div_le_iff₀ h1]
    linarith
  interval_cases hcard : s.card
  · have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    simp [hs]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.prod_singleton]
    have := hf3 a (Finset.mem_singleton_self a)
    linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.prod_insert (by simp [hab]), Finset.prod_singleton]
    have ha_mem : a ∈ ({a, b} : Finset ℕ) := Finset.mem_insert_self a {b}
    have hb_mem : b ∈ ({a, b} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha3N : 3 ≤ a := h3N a ha_mem
    have hb3N : 3 ≤ b := h3N b hb_mem
    have haP : ((a:ℚ) / ((a:ℚ) - 1)) ≤ 3/2 := hf3 a ha_mem
    have hbP : ((b:ℚ) / ((b:ℚ) - 1)) ≤ 3/2 := hf3 b hb_mem
    have ha3 : (3:ℚ) ≤ (a:ℚ) := by exact_mod_cast h3N a ha_mem
    have hb3 : (3:ℚ) ≤ (b:ℚ) := by exact_mod_cast h3N b hb_mem
    have hposa : (0:ℚ) < (a:ℚ) / ((a:ℚ) - 1) := div_pos (by linarith) (by linarith)
    have hposb : (0:ℚ) < (b:ℚ) / ((b:ℚ) - 1) := div_pos (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hab with h | h
    · have hb5 : ((b:ℚ) / ((b:ℚ) - 1)) ≤ 5/4 := hf5 b hb_mem (by omega)
      calc ((a:ℚ) / ((a:ℚ) - 1)) * ((b:ℚ) / ((b:ℚ) - 1))
          ≤ (3/2) * (5/4) := mul_le_mul haP hb5 (le_of_lt hposb) (by norm_num)
        _ < 2 := by norm_num
    · have ha5 : ((a:ℚ) / ((a:ℚ) - 1)) ≤ 5/4 := hf5 a ha_mem (by omega)
      calc ((a:ℚ) / ((a:ℚ) - 1)) * ((b:ℚ) / ((b:ℚ) - 1))
          = ((b:ℚ) / ((b:ℚ) - 1)) * ((a:ℚ) / ((a:ℚ) - 1)) := by ring
        _ ≤ (3/2) * (5/4) := mul_le_mul hbP ha5 (le_of_lt hposa) (by norm_num)
        _ < 2 := by norm_num

/-- 因子非负。 -/
theorem f_nonneg {p : ℕ} (h3 : 3 ≤ p) : (0:ℚ) ≤ (p:ℚ) / ((p:ℚ) - 1) := by
  have h1 : (0:ℚ) < (p:ℚ) - 1 := by
    have : (3:ℚ) ≤ (p:ℚ) := by exact_mod_cast h3
    linarith
  exact div_nonneg (by linarith) (le_of_lt h1)

/-- p ≥ 7 时的界。 -/
theorem f_le_seven {p : ℕ} (h : 7 ≤ p) : ((p:ℚ) / ((p:ℚ) - 1)) ≤ 7/6 := by
  have hp : (7:ℚ) ≤ (p:ℚ) := by exact_mod_cast h
  have h1 : (0:ℚ) < (p:ℚ) - 1 := by linarith
  rw [div_le_iff₀ h1]
  linarith

/-- p ≥ 11 时的界。 -/
theorem f_le_eleven {p : ℕ} (h : 11 ≤ p) : ((p:ℚ) / ((p:ℚ) - 1)) ≤ 11/10 := by
  have hp : (11:ℚ) ≤ (p:ℚ) := by exact_mod_cast h
  have h1 : (0:ℚ) < (p:ℚ) - 1 := by linarith
  rw [div_le_iff₀ h1]
  linarith

/-- 两个 ≥ 7 的互异素数，其 f 乘积 ≤ (7/6)(11/10)。 -/
theorem f_pair_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp7 : 7 ≤ p) (hq7 : 7 ≤ q) :
    ((p:ℚ) / ((p:ℚ) - 1)) * ((q:ℚ) / ((q:ℚ) - 1)) ≤ (7/6) * (11/10) := by
  have hpn : (0:ℚ) ≤ (p:ℚ) / ((p:ℚ) - 1) := f_nonneg (by omega)
  have hqn : (0:ℚ) ≤ (q:ℚ) / ((q:ℚ) - 1) := f_nonneg (by omega)
  rcases lt_or_gt_of_ne hpq with h | h
  · have hq8 : 8 ≤ q := by omega
    have hq11 : 11 ≤ q := by
      by_contra hlt
      push Not at hlt
      interval_cases q <;> norm_num at hq
    exact mul_le_mul (f_le_seven hp7) (f_le_eleven hq11) hqn (by norm_num)
  · have hp8 : 8 ≤ p := by omega
    have hp11 : 11 ≤ p := by
      by_contra hlt
      push Not at hlt
      interval_cases p <;> norm_num at hp
    rw [mul_comm]
    exact mul_le_mul (f_le_seven hq7) (f_le_eleven hp11) hpn (by norm_num)

/-- p ≥ 5 时的界。 -/
theorem f_le_five {p : ℕ} (h : 5 ≤ p) : ((p:ℚ) / ((p:ℚ) - 1)) ≤ 5/4 := by
  have hp : (5:ℚ) ≤ (p:ℚ) := by exact_mod_cast h
  have h1 : (0:ℚ) < (p:ℚ) - 1 := by linarith
  rw [div_le_iff₀ h1]
  linarith

/-- 若每项 ≤ c 且非负，则乘积 ≤ c^card。 -/
theorem prod_le_pow {s : Finset ℕ} {f : ℕ → ℚ} {c : ℚ} (hc0 : 0 ≤ c)
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h : ∀ p ∈ s, f p ≤ c) :
    ∏ p ∈ s, f p ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h0' : ∀ p ∈ t, 0 ≤ f p := fun p hp' => h0 p (Finset.mem_insert_of_mem hp')
    have h' : ∀ p ∈ t, f p ≤ c := fun p hp' => h p (Finset.mem_insert_of_mem hp')
    have ih' : ∏ p ∈ t, f p ≤ c ^ t.card := ih h0' h'
    have ha1 : f a ≤ c := h a (Finset.mem_insert_self a t)
    calc f a * ∏ p ∈ t, f p ≤ c * c ^ t.card :=
          mul_le_mul ha1 ih' (Finset.prod_nonneg h0') hc0
      _ = c ^ t.card * c := by ring
      _ = c ^ (t.card + 1) := by rw [pow_succ]

/-- 乘积拆分：∏_s f = f a · ∏_{s.erase a} f。 -/
theorem prod_split {s : Finset ℕ} {f : ℕ → ℚ} {a : ℕ} (ha : a ∈ s) :
    ∏ x ∈ s, f x = f a * ∏ x ∈ s.erase a, f x := by
  conv_lhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (Finset.notMem_erase a s)]

/-- 奇数素数 p ∉ {2,3} 且 p ≥ 3 ⇒ p ≥ 5。 -/
theorem five_le_of_prime {p : ℕ} (hp : p.Prime) (_h2 : p ≠ 2) (h3 : p ≠ 3) (h3m : 3 ≤ p) : 5 ≤ p := by
  have h4 : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
  omega

/-- 奇数素数 p ∉ {2,3,5} ⇒ p ≥ 7。 -/
theorem seven_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  have h4 : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
  have h6 : p ≠ 6 := by intro h; rw [h] at hp; exact absurd hp (by decide)
  have := hp.two_le
  omega

/-- 非空集合上每项非负且严格小于 1，则乘积严格小于 1。 -/
theorem prod_lt_one_of_nonempty {s : Finset ℕ} {f : ℕ → ℚ} (hne : s.Nonempty)
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h1 : ∀ p ∈ s, f p < 1) : ∏ p ∈ s, f p < 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd rfl hne.ne_empty
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    by_cases ht : t.Nonempty
    · have ih' : ∏ p ∈ t, f p < 1 :=
        ih ht (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
          (fun p hp => h1 p (Finset.mem_insert_of_mem hp))
      have h2 : 0 ≤ ∏ p ∈ t, f p :=
        Finset.prod_nonneg (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
      have h3 : f a < 1 := h1 a (Finset.mem_insert_self a t)
      have h4 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      rw [ht]
      simp only [Finset.prod_empty, mul_one]
      exact h1 a (Finset.mem_insert_self a t)

/-- 裂项乘积：∏_{i < m} (p + i) / (p + i - 1) = (p + m - 1) / (p - 1)。 -/
theorem telescoping_prod {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∏ i ∈ Finset.range m, (((p + i : ℕ) : ℚ) / (((p + i : ℕ) : ℚ) - 1))
      = (((p + m : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) := by
  induction m with
  | zero =>
    have hp1 : ((p : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      linarith
    simp [div_self hp1]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hpk : ((p + k : ℕ) : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ ((p + k : ℕ) : ℚ) := by
        have h2 : 2 ≤ p + k := by omega
        exact_mod_cast h2
      linarith
    have hp1 : ((p : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      linarith
    have hcast : ((p + (k + 1) : ℕ) : ℚ) - 1 = ((p + k : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast]
    field_simp

/-- 严格上界：n ≥ 2 时丰度数严格小于 H(n) = ∏ p/(p-1)。 -/
theorem h_lt_H (n : ℕ) (hn : 2 ≤ n) :
    (((n.divisors.sum id : ℕ)) : ℚ) / (n : ℚ)
      < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩⟩
  have hrew := h_eq n.primeFactors n.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [← Nat.prod_primeFactors_pow_factorization hn0] at hrew
  rw [hrew]
  have hHpos : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_pos (by linarith) (by linarith)
  have hprod_lt : ∏ p ∈ n.primeFactors,
      (((p : ℚ) ^ (n.factorization p + 1) - 1) / ((p : ℚ) ^ (n.factorization p + 1))) < 1 := by
    refine prod_lt_one_of_nonempty hne ?_ ?_
    · intro p hp
      have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hpow : (1 : ℚ) < (p : ℚ) ^ (n.factorization p + 1) :=
        one_lt_pow₀ hp1 (Nat.succ_ne_zero _)
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have hpow : (0 : ℚ) < (p : ℚ) ^ (n.factorization p + 1) := pow_pos hp0 _
      rw [div_lt_one hpow]
      linarith
  have hstep : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) *
        ∏ p ∈ n.primeFactors,
          (((p : ℚ) ^ (n.factorization p + 1) - 1) / ((p : ℚ) ^ (n.factorization p + 1)))
      < (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) * 1 :=
    mul_lt_mul_of_pos_left hprod_lt hHpos
  rw [mul_one] at hstep
  exact hstep

/-- 逐项 ≤ 时的乘积单调性（自写，避免 MulLeftMono 依赖）。 -/
private theorem prod_le_prod_nonneg {α : Type*} {s : Finset α} {f g : α → ℚ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0' : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h' : ∀ i ∈ t, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ih' := ih h0' h'
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ g a := h a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg h0'
    have hta : 0 ≤ g a := le_trans ha0 ha1
    exact mul_le_mul ha1 ih' ht0 hta

/-- f(x) = x/(x-1) 在 [2,∞) 上单调递减。 -/
private theorem f_antitone {x y : ℚ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    x / (x - 1) ≤ y / (y - 1) := by
  have hx : 2 ≤ x := le_trans hy hxy
  have hx1 : (0 : ℚ) < x - 1 := by linarith
  have hy1 : (0 : ℚ) < y - 1 := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

set_option maxHeartbeats 2000000 in
/-- Servais 定理：非亏数 n 的最小素因子不超过其不同素因子个数。 -/
theorem min_prime_le_card (n : ℕ) (hn : 0 < n) (hnd : 2 * n ≤ n.divisors.sum id)
    (hne : n.primeFactors.Nonempty) :
    n.primeFactors.min' hne ≤ n.primeFactors.card := by
  classical
  set s := n.primeFactors
  set k := s.card with hk
  set p1 := s.min' hne
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      norm_num at hnd
    · exact h
  have hHgt : (2 : ℚ) < ∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h2 : (2 : ℚ) ≤ ((n.divisors.sum id : ℕ) : ℚ) / (n : ℚ) := by
      have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn0]
      exact_mod_cast hnd
    exact lt_of_le_of_lt h2 (h_lt_H n hn2)
  have hkpos : 0 < k := Finset.card_pos.mpr hne
  have : NeZero k := ⟨hkpos.ne'⟩
  have hp1mem : p1 ∈ s := Finset.min'_mem s hne
  have hp1two : 2 ≤ p1 := (Nat.prime_of_mem_primeFactors hp1mem).two_le
  set e := s.orderEmbOfFin hk.symm with he
  have he_mem : ∀ i : Fin k, e i ∈ s := fun i => Finset.orderEmbOfFin_mem s hk.symm i
  have he0 : e ⟨0, hkpos⟩ = p1 := by
    apply le_antisymm
    · have hrange : p1 ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hp1mem
      obtain ⟨j, hj⟩ := hrange
      calc e ⟨0, hkpos⟩ ≤ e j := e.monotone (Fin.zero_le j)
        _ = p1 := hj
    · exact Finset.min'_le s _ (he_mem ⟨0, hkpos⟩)
  have hadd : ∀ (i : ℕ) (hi : i < k), p1 + i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : (⟨0, hi⟩ : Fin k) = ⟨0, hkpos⟩ := Fin.ext rfl
      rw [h0, he0]
      omega
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have h1 : p1 + j ≤ e ⟨j, hj'⟩ := ih hj'
      have h2 : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Nat.lt_succ_self j)
      have h3 : p1 + (j + 1) = p1 + j + 1 := by ring
      rw [h3]
      omega
  have hprod_eq : ∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1)) = ∏ i : Fin k, ((e i : ℚ) / ((e i : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun (i : Fin k) (_ : i ∈ Finset.univ) => e i) ?_ ?_ ?_ ?_
    · intro i _
      exact he_mem i
    · intro i _ j _ hij
      exact e.injective hij
    · intro p hp
      have hrange : p ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hp
      obtain ⟨i, hi⟩ := hrange
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _
      rfl
  have hprod_le : ∏ i : Fin k, ((e i : ℚ) / ((e i : ℚ) - 1))
      ≤ ∏ i ∈ Finset.range k, (((p1 + i : ℕ) : ℚ) / (((p1 + i : ℕ) : ℚ) - 1)) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun i => (((p1 + i : ℕ) : ℚ) / (((p1 + i : ℕ) : ℚ) - 1))) k]
    refine prod_le_prod_nonneg ?_ ?_
    · intro i _
      have h2 : 2 ≤ e i := (Nat.prime_of_mem_primeFactors (he_mem i)).two_le
      have h2q : (2 : ℚ) ≤ (e i : ℚ) := by exact_mod_cast h2
      exact div_nonneg (by linarith) (by linarith)
    · intro i _
      have hge : p1 + i.val ≤ e i := hadd i.val i.isLt
      have h2 : 2 ≤ p1 + i.val := by omega
      have h2q : (2 : ℚ) ≤ (e i : ℚ) := by
        have : 2 ≤ e i := (Nat.prime_of_mem_primeFactors (he_mem i)).two_le
        exact_mod_cast this
      have h2q' : (2 : ℚ) ≤ ((p1 + i.val : ℕ) : ℚ) := by exact_mod_cast h2
      have hle : ((p1 + i.val : ℕ) : ℚ) ≤ (e i : ℚ) := by exact_mod_cast hge
      exact f_antitone h2q' hle
  have hHle : ∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1))
      ≤ (((p1 + k : ℕ) : ℚ) - 1) / ((p1 : ℚ) - 1) := by
    rw [hprod_eq]
    exact le_trans hprod_le (le_of_eq (telescoping_prod hp1two k))
  by_contra hlt
  push Not at hlt
  have h1 : (0 : ℚ) < (p1 : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hp1two
    linarith
  have hkey : (2 : ℚ) < (((p1 + k : ℕ) : ℚ) - 1) / ((p1 : ℚ) - 1) := lt_of_lt_of_le hHgt hHle
  rw [lt_div_iff₀ h1] at hkey
  have hq : (p1 : ℚ) - 1 < (k : ℚ) := by
    push_cast at hkey
    linarith
  have hq2 : (p1 : ℚ) < (k : ℚ) + 1 := by linarith
  have hnat : p1 < k + 1 := by exact_mod_cast hq2
  omega

set_option maxHeartbeats 2000000 in
/-- Zelinsky Theorem 2（偶数情形）：2 | n 时 2^(a+1) < 2·k·rad(n)。 -/
theorem zelinsky_thm2_even (n : ℕ) (hn : 0 < n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d)
    (h2 : 2 ∈ n.primeFactors) :
    2 ^ (n.factorization 2 + 1) < 2 * n.primeFactors.card * (∏ q ∈ n.primeFactors, q) := by
  classical
  set a := n.factorization 2 with ha
  have hapos : 0 < a :=
    (Nat.prime_two).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h2)
  have hne : n.primeFactors.Nonempty := ⟨2, h2⟩
  have hRpos : 0 < ∏ r ∈ n.primeFactors, r :=
    Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors hr).pos
  have hex : ∃ q ∈ n.primeFactors, q ≠ 2 := by
    by_contra hall
    push Not at hall
    have hsub : n.primeFactors ⊆ {2} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
    have hle : n.primeFactors.card ≤ 1 := by
      have hc := Finset.card_le_card hsub
      simpa using hc
    have hmin2 : 2 ≤ n.primeFactors.min' hne :=
      (Nat.prime_of_mem_primeFactors (Finset.min'_mem _ hne)).two_le
    have hk1 : n.primeFactors.min' hne ≤ n.primeFactors.card := min_prime_le_card n hn hnd hne
    omega
  obtain ⟨q, hq_mem, hq_ne2⟩ := hex
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hcop : Nat.Coprime (2 ^ (a - 1)) q :=
    ((Nat.coprime_primes Nat.prime_two hqP).mpr (Ne.symm hq_ne2)).pow_left (a - 1)
  have h2a_dvd : 2 ^ a ∣ n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    exact Finset.dvd_prod_of_mem _ h2
  have h2dvd : 2 ^ (a - 1) ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le a 1)) h2a_dvd
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hd_dvd : 2 ^ (a - 1) * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2dvd hqdvd
  have hd_lt : 2 ^ (a - 1) * q < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd hn hd_dvd) with h | h
    · exact h
    · exfalso
      have h2a_dvd' : 2 ^ a ∣ 2 ^ (a - 1) * q := h ▸ h2a_dvd
      have hstep : 2 ^ a = 2 ^ (a - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hapos]
        rw [pow_succ]
      rw [hstep] at h2a_dvd'
      have hdiv : 2 ∣ q :=
        (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) (a - 1))).mp h2a_dvd'
      exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp hdiv).symm
  have hsig := hprim _ hd_dvd hd_lt
  rw [sigma_mul_coprime hcop] at hsig
  have hs2 : (2 ^ (a - 1)).divisors.sum id = 2 ^ a - 1 := by
    have h := sigma_prime_pow_mul (p := 2) (a := a - 1) Nat.prime_two
    rw [Nat.sub_add_cancel hapos] at h
    have h21 : (2:ℕ) - 1 = 1 := by norm_num
    rw [h21, mul_one] at h
    exact h
  have hsq : q.divisors.sum id = q + 1 := by
    have h := sigma_prime_pow_mul (p := q) (a := 1) hqP
    rw [pow_one] at h
    have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hqP.one_lt
    have h2' : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have hsq : q ^ 2 - 1 ^ 2 = (q + 1) * (q - 1) := Nat.sq_sub_sq q 1
      simpa using hsq
    rw [h2'] at h
    exact Nat.eq_of_mul_eq_mul_right hq1 h
  rw [hs2, hsq] at hsig
  have h2a_le_q : 2 ^ a ≤ q := by
    have hpow : 2 * (2 ^ (a - 1) * q) = 2 ^ a * q := by
      have hstep : 2 * 2 ^ (a - 1) = 2 ^ a := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hapos]
      calc 2 * (2 ^ (a - 1) * q) = (2 * 2 ^ (a - 1)) * q := by ring
        _ = 2 ^ a * q := by rw [hstep]
    rw [hpow] at hsig
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    zify [h1] at hsig
    nlinarith
  have h2q_le_R : 2 * q ≤ ∏ r ∈ n.primeFactors, r := by
    have h2d : 2 ∣ ∏ r ∈ n.primeFactors, r := Finset.dvd_prod_of_mem _ h2
    have hqd : q ∣ ∏ r ∈ n.primeFactors, r := Finset.dvd_prod_of_mem _ hq_mem
    have hcop2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqP).mpr (Ne.symm hq_ne2)
    have hprod : 2 * q ∣ ∏ r ∈ n.primeFactors, r := hcop2.mul_dvd_of_dvd_of_dvd h2d hqd
    exact Nat.le_of_dvd hRpos hprod
  have hk1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hne
  calc 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
    _ ≤ 2 * q := Nat.mul_le_mul_left 2 h2a_le_q
    _ ≤ ∏ r ∈ n.primeFactors, r := h2q_le_R
    _ < 2 * n.primeFactors.card * (∏ r ∈ n.primeFactors, r) := by nlinarith

/-- 乘积的商等于商的乘积。 -/
theorem prod_div_prod {s : Finset ℕ} {f g : ℕ → ℚ} (h : ∀ x ∈ s, g x ≠ 0) :
    ∏ x ∈ s, (f x / g x) = (∏ x ∈ s, f x) / (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have h' : ∀ x ∈ t, g x ≠ 0 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [ih h']
    have ha0 : g a ≠ 0 := h a (Finset.mem_insert_self a t)
    have ht0 : (∏ x ∈ t, g x) ≠ 0 := Finset.prod_ne_zero_iff.mpr h'
    field_simp

set_option maxHeartbeats 2000000 in
/-- Zelinsky Theorem 2（主定理）：本原非亏数必有 p^(a+1) < 2k·rad(n)。 -/
theorem zelinsky_theorem_2 (n : ℕ) (hn : 0 < n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * n.primeFactors.card * (∏ q ∈ n.primeFactors, q) := by
  classical
  by_cases h2 : 2 ∈ n.primeFactors
  · exact ⟨2, h2, zelinsky_thm2_even n hn hnd hprim h2⟩
  · set s := n.primeFactors with hs
    set k := s.card with hkdef
    set R := ∏ q ∈ s, q with hRdef
    set Phi := ∏ q ∈ s, (q - 1) with hPhidef
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n
        norm_num at hnd
      · exact h
    have hne : s.Nonempty := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩⟩
    have hkpos : 0 < k := Finset.card_pos.mpr hne
    have hRpos : 0 < R := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    have hPhipos : 0 < Phi :=
      Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
    set p1 := s.min' hne with hp1def
    have hp1mem : p1 ∈ s := Finset.min'_mem s hne
    have hp1P : p1.Prime := Nat.prime_of_mem_primeFactors hp1mem
    have hp1ne2 : p1 ≠ 2 := fun h => h2 (h ▸ hp1mem)
    have hp1ge3 : 3 ≤ p1 := by have := hp1P.two_le; omega
    have hp1lek : p1 ≤ k := min_prime_le_card n hn hnd hne
    have hp1leR : p1 ≤ R := Nat.le_of_dvd hRpos (Finset.dvd_prod_of_mem _ hp1mem)
    -- ℚ 形式的基本量
    have hRq : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hRpos
    have hPhiq : (0 : ℚ) < (Phi : ℚ) := by exact_mod_cast hPhipos
    have hcastPhi : ∏ p ∈ s, ((p : ℚ) - 1) = (Phi : ℚ) := by
      rw [hPhidef]
      push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    have hcastR : ∏ p ∈ s, (p : ℚ) = (R : ℚ) := by
      rw [hRdef]
      push_cast
      rfl
    have hHcast : ∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1)) = (R : ℚ) / (Phi : ℚ) := by
      rw [prod_div_prod]
      · rw [hcastR, hcastPhi]
      · intro p hp
        have h2p : (2 : ℚ) ≤ (p : ℚ) := by
          have := (Nat.prime_of_mem_primeFactors hp).two_le
          exact_mod_cast this
        linarith
    -- H > 2
    have hHgt : (2 : ℚ) < (R : ℚ) / (Phi : ℚ) := by
      have hnn : (2 : ℚ) ≤ ((n.divisors.sum id : ℕ) : ℚ) / (n : ℚ) := by
        have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
        rw [le_div_iff₀ hn0]
        exact_mod_cast hnd
      have hlt := h_lt_H n hn2
      rw [hHcast] at hlt
      linarith
    -- 2Φ + 1 ≤ R
    have h2Phi1 : 2 * Phi + 1 ≤ R := by
      have hq : (2 : ℚ) * (Phi : ℚ) < (R : ℚ) := by
        rw [lt_div_iff₀ hPhiq] at hHgt
        linarith
      have hnat : 2 * Phi < R := by exact_mod_cast hq
      omega
    -- 反设：所有 p^(a+1) ≥ 2kR
    by_contra hno
    push Not at hno
    have hno' : ∀ p ∈ s, 2 * k * R ≤ p ^ (n.factorization p + 1) := hno
    -- Σ u_p ≤ 1/(2R)
    have hsum_le : ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / (2 * (R : ℚ)) := by
      have hb : ∀ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / (2 * (k : ℚ) * (R : ℚ)) := by
        intro p hp
        have hp0 : (0 : ℚ) < (p : ℚ) := by
          have := (Nat.prime_of_mem_primeFactors hp).pos
          exact_mod_cast this
        have h1 : (0 : ℚ) < (p : ℚ) ^ (n.factorization p + 1) := pow_pos hp0 _
        have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkpos
        have h2q : (0 : ℚ) < 2 * (k : ℚ) * (R : ℚ) := by positivity
        have hge : 2 * (k : ℚ) * (R : ℚ) ≤ (p : ℚ) ^ (n.factorization p + 1) := by
          have := hno' p hp
          exact_mod_cast this
        rw [one_div]
        exact (inv_le_inv₀ h1 h2q).mpr hge
      have hconst : ∑ p ∈ s, (1 / (2 * (k : ℚ) * (R : ℚ))) = (k : ℚ) * (1 / (2 * (k : ℚ) * (R : ℚ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹
          ≤ ∑ p ∈ s, (1 / (2 * (k : ℚ) * (R : ℚ))) := Finset.sum_le_sum hb
        _ = (k : ℚ) * (1 / (2 * (k : ℚ) * (R : ℚ))) := hconst
        _ = 1 / (2 * (R : ℚ)) := by
            have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hkpos.ne'
            field_simp
    -- 下界：h(n) > 2 + 1/R
    have hlo : (2 : ℚ) + 1 / (R : ℚ) < ((n.divisors.sum id : ℕ) : ℚ) / (n : ℚ) := by
      have heq := h_eq s n.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at heq
      rw [heq]
      have hterm : ∏ p ∈ s, (((p : ℚ) ^ (n.factorization p + 1) - 1) / ((p : ℚ) ^ (n.factorization p + 1)))
          = ∏ p ∈ s, (1 - ((p : ℚ) ^ (n.factorization p + 1))⁻¹) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp0 : (0 : ℚ) < (p : ℚ) := by
          have := (Nat.prime_of_mem_primeFactors hp).pos
          exact_mod_cast this
        have hpow : (0 : ℚ) < (p : ℚ) ^ (n.factorization p + 1) := pow_pos hp0 _
        field_simp
      rw [hterm]
      have hbern : 1 - ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹
          ≤ ∏ p ∈ s, (1 - ((p : ℚ) ^ (n.factorization p + 1))⁻¹) := by
        refine prod_one_sub_ge s (fun p => ((p : ℚ) ^ (n.factorization p + 1))⁻¹) ?_ ?_
        · intro p hp; positivity
        · intro p hp
          have hp1 : (1 : ℚ) < (p : ℚ) := by
            have := (Nat.prime_of_mem_primeFactors hp).one_lt
            exact_mod_cast this
          have hpow : (1 : ℚ) < (p : ℚ) ^ (n.factorization p + 1) :=
            one_lt_pow₀ hp1 (Nat.succ_ne_zero _)
          rw [inv_le_one₀ (by linarith)]
          exact le_of_lt hpow
      have hRPhi : (0 : ℚ) ≤ (R : ℚ) / (Phi : ℚ) := le_of_lt (div_pos hRq hPhiq)
      have hstep1 : ((R : ℚ) / (Phi : ℚ)) * (1 - 1 / (2 * (R : ℚ)))
          ≤ ((R : ℚ) / (Phi : ℚ)) * (1 - ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ hRPhi
        linarith
      have hstep2 : ((R : ℚ) / (Phi : ℚ)) * (1 - ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹)
          ≤ ((R : ℚ) / (Phi : ℚ)) * ∏ p ∈ s, (1 - ((p : ℚ) ^ (n.factorization p + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hbern hRPhi
      have hstrict : (2 : ℚ) + 1 / (R : ℚ)
          < ((R : ℚ) / (Phi : ℚ)) * (1 - 1 / (2 * (R : ℚ))) := by
        have hgap : (2 : ℚ) * (Phi : ℚ) + 1 ≤ (R : ℚ) := by exact_mod_cast h2Phi1
        field_simp
        nlinarith [hgap, hRq, hPhiq]
      rw [hHcast]
      calc (2 : ℚ) + 1 / (R : ℚ) < ((R : ℚ) / (Phi : ℚ)) * (1 - 1 / (2 * (R : ℚ))) := hstrict
        _ ≤ ((R : ℚ) / (Phi : ℚ)) * (1 - ∑ p ∈ s, ((p : ℚ) ^ (n.factorization p + 1))⁻¹) := hstep1
        _ ≤ ((R : ℚ) / (Phi : ℚ)) * ∏ p ∈ s, (1 - ((p : ℚ) ^ (n.factorization p + 1))⁻¹) := hstep2
    -- 上界：h(n) < 2 + 1/R
    have hhi : ((n.divisors.sum id : ℕ) : ℚ) / (n : ℚ) < (2 : ℚ) + 1 / (R : ℚ) := by
      have hu := h_upper n hn hprim p1 hp1mem
      have ha1 : 0 < n.factorization p1 :=
        hp1P.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp1mem)
      have hp1q : (3 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hp1ge3
      have hpa : (1 : ℚ) < (p1 : ℚ) ^ n.factorization p1 :=
        one_lt_pow₀ (by linarith) ha1.ne'
      have hce1 : 2 * (k : ℚ) * (R : ℚ) ≤ (p1 : ℚ) ^ (n.factorization p1 + 1) := by
        have := hno' p1 hp1mem
        exact_mod_cast this
      have hp1kq : (p1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hp1lek
      have hp1Rq : (p1 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hp1leR
      have hkey : 2 * (((p1 : ℚ) ^ (n.factorization p1 + 1) - 1)
          / ((p1 : ℚ) * ((p1 : ℚ) ^ n.factorization p1 - 1))) ≤ (2 : ℚ) + 1 / (R : ℚ) := by
        have hden : (0 : ℚ) < (p1 : ℚ) * ((p1 : ℚ) ^ n.factorization p1 - 1) := by nlinarith
        rw [← mul_div_assoc]
        rw [div_le_iff₀ hden]
        have hpow2 : (p1 : ℚ) ^ (n.factorization p1 + 1) = (p1 : ℚ) ^ n.factorization p1 * (p1 : ℚ) :=
          pow_succ _ _
        have hRne : (R : ℚ) ≠ 0 := ne_of_gt hRq
        field_simp
        nlinarith [hce1, hp1kq, hp1Rq, hpow2, hRq, hp1q, hpa]
      exact lt_of_lt_of_le hu hkey
    linarith

end SigmaAbundancyKit

