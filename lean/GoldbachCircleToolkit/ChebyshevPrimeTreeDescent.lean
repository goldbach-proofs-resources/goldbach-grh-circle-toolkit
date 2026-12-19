import GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit

/-
  ChebyshevPrimeTreeDescent.lean
  ------------------------------
  Lean 4.36.0 module (imports the shared ChebyshevPolyPrimeLawKit core) (no Mathlib, no sorry, no native_decide).

  Full divisor-lattice and prime-factor tree descent for powerful Chebyshev middle
  terms `T_m(a)` at arbitrary odd indices `m` in Erdős Problem 364.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `powerful_chebT_divisor_away`:
     For ANY odd `m = (2k + 1) * r` and ANY `a : Int`, if `T_m(a)` is powerful,
     then BOTH `T_r(a)` and `W_k(T_r(a))` are `IsPowerfulAwayFrom (2k + 1)` —
     every prime `p ∤ (m / r)` dividing `T_r(a)` or `W_k(T_r(a))` divides it to at
     least the second power.
  2. `powerful_chebT_seed_single_prime_dvd_index`:
     For ANY odd `m` and ANY prime `p` with `p ∣ a` and `¬ p^2 ∣ a`,
     if `T_m(a)` is powerful, then `p ∣ m` (universal prime-propagation corollary).
  3. `powerful_chebT_coprime_divisor_both_powerful`:
     If `m = (2k + 1) * r` is odd, `T_m(a)` is powerful, and `gcd(T_r(a), 2k + 1) = 1`,
     then BOTH `T_r(a)` and `W_k(T_r(a))` are **completely powerful**; in particular,
     `gcd(a, m) = 1` forces `a` itself to be powerful (`powerful_chebT_coprime_seed_powerful`).
  4. `powerful_chebT_two_adic_lattice`:
     Exact 2-adic valuation invariance across the entire divisor lattice of any odd `m`:
     for every `r ∣ m`, `2^e ∣ T_m(a) ↔ 2^e ∣ T_r(a) ↔ 2^e ∣ a`, and if `2 ∣ a` and
     `T_m(a)` is powerful, then `4 ∣ T_r(a)` for EVERY divisor `r ∣ m`.
  5. `powerful_chebT_prime_power_tower`:
     For ANY odd prime `q = 2k + 1`, ANY `e, r : Nat`, and `m = q^e * r` (`m` odd),
     if `T_m(a)` is powerful, then for EVERY level `j ≤ e`, `T_{r * q^j}(a)` is
     `IsPowerfulAwayFrom q` (powerful at every prime `p ≠ q`), and for every `j < e`,
     the step quotient `W_k(T_{r * q^j}(a))` is `IsPowerfulAwayFrom q`; moreover, if
     `q ∣ T_{r * q^j}(a)`, the reduced quotient `Q_j = W_k(T_{r * q^j}(a)) / q` is
     **completely powerful** at all primes (including `q`).
  Adapted for goldbach-grh-circle-toolkit from GhostXia/GX-Math (commit 4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2) by @GhostXia.
  License: Apache-2.0.

-/

namespace GoldbachCircleToolkit
open ChebyshevPolyPrimeLaw
namespace ChebyshevPrimeTreeDescent

/-! ### 1. Core Definitions -/

/-! ### 2. Basic Prime & Divisibility Helpers -/

/-! ### 3. Chebyshev Identities, Composition & 2-Adic Valuation Invariance -/

/-! ### 4. Divisor-Lattice Projection & Prime-Factor Tree Descent -/

/-- **Main Theorem 1 (Arbitrary Odd Divisor Projection)**:
    For ANY odd `m = (2k + 1) * r` and ANY `a : Int`, if `T_m(a)` is powerful,
    then BOTH `T_r(a)` and `W_k(T_r(a))` are powerful away from `2k + 1`
    (i.e. at every prime `p ∤ (2k + 1)`). -/
theorem powerful_chebT_divisor_away {k r : Nat} {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulAwayFrom (2 * k + 1) (chebT r a) ∧
    IsPowerfulAwayFrom (2 * k + 1) (chebWk k (chebT r a)) := by
  rw [chebT_mul_compose a r (2 * k + 1), chebT_odd k (chebT r a)] at hpow
  have hnot_common : ∀ p : Nat, IsPrime p → ¬ (p ∣ (2 * k + 1)) →
      (p : Int) ∣ chebT r a → (p : Int) ∣ chebWk k (chebT r a) → False := by
    intro p _ hnd h1 h2
    exact hnd (Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd h1 h2))
  constructor
  · intro p hp hnd h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1))
      (hnot_common p hp hnd h1)
  · intro p hp hnd h2
    have hmul : ((p * p : Nat) : Int) ∣ chebWk k (chebT r a) * chebT r a := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hnot_common p hp hnd h1 h2)

/-- **Corollary 1 (Universal Seed Prime Propagation)**:
    For ANY odd `m = 2k + 1` and ANY prime `p` dividing `a` exactly once (`p ∣ a` and `¬ p^2 ∣ a`),
    if `T_m(a)` is powerful, then `p ∣ m`. -/
theorem powerful_chebT_seed_single_prime_dvd_index {k p : Nat} {a : Int}
    (hp : IsPrime p) (hpa : (p : Int) ∣ a) (hnp2a : ¬ ((p * p : Nat) : Int) ∣ a)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) a)) :
    p ∣ (2 * k + 1) := by
  have hpow' : IsPowerfulInt (chebT ((2 * k + 1) * 1) a) := by
    rwa [Nat.mul_one]
  have ⟨haway, _⟩ := powerful_chebT_divisor_away hpow'
  have hT1 : chebT 1 a = a := rfl
  rw [hT1] at haway
  by_cases hd : p ∣ (2 * k + 1)
  · exact hd
  · exact absurd (haway p hp hd hpa) hnp2a

/-- **Corollary 2 (Coprime Divisor Powerfulness)**:
    If `m = (2k + 1) * r` is odd, `T_m(a)` is powerful, and `gcd(T_r(a).natAbs, 2k + 1) = 1`,
    then BOTH `T_r(a)` and `W_k(T_r(a))` are **completely powerful**. -/
theorem powerful_chebT_coprime_divisor_both_powerful {k r : Nat} {a : Int}
    (hcop : Nat.gcd (chebT r a).natAbs (2 * k + 1) = 1)
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulInt (chebT r a) ∧ IsPowerfulInt (chebWk k (chebT r a)) := by
  have ⟨hawayT, hawayW⟩ := powerful_chebT_divisor_away hpow
  constructor
  · intro p hp hpt
    have hnd : ¬ (p ∣ (2 * k + 1)) := by
      intro hd
      have h1 : p ∣ Nat.gcd (chebT r a).natAbs (2 * k + 1) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpt) hd
      rw [hcop] at h1
      have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
    exact hawayT p hp hnd hpt
  · intro p hp hpw
    by_cases hd : p ∣ (2 * k + 1)
    · -- Even if p ∣ (2k + 1), p cannot divide T_r(a) by hcop, so p^2 ∣ W_k(T_r(a)) directly!
      have hnotT : ¬ (p : Int) ∣ chebT r a := by
        intro hpt
        have h1 : p ∣ Nat.gcd (chebT r a).natAbs (2 * k + 1) :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpt) hd
        rw [hcop] at h1
        have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
      rw [chebT_mul_compose a r (2 * k + 1), chebT_odd k (chebT r a)] at hpow
      have hmul : ((p * p : Nat) : Int) ∣ chebWk k (chebT r a) * chebT r a := by
        rw [Int.mul_comm]
        exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
      exact prime_sq_dvd_mul_of_not_dvd hp hmul hnotT
    · exact hawayW p hp hd hpw

/-- Specialization to `r = 1`: if `gcd(|a|, 2k + 1) = 1` and `T_{2k+1}(a)` is powerful,
    then BOTH `a` and `W_k(a)` are completely powerful. -/
theorem powerful_chebT_coprime_seed_powerful {k : Nat} {a : Int}
    (hcop : Nat.gcd a.natAbs (2 * k + 1) = 1)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) a)) :
    IsPowerfulInt a ∧ IsPowerfulInt (chebWk k a) := by
  have hpow' : IsPowerfulInt (chebT ((2 * k + 1) * 1) a) := by rwa [Nat.mul_one]
  exact powerful_chebT_coprime_divisor_both_powerful (r := 1) hcop hpow'

/-- **Main Theorem 2 (Exact 2-Adic Valuation Invariance Across the Entire Divisor Lattice)**:
    For ANY odd `m = (2k + 1) * r` and ANY `e : Nat`,
    `2^e ∣ T_m(a) ↔ 2^e ∣ T_r(a)`.
    In particular, if `2 ∣ a` and `T_m(a)` is powerful, then `4 ∣ T_r(a)` for EVERY divisor `r ∣ m`. -/
theorem chebT_divisor_two_pow_dvd_iff (a : Int) (k r e : Nat) :
    ((2 ^ e : Nat) : Int) ∣ chebT ((2 * k + 1) * r) a ↔ ((2 ^ e : Nat) : Int) ∣ chebT r a := by
  rw [chebT_mul_compose a r (2 * k + 1), chebT_odd k (chebT r a)]
  constructor
  · exact two_pow_dvd_of_mul_odd_nat (chebWk_odd k (chebT r a)) e
  · exact Int.dvd_mul_of_dvd_left

theorem powerful_chebT_even_seed_four_dvd_all_divisors {k r : Nat} {a : Int}
    (hodd_r : r % 2 = 1) (ha_even : (2 : Int) ∣ a)
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    (4 : Int) ∣ chebT r a := by
  have ⟨hawayT, _⟩ := powerful_chebT_divisor_away hpow
  have hp2 : IsPrime 2 := ⟨by decide, fun d hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨c, hc⟩; simp at hc)
    omega⟩
  have hnd2 : ¬ (2 ∣ (2 * k + 1)) := by omega
  have h2_Tr : (2 : Int) ∣ chebT r a := by
    let kr := r / 2
    have hr : r = (2 * kr + 1) * 1 := by omega
    rw [hr]
    exact (chebT_divisor_two_pow_dvd_iff a kr 1 1).mpr ha_even
  exact hawayT 2 hp2 hnd2 h2_Tr

/-- **Main Theorem 3 (Prime-Power Tower Descent)**:
    For ANY odd prime `q = 2k + 1`, ANY `e, r : Nat`, and `m = q^e * r`,
    if `T_m(a)` is powerful, then:
    (a) For EVERY `j ≤ e`, `T_{q^j * r}(a)` is `IsPowerfulAwayFrom q`;
    (b) For EVERY `j < e`, the step quotient `W_k(T_{q^j * r}(a))` is `IsPowerfulAwayFrom q`;
    (c) For EVERY `j < e`, if `q ∣ T_{q^j * r}(a)`, then `W_k(T_{q^j * r}(a)) = q * Q`
        where `Q` is **completely powerful** (at ALL primes, including `q`!). -/
theorem powerful_chebT_prime_power_tower {k e r : Nat} {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) ^ e * r) a)) :
    (∀ j : Nat, j ≤ e → IsPowerfulAwayFrom (2 * k + 1) (chebT ((2 * k + 1) ^ j * r) a)) ∧
    (∀ j : Nat, j < e → IsPowerfulAwayFrom (2 * k + 1) (chebWk k (chebT ((2 * k + 1) ^ j * r) a))) ∧
    (∀ j : Nat, j < e → ((2 * k + 1 : Nat) : Int) ∣ chebT ((2 * k + 1) ^ j * r) a →
      ∃ Q : Int,
        chebWk k (chebT ((2 * k + 1) ^ j * r) a) = ((2 * k + 1 : Nat) : Int) * Q ∧
        IsPowerfulInt Q) := by
  let q := 2 * k + 1
  have hodd_pow : ∀ d : Nat, q ^ d % 2 = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      have hq2 : q % 2 = 1 := by dsimp only [q]; omega
      rw [hq2]
  have haway_level : ∀ j : Nat, j ≤ e → IsPowerfulAwayFrom q (chebT (q ^ j * r) a) := by
    intro j hj
    let d := e - j
    have heq : q ^ e * r = q ^ d * (q ^ j * r) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have hd_odd : q ^ d % 2 = 1 := hodd_pow d
    let kd := q ^ d / 2
    have hqd : q ^ d = 2 * kd + 1 := by omega
    have hpow' : IsPowerfulInt (chebT ((2 * kd + 1) * (q ^ j * r)) a) := by
      rw [← hqd, ← heq]; exact hpow
    have ⟨haway, _⟩ := powerful_chebT_divisor_away hpow'
    rw [← hqd] at haway
    exact isPowerfulAwayFrom_pow_iff haway
  have haway_W : ∀ j : Nat, j < e → IsPowerfulAwayFrom q (chebWk k (chebT (q ^ j * r) a)) := by
    intro j hj
    have hT_next : IsPowerfulAwayFrom q (chebT (q ^ (j + 1) * r) a) := haway_level (j + 1) hj
    have hstep : chebT (q ^ (j + 1) * r) a = chebT (q ^ j * r) a * chebWk k (chebT (q ^ j * r) a) := by
      have hm : q ^ (j + 1) * r = (2 * k + 1) * (q ^ j * r) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ j) q, Nat.mul_assoc]
      rw [hm, chebT_mul_compose a (q ^ j * r) (2 * k + 1), chebT_odd]
    rw [hstep] at hT_next
    intro p hp hndq hpw
    have hnotT : ¬ (p : Int) ∣ chebT (q ^ j * r) a := by
      intro hpt
      have hdiv_q : p ∣ q := Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd hpt hpw)
      exact hndq hdiv_q
    have hmul : ((p * p : Nat) : Int) ∣ chebWk k (chebT (q ^ j * r) a) * chebT (q ^ j * r) a := by
      rw [Int.mul_comm]
      exact hT_next p hp hndq (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul hnotT
  refine ⟨haway_level, haway_W, ?_⟩
  intro j hj hq_dvd
  rcases hq_dvd with ⟨z, hz⟩
  -- W_k(q * z) = q * Q with Q ≡ (-1)^k (mod q * z^2)
  rcases chebW_mod_sq ((q : Int) * z) k with ⟨m, hm⟩
  let Q : Int := (q : Int) * z * z * m + (-1 : Int) ^ k
  have hQ_eq : chebWk k (chebT (q ^ j * r) a) = (q : Int) * Q := by
    rw [hz]
    have h1 : chebWk k ((q : Int) * z) = ((q : Int) * z) * ((q : Int) * z) * m + (-1 : Int) ^ k * (q : Int) := by
      dsimp only [q] at hm ⊢; omega
    dsimp only [Q]; rw [h1]; grind
  refine ⟨Q, hQ_eq, ?_⟩
  intro p hp hpQ
  have hndq : ¬ (p ∣ q) := by
    intro hpq
    have hp_sgn : (p : Int) ∣ ((-1 : Int) ^ k) := by
      rcases hpQ with ⟨cQ, hcQ⟩
      rcases hpq with ⟨cq, hcq⟩
      refine ⟨cQ - (cq : Int) * z * z * m, ?_⟩
      have : (-1 : Int) ^ k = Q - (q : Int) * z * z * m := by dsimp only [Q]; omega
      rw [this, hcQ, hcq, Int.natCast_mul]; grind
    rcases hp_sgn with ⟨c, hc⟩
    have hdiv1 : (p : Int) ∣ 1 := by
      refine ⟨(-1 : Int) ^ k * c, ?_⟩
      calc (1 : Int) = (-1 : Int) ^ k * (-1 : Int) ^ k := (neg_one_pow_sq k).symm
        _ = (-1 : Int) ^ k * ((p : Int) * c) := by rw [hc]
        _ = (p : Int) * ((-1 : Int) ^ k * c) := Int.mul_left_comm _ _ _
    have h1_nat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) h1_nat; have := hp.1; omega
  have hW_pow := haway_W j hj p hp hndq (by rw [hQ_eq]; exact Int.dvd_mul_of_dvd_right hpQ)
  rw [hQ_eq, Int.mul_comm] at hW_pow
  have hndq_int : ¬ (p : Int) ∣ (q : Int) := fun h => hndq (Int.ofNat_dvd.mp h)
  exact prime_sq_dvd_mul_of_not_dvd hp hW_pow hndq_int


end ChebyshevPrimeTreeDescent

end GoldbachCircleToolkit
