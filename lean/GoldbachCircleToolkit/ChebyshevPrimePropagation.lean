import GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit

/-
  Entry 027: General Odd-Index Prime Propagation & Exact 2-Adic Rigidity on Pell-Chebyshev Orbits
  Lean 4.36.0 module importing the shared ChebyshevPolyPrimeLawKit core (standard axioms only).

  Combines the Chebyshev composition law (Entry 024) and middle-term quotient congruence
  (Entry 016) to prove two structural orbit theorems in pure Lean 4 Core:

  1. **Exact 2-Adic Rigidity** (generalizing ProofMesh Note #5818 `Pmproof/PellOrbit.lean`
     to arbitrary powers `2^e` with zero Mathlib dependency):
     - `chebT_even_is_odd`: For ALL `a : Int` and `k : Nat`, `chebT (2 * k) a` is odd.
     - `chebT_odd_two_pow_dvd_iff`: For ALL `a : Int`, `k e : Nat`,
         `(2 ^ e : Int) ∣ chebT (2 * k + 1) a ↔ (2 ^ e : Int) ∣ a`.
     - `chebT_no_mod16_eight_of_dvd16`: If `(16 : Int) ∣ chebT m a`, then `(16 : Int) ∣ a`,
       and for EVERY `n : Nat`, `chebT n a % 16 ≠ 8`.

  2. **General Odd-Index Prime Propagation Law** (absorbing ProofMesh `p364_lift_prime_propagation`
     in zero-dependency pure Lean 4):
     - `chebT_prime_propagation`: If `m` is odd, `r ∣ m`, `p` is prime, `p ∣ chebT r a`,
       `¬ (p^2 ∣ chebT r a)`, and `p^2 ∣ chebT m a`, then `r * p ∣ m`.
     - `chebT_powerful_prime_propagation`: If `m` is odd and `chebT m a` is powerful
       (every prime dividing it divides it to at least the second power), then for every
       divisor `r ∣ m` and prime `p` with `p ∥ chebT r a`, we have `r * p ∣ m`.
  Adapted for goldbach-grh-circle-toolkit from GhostXia/GX-Math (commit 4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2) by @GhostXia.
  License: Apache-2.0.

-/

namespace GoldbachCircleToolkit
open ChebyshevPolyPrimeLaw
namespace ChebyshevPrimePropagation

/-! ### 1. Primality and Chebyshev Definitions -/

/-! ### 2. Chebyshev Product-to-Sum, Composition, and `W_k` Identities -/

/-! ### 3. Exact 2-Adic Rigidity on Pell-Chebyshev Orbits (Generalizing Note #5818) -/

/-- For ALL `a : Int` and `k : Nat`, `chebT (2 * k) a` is ALWAYS odd. -/
theorem chebT_even_is_odd (a : Int) : ∀ k : Nat, chebT (2 * k) a % 2 = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx]
    simp only [chebT]
    have hdiff : 2 * a * chebT (2 * k + 1) a - chebT (2 * k) a =
                 2 * (a * chebT (2 * k + 1) a - chebT (2 * k) a) + chebT (2 * k) a := by grind
    rw [hdiff, Int.mul_add_emod_self_left]
    exact ih

/-- **Exact 2-adic rigidity**: for EVERY `a : Int`, `k : Nat`, and `e : Nat`,
    `2^e ∣ chebT (2 * k + 1) a ↔ 2^e ∣ a`. -/
theorem chebT_odd_two_pow_dvd_iff (a : Int) (k e : Nat) :
    ((2 : Int) ^ e) ∣ chebT (2 * k + 1) a ↔ ((2 : Int) ^ e) ∣ a := by
  rw [chebT_odd]
  constructor
  · exact two_pow_dvd_of_mul_odd (chebWk_odd k a) e
  · rintro ⟨q, hq⟩
    exact ⟨q * chebWk k a, by rw [hq, Int.mul_assoc]⟩

/-- **Mod-16 Pell Vacuity Theorem (absorbing ProofMesh Note #5818)**:
    if `16 ∣ chebT m a` for some `m`, then `m` is odd, `16 ∣ a`, and for EVERY `n : Nat`,
    `chebT n a % 16 ≠ 8` (in fact `chebT n a` is either `≡ 0 mod 16` or odd). -/
theorem chebT_no_mod16_eight_of_dvd16 {a : Int} {m : Nat} (hm : (16 : Int) ∣ chebT m a) :
    m % 2 = 1 ∧ (16 : Int) ∣ a ∧ ∀ n : Nat, chebT n a % 16 ≠ 8 := by
  have hm_odd : m % 2 = 1 := by
    by_cases he : m % 2 = 0
    · exfalso
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq] at hm
      have hodd := chebT_even_is_odd a (m / 2)
      rcases hm with ⟨q, hq⟩
      have : chebT (2 * (m / 2)) a % 2 = 0 := by
        rw [hq]; have : 16 * q = 2 * (8 * q) := by grind
        rw [this, Int.mul_emod_right]
      omega
    · omega
  have ha16 : (16 : Int) ∣ a := by
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    rw [hm_eq] at hm
    exact (chebT_odd_two_pow_dvd_iff a (m / 2) 4).mp hm
  refine ⟨hm_odd, ha16, ?_⟩
  intro n h8
  by_cases hne : n % 2 = 0
  · have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq] at h8
    have hodd := chebT_even_is_odd a (n / 2)
    omega
  · have hn_eq : n = 2 * (n / 2) + 1 := by omega
    rw [hn_eq] at h8
    have hd16 : (16 : Int) ∣ chebT (2 * (n / 2) + 1) a :=
      (chebT_odd_two_pow_dvd_iff a (n / 2) 4).mpr ha16
    rcases hd16 with ⟨q, hq⟩
    rw [hq, Int.mul_emod_right] at h8
    omega

/-! ### 4. General Odd-Index Prime Propagation Law -/

/-- **General Odd-Index Prime Propagation Law** (absorbing ProofMesh `p364_lift_prime_propagation`):
    if `m` is odd, `r ∣ m`, `p` is prime, `p ∣ chebT r a`, `¬ (p^2 ∣ chebT r a)`,
    and `p^2 ∣ chebT m a`, then `r * p ∣ m`. -/
theorem chebT_prime_propagation {a : Int} {m r p : Nat}
    (hm_odd : m % 2 = 1) (hrm : r ∣ m) (hp : IsPrime p)
    (hp_dvd : (p : Int) ∣ chebT r a)
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r a))
    (hp2_m : ((p : Int) ^ 2) ∣ chebT m a) :
    r * p ∣ m := by
  rcases hrm with ⟨s, hms⟩
  have hs_odd : s % 2 = 1 := by
    have hmul : (r % 2 * (s % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hms]; exact hm_odd
    rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
    · rw [h0] at hmul; simp at hmul
    · exact h1
  let k := s / 2
  have hs_eq : s = 2 * k + 1 := by omega
  let x := chebT r a
  -- Step 1: chebT m a = chebT (r * s) a = chebT s x = x * chebWk k x
  have hTm : chebT m a = x * chebWk k x := by
    rw [hms, Nat.mul_comm r s, chebT_mul_compose, hs_eq, chebT_odd]
  -- Step 2: Since p ∣ x, p^2 ∤ x, and p^2 ∣ x * chebWk k x, we must have p ∣ chebWk k x!
  have hp_dvd_W : (p : Int) ∣ chebWk k x := by
    rcases hp_dvd with ⟨c, hc⟩
    have hp_ndvd_c : ¬ ((p : Int) ∣ c) := by
      intro hpc
      rcases hpc with ⟨c', hc'⟩
      apply hp2_ndvd
      refine ⟨c', ?_⟩
      rw [int_sq, hc, hc']; grind
    have hp_dvd_cW : (p : Int) ∣ (c * chebWk k x) := by
      have hxc : x = (p : Int) * c := hc
      rw [hTm, hxc] at hp2_m
      rcases hp2_m with ⟨q, hq⟩
      rw [int_sq] at hq
      have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
      refine ⟨q, ?_⟩
      have h1 : (p : Int) * (c * chebWk k x) = (p : Int) * ((p : Int) * q) := by grind
      exact Int.eq_of_mul_eq_mul_left (by omega) h1
    rcases prime_dvd_mul_int hp hp_dvd_cW with hpc | hpW
    · exact absurd hpc hp_ndvd_c
    · exact hpW
  -- Step 3: chebW_mod_sq gives x^2 ∣ (chebWk k x - (-1)^k * s), and p ∣ x, so p ∣ s!
  have hcong := chebW_mod_sq x k
  have hp_dvd_diff : (p : Int) ∣ (chebWk k x - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    rcases hp_dvd with ⟨c, hc⟩
    have hxc : x = (p : Int) * c := hc
    rcases hcong with ⟨q, hq⟩
    refine ⟨c * x * q, ?_⟩
    rw [hq, hxc]; grind
  have hp_dvd_s_int : (p : Int) ∣ (s : Int) := by
    rw [← hs_eq] at hp_dvd_diff
    rcases hp_dvd_W with ⟨w1, hw1⟩
    rcases hp_dvd_diff with ⟨w2, hw2⟩
    have hsign : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · left
        have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]
      · right
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, Int.pow_succ, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]; rfl
    rcases hsign with hpos | hneg
    · rw [hpos, Int.one_mul] at hw2
      exact ⟨w1 - w2, by grind⟩
    · rw [hneg] at hw2
      exact ⟨w2 - w1, by grind⟩
  have hp_dvd_s : p ∣ s := by
    rcases hp_dvd_s_int with ⟨q, hq⟩
    have hq_nn : 0 ≤ q := by
      by_cases hlt : q < 0
      · exfalso
        have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
        have hle : q ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    refine ⟨Int.toNat q, ?_⟩
    have hqn : (Int.toNat q : Int) = q := Int.toNat_of_nonneg hq_nn
    have : (s : Int) = ((p * Int.toNat q : Nat) : Int) := by
      rw [Int.natCast_mul, hqn]; exact hq
    exact Int.ofNat.inj this
  rcases hp_dvd_s with ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  rw [hms, Nat.mul_assoc]

/-- **Powerful-Middle Corollary**:
    if `m` is odd and `chebT m a` is powerful, then for any divisor `r ∣ m` and any
    prime `p` dividing `chebT r a` to the first power (`p ∥ chebT r a`), we have `r * p ∣ m`. -/
theorem chebT_powerful_prime_propagation {a : Int} {m r p : Nat}
    (hm_odd : m % 2 = 1) (hrm : r ∣ m) (hp : IsPrime p)
    (hpow : IsPowerfulInt (chebT m a))
    (hp_dvd : (p : Int) ∣ chebT r a)
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r a)) :
    r * p ∣ m := by
  -- First note chebT r a ∣ chebT m a because m = r * s with s odd
  rcases hrm with ⟨s, hms⟩
  have hs_odd : s % 2 = 1 := by
    have hmul : (r % 2 * (s % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hms]; exact hm_odd
    rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
    · rw [h0] at hmul; simp at hmul
    · exact h1
  have hp_dvd_m : (p : Int) ∣ chebT m a := by
    let k := s / 2
    have hTm : chebT m a = chebT r a * chebWk k (chebT r a) := by
      have hs_eq : s = 2 * k + 1 := by omega
      rw [hms, Nat.mul_comm r s, chebT_mul_compose, hs_eq, chebT_odd]
    rcases hp_dvd with ⟨c, hc⟩
    exact ⟨c * chebWk k (chebT r a), by rw [hTm, hc, Int.mul_assoc]⟩
  have hp2_m : ((p : Int) ^ 2) ∣ chebT m a := by
    have h := hpow p hp hp_dvd_m
    have hcast : ((p * p : Nat) : Int) = (p : Int) ^ 2 := by
      rw [Int.natCast_mul]
      rw [show (p : Int) ^ 2 = (p : Int) * (p : Int) by rw [Int.pow_succ, Int.pow_one]]
    rwa [hcast] at h
  exact chebT_prime_propagation hm_odd ⟨s, hms⟩ hp hp_dvd hp2_ndvd hp2_m


end ChebyshevPrimePropagation

end GoldbachCircleToolkit
