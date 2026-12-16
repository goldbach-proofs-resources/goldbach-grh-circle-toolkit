import GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit

/-
  ChebyshevOddPrimeSplitting.lean
  -------------------------------
  Lean 4.36.0 module (imports the shared ChebyshevPolyPrimeLawKit core) (no Mathlib, no sorry, no native_decide).

  Unified coprime powerful splitting and recursive descent for ALL odd-prime
  Chebyshev quotients `T_q(y) = y * W_{(q-1)/2}(y)` in Erdős Problem 364.

  Generalizes Entries 032 (`q = 3`) and 033 (`q = 5`) to every odd prime `q = 2k + 1`
  simultaneously, and combines with `chebT_mul_compose` to give an unconditional
  recursive step-down for every composite odd index `m = q * r`.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `chebT_odd` & `chebW_mod_sq`:
     For every `k : Nat`, `T_{2k+1}(y) = y * W_k(y)` and
     `y^2 ∣ (W_k(y) - (-1)^k * (2k + 1))`.
  2. `common_dvd_y_chebW_dvd_odd`:
     Any common divisor `d` of `y` and `W_k(y)` divides `2k + 1`.
  3. `powerful_chebT_prime_not_dvd`:
     For ANY odd prime `q = 2k + 1`, if `q ∤ y` and `T_q(y)` is powerful,
     then **both** `y` and `W_k(y)` are powerful.
  4. `chebW_div_odd_of_dvd` & `powerful_chebT_prime_dvd`:
     For ANY odd prime `q = 2k + 1` and `y = q * z`, `W_k(q * z) = q * Q` with
     `gcd(q^2 * z, Q) = 1`; if `T_q(q * z)` is powerful, then **both**
     `q^2 * z` (i.e. `q * y`) and `Q = W_k(q * z) / q` are powerful.
  5. `chebT_mul_compose` & `powerful_chebT_composite_step_down`:
     For ANY odd prime `q = 2k + 1` dividing `m = q * r` (`r` arbitrary),
     if `T_m(a)` is powerful, then setting `y = T_r(a)`:
     - either `q ∤ y` and BOTH `y` and `W_k(y)` are powerful,
     - or `q ∣ y` (`y = q * z`) and BOTH `q * y` and `W_k(y) / q` are powerful.
  Adapted for goldbach-grh-circle-toolkit from GhostXia/GX-Math (commit 4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2) by @GhostXia.
  License: Apache-2.0.

-/

namespace GoldbachCircleToolkit
open ChebyshevPolyPrimeLaw
namespace ChebyshevOddPrimeSplitting

/-! ### 1. Core Definitions -/

/-! ### 2. Basic Prime & Coprime Cancellation Helpers -/

/-! ### 3. Chebyshev Recurrence Identities & Composition -/

/-! ### 4. Universal Odd-Prime Coprime Splitting of `T_q(y) = y * W_{(q-1)/2}(y)` -/

/-- **Universal Branch 1 (`q ∤ y`)**:
    For ANY odd prime `q = 2k + 1`, if `q ∤ y` and `T_q(y)` is powerful, then
    **both** `y` and `W_k(y)` are powerful. -/
theorem powerful_chebT_prime_not_dvd {k : Nat} (hq : IsPrime (2 * k + 1)) {y : Int}
    (hnd : ¬ ((2 * k + 1 : Nat) : Int) ∣ y)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) y)) :
    IsPowerfulInt y ∧ IsPowerfulInt (chebWk k y) := by
  rw [chebT_odd k y] at hpow
  have hnot_common : ∀ p : Nat, IsPrime p → (p : Int) ∣ y → (p : Int) ∣ chebWk k y → False := by
    intro p hp hpy hpw
    have hd : p ∣ (2 * k + 1) := Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd hpy hpw)
    rcases hq.2 p hd with h1 | heq
    · have := hp.1; omega
    · rw [heq] at hpy; exact hnd hpy
  constructor
  · intro p hp hpy
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left hpy)) (hnot_common p hp hpy)
  · intro p hp hpw
    have hmul : ((p * p : Nat) : Int) ∣ chebWk k y * y := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun hpy => hnot_common p hp hpy hpw)

/-- When `y = (2k + 1) * z`, `W_k(y)` is divisible by `2k + 1`, and the quotient
    `Q = W_k(y) / (2k + 1)` satisfies `Q ≡ (-1)^k (mod (2k + 1) * z^2)`. -/
theorem chebW_div_odd_of_dvd (k : Nat) (z : Int) :
    ∃ Q : Int,
      chebWk k (((2 * k + 1 : Nat) : Int) * z) = ((2 * k + 1 : Nat) : Int) * Q ∧
      (((2 * k + 1 : Nat) : Int) * z * z) ∣ (Q - (-1 : Int) ^ k) := by
  let q : Int := ((2 * k + 1 : Nat) : Int)
  rcases chebW_mod_sq (q * z) k with ⟨m, hm⟩
  refine ⟨q * z * z * m + (-1 : Int) ^ k, ?_, ⟨m, by grind⟩⟩
  have h1 : chebWk k (q * z) = (q * z) * (q * z) * m + (-1 : Int) ^ k * q := by
    dsimp only [q] at hm ⊢; omega
  rw [h1]; grind

/-- **Universal Branch 2 (`y = q * z`, for ANY odd `q = 2k + 1`)**:
    For ANY odd `q = 2k + 1` (prime or composite) and `y = q * z`, writing `W_k(q * z) = q * Q`,
    we have `T_q(q * z) = (q * y) * Q` with coprime factors; if `T_q(q * z)` is powerful,
    then **both** `q * y` (`= q^2 * z`) and `Q` are powerful. -/
theorem powerful_chebT_odd_dvd {k : Nat} {z : Int}
    (hpow : IsPowerfulInt (chebT (2 * k + 1) (((2 * k + 1 : Nat) : Int) * z))) :
    ∃ Q : Int,
      chebWk k (((2 * k + 1 : Nat) : Int) * z) = ((2 * k + 1 : Nat) : Int) * Q ∧
      IsPowerfulInt (((2 * k + 1 : Nat) : Int) * (((2 * k + 1 : Nat) : Int) * z)) ∧
      IsPowerfulInt Q := by
  let q : Int := ((2 * k + 1 : Nat) : Int)
  rcases chebW_div_odd_of_dvd k z with ⟨Q, hQ_eq, ⟨m, hm⟩⟩
  refine ⟨Q, hQ_eq, ?_⟩
  have hsplit : chebT (2 * k + 1) (q * z) = (q * (q * z)) * Q := by
    rw [chebT_odd k (q * z), hQ_eq]; grind
  rw [hsplit] at hpow
  have hcop : ∀ p : Nat, IsPrime p → (p : Int) ∣ (q * (q * z)) → (p : Int) ∣ Q → False := by
    intro p hp h1 h2
    have hp_qz : (p : Int) ∣ q ∨ (p : Int) ∣ z := by
      rcases prime_dvd_mul_int hp h1 with hq1 | hqz
      · exact Or.inl hq1
      · exact prime_dvd_mul_int hp hqz
    have hdiv_sgn : (p : Int) ∣ ((-1 : Int) ^ k) := by
      have hQ : (-1 : Int) ^ k = Q - q * z * z * m := by
        dsimp only [q] at hm ⊢; omega
      rcases h2 with ⟨c2, hc2⟩
      rcases hp_qz with ⟨c1, hc1⟩ | ⟨c1, hc1⟩
      · refine ⟨c2 - c1 * z * z * m, ?_⟩
        rw [hQ, hc2, hc1]; grind
      · refine ⟨c2 - q * c1 * z * m, ?_⟩
        rw [hQ, hc2, hc1]; grind
    have hdiv1 : (p : Int) ∣ 1 := by
      rcases hdiv_sgn with ⟨c, hc⟩
      have hsign : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
        clear hpow hsplit hm hQ_eq hc c h1 h2 hp_qz q
        induction k with
        | zero => decide
        | succ n ih =>
          rw [Int.pow_succ]
          have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
          rw [this, ih]
      refine ⟨(-1 : Int) ^ k * c, ?_⟩
      calc (1 : Int) = (-1 : Int) ^ k * (-1 : Int) ^ k := hsign.symm
        _ = (-1 : Int) ^ k * ((p : Int) * c) := by rw [hc]
        _ = (p : Int) * ((-1 : Int) ^ k * c) := Int.mul_left_comm _ _ _
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) hnat
    have := hp.1
    omega
  constructor
  · intro p hp h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1)) (hcop p hp h1)
  · intro p hp h2
    have hmul : ((p * p : Nat) : Int) ∣ Q * (q * (q * z)) := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hcop p hp h1 h2)

/-! ### 5. Composite Odd-Index Recursive Step-Down Theorem -/

/-- **Composite Odd-Index Step-Down Theorem**:
    For ANY odd prime `q = 2k + 1`, ANY `r : Nat`, and ANY `a : Int`,
    if `T_{q * r}(a)` is powerful, then setting `y = T_r(a)`:
    - **Case 1 (`q ∤ y`)**: BOTH `y` and `W_k(y)` are powerful;
    - **Case 2 (`q ∣ y`)**: `W_k(y) = q * Q` and BOTH `q * y` and `Q` are powerful. -/
theorem powerful_chebT_composite_step_down {k r : Nat} (hq : IsPrime (2 * k + 1)) {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    let y := chebT r a
    (¬ ((2 * k + 1 : Nat) : Int) ∣ y ∧ IsPowerfulInt y ∧ IsPowerfulInt (chebWk k y)) ∨
    (∃ z Q : Int, y = ((2 * k + 1 : Nat) : Int) * z ∧
                  chebWk k y = ((2 * k + 1 : Nat) : Int) * Q ∧
                  IsPowerfulInt (((2 * k + 1 : Nat) : Int) * y) ∧
                  IsPowerfulInt Q) := by
  rw [chebT_mul_compose a r (2 * k + 1)] at hpow
  by_cases hdvd : ((2 * k + 1 : Nat) : Int) ∣ chebT r a
  · right
    rcases hdvd with ⟨z, hz⟩
    rw [hz] at hpow
    rcases powerful_chebT_odd_dvd hpow with ⟨Q, hQ_eq, hpy, hpQ⟩
    exact ⟨z, Q, hz, by rw [hz]; exact hQ_eq, by rw [hz]; exact hpy, hpQ⟩
  · left
    rcases powerful_chebT_prime_not_dvd hq hdvd hpow with ⟨hpy, hpW⟩
    exact ⟨hdvd, hpy, hpW⟩


end ChebyshevOddPrimeSplitting

end GoldbachCircleToolkit
