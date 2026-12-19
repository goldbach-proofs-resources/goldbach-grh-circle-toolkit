/-
Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE.

A short primality certificate using an elementary multiplicative-order argument.
`squares` is executable by kernel reduction; `primeBySquares` proves soundness.
Compare the Lucas and Pépin criteria in Mathlib and the Pratt certificate API in
this toolkit. This proof uses only natural-number congruences and finite counting.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic

namespace GoldbachCircleToolkit.SquareChainPrime

/-- Reduce the base, then square and reduce exactly `d` times. -/
def squares (n a : ℕ) : ℕ → ℕ
  | 0 => Nat.mod a n
  | d + 1 => let v := squares n a d; Nat.mod (v * v) n

/-- Structural iteration computes the residue of a power with a dyadic exponent. -/
theorem squareCorrect (n a d : ℕ) : squares n a d ≡ a ^ (2 ^ d) [MOD n] := by
  induction d with
  | zero => rw [squares, pow_zero, pow_one]; exact Nat.mod_modEq a n
  | succ d ih =>
    rw [squares, pow_succ, pow_mul, pow_two]
    exact (Nat.mod_modEq _ n).trans (ih.mul ih)

private theorem squareOne {v p : ℕ} (h : v + 1 ≡ 0 [MOD p]) : v ^ 2 ≡ 1 [MOD p] := by
  have hh := h.mul_left v
  rw [mul_add, mul_one, mul_zero] at hh
  rw [pow_two]
  exact (hh.trans (by rw [add_comm 1 v]; exact h.symm : 0 ≡ 1 + v [MOD p])).add_right_cancel' v

private theorem smallPeriod {a p : ℕ} (hp : 0 < p) (hc : a.Coprime p) :
    ∃ j : ℕ, 0 < j ∧ j ≤ p ∧ a ^ j ≡ 1 [MOD p] := by
  let f : Fin (p + 1) → Fin p := fun i => ⟨(a ^ i.val) % p, Nat.mod_lt _ hp⟩
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have aux (i j : Fin (p + 1)) (lt : i.val < j.val) (eq : f i = f j) :
      ∃ l : ℕ, 0 < l ∧ l ≤ p ∧ a ^ l ≡ 1 [MOD p] := by
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left i.val).symm
    rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ j.val), mul_one]
    exact congrArg Fin.val eq.symm
  have ne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact aux x y h he
  · exact aux y x h he.symm

/-- A chain of `d` squarings reaching minus one forces each prime divisor of the
odd input to be at least `2 ^ (d + 1) + 1`. Below the square of this threshold the input
is prime. There is no factorization input, and the inequality must be strict. -/
theorem primeBySquares {n : ℕ} (a d : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (le : n < (2 ^ (d + 1) + 1) ^ 2) (h : squares n a d + 1 = n) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have pl : p < 2 ^ (d + 1) := by
    have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : p < 2 ^ (d + 1) + 1 := by
      by_contra h
      have := Nat.pow_le_pow_left (show 2 ^ (d + 1) + 1 ≤ p by omega) 2
      omega
    have hne : p ≠ 2 ^ (d + 1) := by
      intro h
      have hd : 2 ∣ p := h.symm ▸ (dvd_pow_self 2 (Nat.succ_ne_zero d))
      have hn2 := dvd_trans hd pd
      omega
    omega
  have neg : a ^ (2 ^ d) + 1 ≡ 0 [MOD p] := by
    have h1 := ((squareCorrect n a d).symm.add_right 1).of_dvd pd
    rw [h] at h1
    exact h1.trans pd.modEq_zero_nat
  have sq := squareOne neg
  have hc : a.Coprime p := by
    rw [← pow_mul] at sq
    have lt : 0 < 2 ^ d := Nat.pow_pos (by decide)
    apply Nat.coprime_of_mul_modEq_one (a ^ (2 ^ d * 2 - 1))
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ d * 2)]
    exact sq
  obtain ⟨j, jp, jl, hj⟩ := smallPeriod pp.pos hc
  obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
  have pk : 2 ^ k ≤ j := Nat.le_of_dvd jp ⟨u, hku⟩
  have kd : k ≤ d := by
    by_contra hbad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ k by omega)
    omega
  obtain ⟨l, hl⟩ := Nat.pow_dvd_pow 2 kd
  have one : (a ^ (2 ^ d)) ^ u ≡ 1 [MOD p] := by
    rw [← pow_mul, hl, mul_right_comm, ← hku, pow_mul]
    simpa only [one_pow] using hj.pow l
  obtain ⟨v, hv⟩ := hu
  rw [hv, pow_succ, pow_mul] at one
  have htwo := (sq.pow v).mul_right (a ^ (2 ^ d))
  rw [one_pow, one_mul] at htwo
  have he := (one.symm.trans htwo).add_right 1
  have hd : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp (he.trans neg)
  have h2 := pp.two_le
  have h3 := Nat.le_of_dvd (by decide : 0 < 2) hd
  rw [show p = 2 by omega] at pd; omega

end GoldbachCircleToolkit.SquareChainPrime
