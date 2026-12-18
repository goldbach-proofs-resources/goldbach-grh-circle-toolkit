/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

preserve_divisor_mass gives a finite identity for the incidence of divisors below a cutoff.
Original contribution by AstrumNya.
-/
import Mathlib

namespace GoldbachCircleToolkit.DivisorIncidenceKit

private theorem split_prime {a b d : ℕ} (ha : a.Prime) (hd : d ∣ a * b) :
    d ∣ b ∨ ∃ k, d = a * k ∧ k ∣ b := by
  by_cases h : a ∣ d
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, rfl, Nat.dvd_of_mul_dvd_mul_left ha.pos hd⟩
  · exact .inl ((ha.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

private theorem proper_pair {a b d : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hlt : d < a * b) : d ∣ a * b ↔ d = 1 ∨ d = a ∨ d = b := by
  constructor
  · intro hd
    rcases split_prime ha hd with h | ⟨k, rfl, hk⟩
    · exact ((Nat.dvd_prime hb).mp h).imp_right Or.inr
    · rcases (Nat.dvd_prime hb).mp hk with rfl | rfl
      · exact .inr (.inl (Nat.mul_one _))
      · exact (Nat.lt_irrefl _ hlt).elim
  · rintro (rfl | rfl | rfl)
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _

theorem small_divisor_of_triple {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : d < a*b) (hac : d < a*c) (hbc : d < b*c) :
    d ∣ a * b * c ↔ d = 1 ∨ d = a ∨ d = b ∨ d = c := by
  rw [Nat.mul_assoc]
  constructor
  · intro hd
    rcases split_prime ha hd with h | ⟨k, rfl, hk⟩
    · exact ((proper_pair hb hc hbc).mp h).imp_right Or.inr
    · have hlow := lt_of_le_of_lt (Nat.le_mul_of_pos_left k ha.pos) hbc
      rcases (proper_pair hb hc hlow).mp hk with rfl | rfl | rfl
      · exact .inr (.inl (Nat.mul_one _))
      · exact (Nat.lt_irrefl _ hab).elim
      · exact (Nat.lt_irrefl _ hac).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)
    · exact dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)

private theorem pair_with_large_prime {d a p : ℕ} (ha : a.Prime)
    (hp : p.Prime) (h : d < p) : d ∣ a * p ↔ d = 1 ∨ d = a := by
  rw [proper_pair ha hp (lt_of_lt_of_le h (Nat.le_mul_of_pos_left p ha.pos))]
  simp [h.ne]

def hit (d n : ℕ) : ℕ := if d ∣ n then 1 else 0

/-- One unit at a triple and two units at a prime have the same divisor
incidence as three units at the paired semiprimes for every allowed d. -/
theorem preserve_divisor_mass {a b c p q r s d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dab : d < a*b) (dac : d < a*c) (dbc : d < b*c)
    (dp : d < p) (dq : d < q) (dr : d < r) (ds : d < s) :
    hit d (a*b*c) + 2 * hit d s =
      hit d (a*p) + hit d (b*q) + hit d (c*r) := by
  unfold hit
  simp only [small_divisor_of_triple ha hb hc dab dac dbc, Nat.dvd_prime hs,
    pair_with_large_prime ha hp dp, pair_with_large_prime hb hq dq,
    pair_with_large_prime hc hr dr, ds.ne, or_false]
  by_cases h : d = 1
  · simp [h]
  by_cases h₁ : d = a
  · subst d
    simp [h, ab, ac]
  by_cases h₂ : d = b
  · subst d
    simp [h, h₁, bc]
  simp [h, h₁, h₂]

end GoldbachCircleToolkit.DivisorIncidenceKit
