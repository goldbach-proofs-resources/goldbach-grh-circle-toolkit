/-
Copyright (c) 2026 darkzark1. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

An interval example for the finite sieve with a power range.
-/
import GoldbachCircleToolkit.PowerRangeSieveKit

namespace GoldbachCircleToolkit.PowerRangeSieveDemo

open GoldbachCircleToolkit.PowerRangeSieve

/-- Every interval [A, A + N) of the indicated length contains a natural
number coprime to the product of the primes up to B. The offset A is arbitrary. -/
theorem powerRangeSieveKitDemo (A : ℕ) {B N : ℕ} (hB : 24 ≤ B) (hsize : B ^ 25 < 2 * N) :
    ∃ y : ℕ, A ≤ y ∧ y < A + N ∧ y.Coprime (primorial B) := by
  -- A * (p - 1) represents the negative of A modulo p.
  let C : Classes := {
    bad := fun p => {A * (p - 1) % p}
    small := fun _ _ => by simp
    proper := fun p hp => by simpa only [Finset.card_singleton] using hp.one_lt
    canonical := by
      intro p hp r hr
      rw [Finset.mem_singleton.mp hr]
      exact Nat.mod_lt _ hp.pos }
  obtain ⟨x, hx, hfree⟩ := exists_free C hB hsize
  refine ⟨A + x, Nat.le_add_right _ _, Nat.add_lt_add_left hx _, Nat.coprime_of_dvd ?_⟩
  intro p hp hpx hpb
  have hz : A + A * (p - 1) ≡ 0 [MOD p] := by
    rw [Nat.add_comm A, ← Nat.mul_succ, show (p - 1).succ = p by have := hp.pos; omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p A)
  have he : x ≡ A * (p - 1) [MOD p] :=
    Nat.ModEq.add_left_cancel' A ((Nat.modEq_zero_iff_dvd.mpr hpx).trans hz.symm)
  exact hfree p hp (hp.dvd_primorial_iff.mp hpb) (Finset.mem_singleton.mpr he)

end GoldbachCircleToolkit.PowerRangeSieveDemo
