import Mathlib

/-!
Copyright (c) 2026 wangyekai871242120-ai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Modular inverses and congruence cancellation for `Nat.ModEq`

Elementary number theory constantly needs to pass between coprimality and congruences, but
the pinned Mathlib (v4.36.0) provides no bridge: `Nat.Coprime` knows about `Nat.gcd`, and
`Nat.ModEq` knows about remainders, yet neither knows about the other.  In particular there is
no named lemma producing a modular inverse, no cancellation rule for a factor coprime to the
modulus, and no lifting rule for congruences whose modulus is multiplied out.

Provided here, all pure `Mathlib`:

* `inv_exists` — a pair coprime on the right admits an explicit right inverse;
* `modEq_cancel` — a factor coprime to the modulus may be cancelled from a congruence;
* `modEq_mul_lift` — `x ≡ y [MOD c]` upgrades to `p * x ≡ p * y [MOD p * c]`.

The inverse is obtained by reading the `ZMod` unit inverse back as a natural number, which
keeps the argument free of Bezout coefficients and of the integer signs those carry.
-/

namespace GoldbachCircleToolkit.ModEqInverse

open Nat

/-- A coprime pair has a modular inverse: if `x` is coprime to `n` then some `u` satisfies
`u * x ≡ 1 [MOD n]`.  The witness is the `ZMod` unit inverse `(unitOfCoprime x h)⁻¹`, whose
value is transported to `ℕ` through `ZMod.natCast_val` and `ZMod.cast_id`. -/
lemma inv_exists {x n : ℕ} (hn : 0 < n) (h : x.Coprime n) : ∃ u : ℕ, Nat.ModEq n (u * x) 1 := by
  haveI : NeZero n := ⟨by omega⟩
  set U : ZMod n := ((((ZMod.unitOfCoprime x h)⁻¹ : (ZMod n)ˣ)) : ZMod n) with hU
  refine ⟨U.val, ?_⟩
  have hv : ((U.val : ℕ) : ZMod n) = U := by
    have h1 := ZMod.natCast_val (R := ZMod n) U
    rwa [ZMod.cast_id] at h1
  have hx : ((x : ℕ) : ZMod n) = (((ZMod.unitOfCoprime x h) : (ZMod n)ˣ) : ZMod n) := by
    rw [ZMod.coe_unitOfCoprime]
  have key : (((U.val * x : ℕ)) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, Nat.cast_one, hv, hx, hU]
    exact Units.inv_mul _
  exact (ZMod.natCast_eq_natCast_iff' (U.val * x) 1 n).mp key

/-- A factor coprime to the modulus cancels from a congruence.  The proof multiplies by the
explicit inverse supplied by `inv_exists`, then peels the auxiliary factor off both sides. -/
lemma modEq_cancel {m x y n : ℕ} (hn : 0 < n) (h : m.Coprime n)
    (hm : Nat.ModEq n (x * m) (y * m)) : Nat.ModEq n x y := by
  obtain ⟨k, hk⟩ := inv_exists hn h
  have h1 : Nat.ModEq n (k * (x * m)) (k * (y * m)) := Nat.ModEq.mul_left k hm
  have e1 : k * (x * m) = (k * m) * x := by ring
  have e2 : k * (y * m) = (k * m) * y := by ring
  rw [e1, e2] at h1
  have h2 : Nat.ModEq n ((k * m) * x) x := by
    have h := Nat.ModEq.mul_right x hk
    simpa using h
  have h3 : Nat.ModEq n ((k * m) * y) y := by
    have h := Nat.ModEq.mul_right y hk
    simpa using h
  exact h2.symm.trans (h1.trans h3)

/-- A congruence survives multiplying the modulus and both sides by the same factor. -/
lemma modEq_mul_lift {c p X Y : ℕ} (h : Nat.ModEq c X Y) : Nat.ModEq (p * c) (p * X) (p * Y) := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have e : ((p * Y : ℕ) : ℤ) - ((p * X : ℕ) : ℤ) = (p : ℤ) * (((Y : ℕ) : ℤ) - ((X : ℕ) : ℤ)) := by
    push_cast; ring
  rw [e, hk]
  push_cast
  ring

end GoldbachCircleToolkit.ModEqInverse