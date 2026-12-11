/-
Copyright (c) 2026 YZ-YZ-1995. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Surjectivity and finite fiber counts for the product of two powers in a commutative group.
-/
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace GoldbachCircleToolkit.PrimitivePowerRelation

variable {G : Type*} [CommGroup G]

def relation (m n : ℤ) : (G × G) →* G where
  toFun p := p.1 ^ m * p.2 ^ n
  map_one' := by simp
  map_mul' p q := by simp [mul_zpow, mul_mul_mul_comm]

theorem surjective (m n u v : ℤ) (h : u * m + v * n = 1) :
    Function.Surjective (relation (G := G) m n) := by
  intro z
  refine ⟨(z ^ u, z ^ v), ?_⟩
  change (z ^ u) ^ m * (z ^ v) ^ n = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, h, zpow_one]

variable [Fintype G] [DecidableEq G]

theorem card_preimage (m n u v : ℤ) (h : u * m + v * n = 1) (B : Finset G) :
    (Finset.univ.filter (fun p : G × G => relation m n p ∈ B)).card =
      Fintype.card G * B.card := by
  let f := relation (G := G) m n
  let K := (Finset.univ.filter (fun p : G × G => f p = 1)).card
  have onto := surjective (G := G) m n u v h
  have count (b : G) : (Finset.univ.filter (fun p : G × G => f p = b)).card = K :=
    MonoidHom.card_fiber_eq_of_mem_range f (onto b) (onto 1)
  have total (S : Finset G) :
      (Finset.univ.filter (fun p : G × G => f p ∈ S)).card = S.card * K := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat (fun b _ => count b)
  have all := total Finset.univ
  have eq : Fintype.card G * Fintype.card G = Fintype.card G * K := by
    simpa using all
  have hk : Fintype.card G = K := Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq
  rw [total B, ← hk, Nat.mul_comm]

end GoldbachCircleToolkit.PrimitivePowerRelation
