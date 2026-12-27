/-
Copyright (c) 2026 zhuasen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib

/-!
# Prime elements from the integral norm

The proof of `prime_of_prime_norm` uses the index of multiplication by an element.
It works in every nontrivial commutative ring finite free over ℤ, including rings
with zero divisors.
-/

namespace GoldbachCircleToolkit.FiniteFreePrimeNorm

/-- An element whose algebra norm has prime absolute value is prime.
Multiplication is injective because its determinant is nonzero. Its image is
the principal ideal, so the quotient has prime cardinality and is a field. -/
theorem prime_of_prime_norm {S : Type*} [CommRing S] [Nontrivial S]
    [Module.Free ℤ S] [Module.Finite ℤ S] (x : S)
    (hp : (Algebra.norm ℤ x).natAbs.Prime) : Prime x := by
  classical
  have h0 : Algebra.norm ℤ x ≠ 0 := fun e => hp.ne_zero (by rw [e]; rfl)
  let I := Ideal.span ({x} : Set S)
  let N := I.restrictScalars ℤ
  let f := Algebra.lmul ℤ S x
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    exact h0 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hx : x ≠ 0 := by
    intro h
    apply (zero_ne_one : (0 : S) ≠ 1)
    apply hf
    change x * 0 = x * 1
    simp [h]
  let g : S →ₗ[ℤ] N := f.codRestrict N fun y => Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (show z ∈ I from hz)
    exact ⟨y, Subtype.ext hy.symm⟩
  have hc : Nat.card (S ⧸ I) = (Algebra.norm ℤ x).natAbs :=
    (Submodule.natAbs_det_equiv N (LinearEquiv.ofBijective g hg)).symm
  let _ := Nat.finite_of_card_ne_zero (hc.symm ▸ hp.ne_zero : Nat.card (S ⧸ I) ≠ 0)
  let _ := Fintype.ofFinite (S ⧸ I)
  let _ : Fact (Algebra.norm ℤ x).natAbs.Prime := ⟨hp⟩
  let e := ZMod.ringEquivOfPrime (S ⧸ I) hp (by rwa [← Nat.card_eq_fintype_card])
  exact (Ideal.span_singleton_prime hx).mp
    ((Ideal.Quotient.isDomain_iff_prime I).mp (e.symm.injective.isDomain e.symm))

end GoldbachCircleToolkit.FiniteFreePrimeNorm
