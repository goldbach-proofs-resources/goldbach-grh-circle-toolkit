/-
Characterize inclusion modulo the square of a finitely generated ideal by all maps carrying it into a Jacobson radical.
Main results include IdealComparison.le_sup_mul_iff_exists, IdealComparison.map_le_of_le_sup_mul, IdealComparison.le_sup_sq_iff_map_le.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Comparing ideals by first-order data

A finite generation hypothesis turns an inclusion modulo a product of ideals
into a single multiplier. This yields a criterion for testing first-order
containment using ring maps into arbitrary Jacobson radicals.
-/

namespace GoldbachCircleToolkit.IdealComparison

variable {R S : Type*} [CommRing R] [CommRing S] {I J L : Ideal R}

/-- A single factor congruent to one modulo `L` clears all generators of `I`. -/
theorem le_sup_mul_iff_exists (hI : I.FG) :
    I ≤ J ⊔ L * I ↔ ∃ u : R, u - 1 ∈ L ∧ ∀ x ∈ I, u * x ∈ J := by
  constructor
  · intro h
    obtain ⟨u, hu, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := L) (N := J) hI le_rfl h
    exact ⟨u, hu, fun x hx => hle (Submodule.smul_mem_pointwise_smul x u I hx)⟩
  · rintro ⟨u, hu, hm⟩ x hx
    have hx' : u * x - (u - 1) * x ∈ J ⊔ L * I :=
      Ideal.sub_mem _ (Submodule.mem_sup_left (hm x hx))
        (Submodule.mem_sup_right (Ideal.mul_mem_mul hu hx))
    simpa only [sub_mul, one_mul, sub_sub_cancel] using hx'

/-- First-order containment gives actual containment after any specialization
sending the error ideal into the Jacobson radical. -/
theorem map_le_of_le_sup_mul (hI : I.FG) (h : I ≤ J ⊔ L * I)
    (f : R →+* S) (hf : ∀ x ∈ L, f x ∈ Ring.jacobson S) :
    I.map f ≤ J.map f := by
  obtain ⟨u, hu, hm⟩ := (le_sup_mul_iff_exists hI).mp h
  have hu' : IsUnit (f u) := Ideal.isUnit_of_sub_one_mem_jacobson _ (by
    simpa only [map_sub, map_one] using hf _ hu)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu'
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hmem := Ideal.mul_mem_left (J.map f) v (Ideal.mem_map_of_mem f (hm x hx))
  rw [map_mul, ← mul_assoc, hv, one_mul] at hmem
  exact hmem

/-- The converse already follows by testing the quotient by `J ⊔ I ^ 2`.
Every element of the image of `I` in this quotient has square zero. -/
theorem le_sup_sq_iff_map_le {A : Type u} [CommRing A] {P Q : Ideal A} (hP : P.FG) :
    P ≤ Q ⊔ P ^ 2 ↔
      ∀ (B : Type u) [CommRing B] (f : A →+* B),
        (∀ x ∈ P, f x ∈ Ring.jacobson B) → P.map f ≤ Q.map f := by
  constructor
  · rw [sq]
    exact fun h _ _ f => map_le_of_le_sup_mul hP h f
  · intro h
    let D := Q ⊔ P ^ 2
    let f := Ideal.Quotient.mk D
    have hj (x : A) (hx : x ∈ P) : f x ∈ Ring.jacobson (A ⧸ D) := by
      rw [← Ideal.jacobson_bot]
      apply Ideal.radical_le_jacobson
      refine ⟨2, Ideal.mem_bot.mpr ?_⟩
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.pow_mem_pow hx 2))
    have hzero : Q.map f ≤ ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left hx))
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (Ideal.mem_bot.mp (hzero (h _ f hj (Ideal.mem_map_of_mem f hx))))

end GoldbachCircleToolkit.IdealComparison
