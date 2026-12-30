/-
ZanyDReam with OpenAI Codex. Apache-2.0.

A constrained commutator relation with an arbitrary fixed tail.
-/

import GoldbachCircleToolkit.EqualizerFibreKit
import Mathlib.Algebra.Group.End

namespace GoldbachCircleToolkitExamples.EqualizerFibreKit

open GoldbachCircleToolkit.EqualizerFibre

/-- Once the relation is solvable in K, its fibre has exactly the size
of the centralizer in K. No normalization of K by s is required. -/
theorem commutatorTailDemo {G : Type*} [Group G] (K : Subgroup G) (s w : G)
    (x : K) (hx : s * x.val * s⁻¹ * x.val⁻¹ * w = 1) :
    Nat.card {y : K // s * y.val * s⁻¹ * y.val⁻¹ * w = 1} =
      Nat.card {y : K // Commute s y.val} := by
  let f : K →* G := (MulAut.conj s).toMonoidHom.comp K.subtype
  have hf (y : K) : f y = s * y.val * s⁻¹ := rfl
  have he (y : K) : s * y.val * s⁻¹ * y.val⁻¹ * w = 1 ↔ f y / K.subtype y = w⁻¹ := by
    rw [hf, mul_eq_one_iff_eq_inv, div_eq_mul_inv]
    rfl
  have hc : (f.eqLocus K.subtype) ≃ {y : K // Commute s y.val} :=
    Equiv.subtypeEquivRight fun y => by
      change f y = y.val ↔ s * y.val = y.val * s
      rw [hf, mul_inv_eq_iff_eq_mul]
  exact (Nat.card_congr (Equiv.subtypeEquivRight he)).trans
    ((card_fibre f K.subtype ⟨x, (he x).mp hx⟩).trans (Nat.card_congr hc))

end GoldbachCircleToolkitExamples.EqualizerFibreKit
