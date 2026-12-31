/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Reverse a linear map after a power has killed the ambiguity of lifting.
No splitting or invariant complement is assumed.
-/

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Logic.Function.Iterate

namespace GoldbachCircleToolkit.DelayedLift

open LinearMap

variable {R B D : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]

/-- If each image of c has a lift from P and a kills the ambiguity on P, then
applying a to such lifts gives a unique linear map, even when c has no linear lift. -/
theorem unique_lift {E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (P : Submodule R B) (b : B →ₗ[R] D) (c : E →ₗ[R] D) (a : B →ₗ[R] F)
    (cover : range c ≤ P.map b) (kill : P ⊓ ker b ≤ ker a) :
    ∃! u : E →ₗ[R] F, ∀ y x, x ∈ P → b x = c y → u y = a x := by
  have pre (y : E) : ∃ x ∈ P, b x = c y := cover (mem_range_self c y)
  choose p hp he using pre
  have well (y : E) (x : B) (hx : x ∈ P) (h : b x = c y) : a (p y) = a x := by
    rw [← sub_eq_zero, ← map_sub, ← mem_ker]
    apply kill
    exact ⟨P.sub_mem (hp y) hx, mem_ker.mpr (by rw [map_sub, he, h, sub_self])⟩
  let u : E →ₗ[R] F :=
    { toFun := fun y => a (p y)
      map_add' := fun y z => by
        rw [← map_add]
        exact well _ _ (P.add_mem (hp y) (hp z)) (by rw [map_add, he, he, map_add])
      map_smul' := fun t y => by
        rw [RingHom.id_apply, ← map_smul]
        exact well _ _ (P.smul_mem t (hp y)) (by rw [map_smul, he, map_smul]) }
  refine ⟨u, well, fun v hv => ?_⟩
  exact LinearMap.ext fun y => hv y (p y) (hp y) (he y)

/-- Suppose S^m sends Q into b(P), and T^n annihilates the kernel of b.
An intertwiner b then has a reverse map on Q whose two composites are
the corresponding powers. Its image is controlled by T^n(P), even if
P is not T-invariant. -/
theorem reverse_on_submodule (P : Submodule R B) (Q : Submodule R D)
    (b : B →ₗ[R] D) (T : Module.End R B) (S : Module.End R D) (m n : ℕ)
    (comm : b.comp T = S.comp b)
    (cover : Q.map (S ^ m) ≤ P.map b) (kill : ker b ≤ ker (T ^ n)) :
    ∃ u : Q →ₗ[R] B, range u ≤ P.map (T ^ n) ∧
      (∀ y : Q, b (u y) = (S ^ (n + m)) y.val) ∧
      (∀ x : B, ∀ hx : b x ∈ Q, u ⟨b x, hx⟩ = (T ^ (n + m)) x) := by
  have hp (j : ℕ) (x : B) : b ((T ^ j) x) = (S ^ j) (b x) := by
    have hc : Function.Semiconj b T S := fun y => LinearMap.congr_fun comm y
    simpa only [pow_apply_eq_iterate] using hc.iterate_right j x
  have hr : range ((S ^ m).comp Q.subtype) ≤ P.map b := by
    rintro _ ⟨y, rfl⟩
    exact cover ⟨y.val, y.property, rfl⟩
  obtain ⟨u, hu, _⟩ := unique_lift ⊤ b ((S ^ m).comp Q.subtype) (T ^ n)
    (hr.trans (Submodule.map_mono le_top)) (inf_le_right.trans kill)
  have lift (y : Q) : ∃ z ∈ P, b z = (S ^ m) y.val ∧ u y = (T ^ n) z := by
    obtain ⟨z, hz, e⟩ := cover (Submodule.mem_map_of_mem y.property)
    exact ⟨z, hz, e, hu y z trivial e⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz, _, e⟩ := lift y
    exact ⟨z, hz, e.symm⟩
  · intro y
    obtain ⟨z, _, e, h⟩ := lift y
    rw [h, hp, e, pow_add]
    rfl
  · intro x hx
    rw [pow_add]
    exact hu _ _ trivial (hp m x)

end GoldbachCircleToolkit.DelayedLift
