/-
Identify equivariant sections on a transitive orbit with stabilizer-fixed values.
Main results include CocycleSections.equivariantSections, CocycleSections.stabilizerFixed, CocycleSections.evaluate_bijective, CocycleSections.evaluationEquiv, CocycleSections.evaluationEquiv_symm_apply.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
/-
Equivariant sections of a linear cocycle over a transitive action.

Evaluation at a base point identifies sections with stabilizer-fixed
vectors. Neither the group nor the index type needs to be finite.
Original toolkit generalization of the contributors' orbit transport
argument. The fiber maps are only required to be linear.
-/

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.GroupAction.Basic

namespace GoldbachCircleToolkit.CocycleSections

variable {R G I V : Type*} [Semiring R] [Group G] [MulAction G I]
  [AddCommMonoid V] [Module R V]

/-- Sections respecting all specified transport maps. -/
def equivariantSections (t : G → I → Module.End R V) : Submodule R (I → V) := {
  carrier := {s | ∀ g i, t g i (s i) = s (g • i)}
  zero_mem' := fun _ _ => map_zero _, add_mem' := by
    intro s u hs hu g i
    rw [Pi.add_apply,Pi.add_apply,map_add,hs,hu]
  smul_mem' := by
    intro r s hs g i
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hs]
}

/-- Vectors unchanged by the loops based at a chosen point. -/
def stabilizerFixed (t : G → I → Module.End R V) (i : I) : Submodule R V := {
  carrier := {v | ∀ g, g • i = i → t g i v = v}
  zero_mem' := fun _ _ => map_zero _, add_mem' := by
    intro s u hs hu g hg
    rw [map_add,hs _ hg,hu _ hg]
  smul_mem' := by
    intro r s hs g hg
    rw [map_smul,hs _ hg]
}

/-- The evaluation map takes values in stabilizer invariants even when
there are other orbits and the transport law is not assumed. -/
def evaluate (t : G → I → Module.End R V) (i : I) :
    equivariantSections t →ₗ[R] stabilizerFixed t i where
  toFun s := ⟨s.val i,fun g hg => (s.property g i).trans (congrArg s.val hg)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A section is uniquely determined on a transitive orbit. A vector in the
fiber extends precisely when it is fixed by the stabilizer. -/
theorem evaluate_bijective (t : G → I → Module.End R V) (i : I)
    (ho : ∀ j, ∃ g : G, g • i = j)
    (hm : ∀ g h j v, t (g*h) j v = t g (h • j) (t h j v)) :
    Function.Bijective (evaluate t i) := by
  constructor
  · intro x y h
    have he : x.val i = y.val i := congrArg Subtype.val h
    apply Subtype.ext
    funext j
    obtain ⟨g,rfl⟩ := ho j
    rw [← x.property g i,← y.property g i,he]
  intro v
  choose r hr using ho
  have hind (x y : G) (h : x • i = y • i) : t x i v.val = t y i v.val := by
    have hz : (y⁻¹ * x) • i = i := by rw [mul_smul,h,inv_smul_smul]
    calc
      _ = t (y * (y⁻¹ * x)) i v.val := by rw [mul_inv_cancel_left]
      _ = _ := by rw [hm,hz,v.property _ hz]
  let s : I → V := fun j => t (r j) i v.val
  have hs : s ∈ equivariantSections t := by
    intro g j
    have h := hind (g * r j) (r (g • j)) (by rw [mul_smul,hr,hr])
    rw [hm,hr] at h
    exact h
  exact ⟨⟨s,hs⟩,Subtype.ext (v.property _ (hr i))⟩

/-- The linear isomorphism evaluates at the supplied point. -/
noncomputable def evaluationEquiv (t : G → I → Module.End R V) (i : I)
    (ho : ∀ j, ∃ g : G, g • i = j)
    (hm : ∀ g h j v, t (g*h) j v = t g (h • j) (t h j v)) :
    equivariantSections t ≃ₗ[R] stabilizerFixed t i :=
  LinearEquiv.ofBijective _ (evaluate_bijective t i ho hm)

/-- Transporting back from the fiber recovers the given section values
without choosing representatives in subsequent calculations. -/
theorem evaluationEquiv_symm_apply (t : G → I → Module.End R V) (i : I)
    (ho : ∀ j, ∃ g : G, g • i = j)
    (hm : ∀ g h j v, t (g*h) j v = t g (h • j) (t h j v))
    (v : stabilizerFixed t i) (g : G) :
    ((evaluationEquiv t i ho hm).symm v).val (g • i) = t g i v.val := by
  let e := evaluationEquiv t i ho hm
  have he : (e.symm v).val i = v.val := congrArg Subtype.val (e.apply_symm_apply v)
  exact ((e.symm v).property g i).symm.trans (congrArg (t g i) he)

end GoldbachCircleToolkit.CocycleSections
