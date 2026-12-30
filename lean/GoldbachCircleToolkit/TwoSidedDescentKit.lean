/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Descent of functions invariant on two sides

`invariant_iff` identifies functions constant on the fibers of a quotient map
with left subgroup invariant and right kernel invariant functions.
`pullbackEquiv` realizes this identification for module-valued functions.
Refactored from an argument on products of coset spaces. No finiteness
or normality of the left subgroup is needed.
-/

namespace GoldbachCircleToolkit.TwoSidedDescent

variable {G H X V : Type*} [Group G] [Group H]

/-- Invariance under left translations by `A` and right translations by the kernel. -/
def Invariant (π : G →* H) (A : Subgroup G) (f : G → V) : Prop :=
  (∀ u ∈ A, ∀ y, f (u*y) = f y) ∧ (∀ x t, π t = 1 → f (x*t) = f x)

variable (π : G →* H) (A : Subgroup G) (q : H → X)
    (hq : ∀ x y : H, q x = q y ↔ x * y⁻¹ ∈ A.map π)

include hq in
/-- The coset test is performed in the target group. In particular one
can use concrete labels for cosets instead of a quotient type. -/
theorem invariant_iff (f : G → V) :
    Invariant π A f ↔ ∀ x y, q (π x) = q (π y) → f x = f y := by
  constructor
  · rintro ⟨hl,hr⟩ x y he
    obtain ⟨u,hu,heq⟩ := Subgroup.mem_map.mp ((hq _ _).mp he)
    have hk : π ((u*y)⁻¹*x) = 1 := by
      rw [map_mul,map_inv,map_mul,heq,inv_mul_cancel_right,inv_mul_cancel]
    calc
      f x = f ((u*y) * ((u*y)⁻¹*x)) := by rw [mul_inv_cancel_left]
      _ = f (u*y) := hr _ _ hk
      _ = f y := hl _ hu y
  intro h
  constructor
  · intro u hu y
    apply h
    rw [hq,map_mul,mul_inv_cancel_right]
    exact Subgroup.mem_map.mpr ⟨u,hu,rfl⟩
  intro x t ht
  apply h
  rw [map_mul,ht,mul_one]

variable (hs : Function.Surjective (q ∘ π))

include hq hs in
/-- Once all labels occur, a function with both invariances descends uniquely. -/
theorem unique_descent (f : G → V) (hf : Invariant π A f) :
    ∃! g : X → V, ∀ x, g (q (π x)) = f x := by
  choose s h using hs
  have he : ∀ a, q (π (s a)) = a := h
  refine ⟨fun a => f (s a),fun x => (invariant_iff π A q hq f).mp hf _ _ (he _),?_⟩
  intro g hg
  funext a
  exact (congrArg g (he a).symm).trans (hg (s a))

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- Both translation conditions are preserved by pointwise linear combinations. -/
def invariantSpace : Submodule R (G → V) :=
  Submodule.ofLinearComb {f | Invariant π A f}
    ⟨0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (by
      intro f hf g hg a b
      exact ⟨fun u hu y => congrArg₂ (fun x z : V => a • x + b • z)
          (hf.1 u hu y) (hg.1 u hu y),
        fun x t ht => congrArg₂ (fun y z : V => a • y + b • z)
          (hf.2 x t ht) (hg.2 x t ht)⟩)

/-- Pullback is a linear equivalence from functions on labels to the invariant space. -/
noncomputable def pullbackEquiv (hq : ∀ x y : H, q x = q y ↔ x * y⁻¹ ∈ A.map π)
    (hs : Function.Surjective (q ∘ π)) : (X → V) ≃ₗ[R] invariantSpace π A R V :=
  let L : (X → V) →ₗ[R] invariantSpace π A R V := {
    toFun := fun g => ⟨g ∘ q ∘ π,(invariant_iff π A q hq _).mpr
      (fun _ _ he => congrArg g he)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  LinearEquiv.ofBijective L (by
    constructor
    · intro f g h
      funext a
      obtain ⟨x,rfl⟩ := hs a
      exact congrArg (fun z : invariantSpace π A R V => z.val x) h
    intro f
    obtain ⟨g,hg,_⟩ := unique_descent π A q hq hs f.val f.property
    exact ⟨g,Subtype.ext (funext hg)⟩)

theorem pullbackEquiv_apply (hq : ∀ x y : H, q x = q y ↔ x * y⁻¹ ∈ A.map π)
    (hs : Function.Surjective (q ∘ π)) (g : X → V) (x : G) :
    (pullbackEquiv π A q R V hq hs g).val x = g (q (π x)) := rfl

end GoldbachCircleToolkit.TwoSidedDescent
