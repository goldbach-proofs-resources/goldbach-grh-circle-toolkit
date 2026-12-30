/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.KernelLiftKit

/-!
# A lift reaching only a proper part of the intermediate kernel

The map `q` sends `(a,b,c)` to `((b,c),0)`, and `r` reads the coordinate
`c`. The last axis in the intermediate space is killed by `r` and missed
by `q`. Lifting `((t,0),0)` to `(t,t,0)` gives nontrivial inverse coordinates.
-/

namespace GoldbachCircleToolkitExamples.KernelLiftKit

open LinearMap GoldbachCircleToolkit.KernelLift

/-- Over any nontrivial ring, the sheared lift splits the composite kernel
even though the full intermediate kernel cannot be lifted. -/
theorem partial_rangeDemo (R : Type*) [Ring R] [Nontrivial R] :
    let q := (inl R (R × R) R).comp (snd R R (R × R))
    let r := (snd R R R).comp (fst R (R × R) R)
    ¬ Function.Surjective q ∧ ¬ ker r ≤ range q ∧
      ∃ e : (R × R) ≃ₗ[R] ker (r.comp q),
        (∀ a t, (e (a, t)).val = (a + t, t, 0)) ∧
        ∀ x, e.symm x = (x.val.1 - x.val.2.1, x.val.2.1) := by
  intro q r
  have hmiss : ((0, 0), (1 : R)) ∉ range q := by
    rintro ⟨x, hx⟩
    exact zero_ne_one (congrArg Prod.snd hx)
  refine ⟨fun hs => hmiss (hs _), fun h => hmiss (h (show ((0, 0), (1 : R)) ∈ ker r from rfl)), ?_⟩
  let f := inl R R (R × R)
  let L := (LinearMap.id : R →ₗ[R] R).prod (inl R R R)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hq : ker q = range f := by
    apply le_antisymm
    · intro x hx
      have hx' : x.2 = 0 := congrArg Prod.fst (show q x = 0 from hx)
      exact ⟨x.1, Prod.ext rfl hx'.symm⟩
    · rintro _ ⟨a, rfl⟩
      rfl
  have hi : Function.Injective (q.comp L) := by
    intro s t h
    exact congrArg (fun z => z.1.1) h
  have him : range (q.comp L) = ker r ⊓ range q := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨rfl, L t, rfl⟩
    · rintro _ ⟨hr, ⟨a, b, c⟩, rfl⟩
      have hc : c = 0 := hr
      subst c
      exact ⟨b, rfl⟩
  let e := kernelEquiv hf hq hi him
  refine ⟨e, fun a t => ?_, fun x => ?_⟩
  · change (a + t, (0 : R × R) + (t, 0)) = _
    rw [zero_add]
  · obtain ⟨h₂, h₁⟩ := kernel_equiv_symm_coordinates hf hq hi him x
    have ht : (e.symm x).2 = x.val.2.1 := congrArg (fun z => z.1.1) h₂
    have ha : (e.symm x).1 = x.val.1 - (e.symm x).2 := congrArg Prod.fst h₁
    exact Prod.ext (ha.trans (by rw [ht])) ht

end GoldbachCircleToolkitExamples.KernelLiftKit
