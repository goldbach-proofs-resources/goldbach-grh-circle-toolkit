import GoldbachCircleToolkit.RetainedSupportKit

/-!
# A positivity certificate for retaining a chosen index
-/

namespace GoldbachCircleToolkit.RetainedSupportDemo

open Finset RetainedSupport

/-- A functional that is positive on every original summand rules out
vanishing subsums. No sign condition is imposed on the new coefficients. -/
theorem positive_terms {α F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup V] [Module F V] [DecidableEq α] (v : α → V) (p : α → F)
    (S : Finset α) (i : α) (hi : i ∈ S) (f : V →ₗ[F] F)
    (pos : ∀ j ∈ S,0 < f (p j • v j)) :
    ∃ U ⊆ S,i ∈ U ∧ LinearIndepOn F v U ∧ ∃ q : α → F,
      (∀ j ∈ U,q j ≠ 0) ∧ ∑ j ∈ U,q j • v j=∑ j ∈ S,p j • v j := by
  apply retain (p:=p) hi rfl
  intro T sub mem zero
  have h := sum_pos (fun j hj => pos j (sub hj)) (show T.Nonempty from ⟨i,mem⟩)
  rw [←map_sum,zero,map_zero] at h
  exact lt_irrefl _ h

end GoldbachCircleToolkit.RetainedSupportDemo
