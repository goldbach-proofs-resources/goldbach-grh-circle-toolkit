import GoldbachCircleToolkit.SequentialObservationKit

/-!
# Counting with overlapping views

In three dimensions, observing the other two coordinates at each
stage recovers the usual inequality for the three plane projections.
-/

open Finset GoldbachCircleToolkit.ProjectionEntropy
open GoldbachCircleToolkit.ProjectionEntropy.SideInformation
open scoped Classical

namespace GoldbachCircleToolkit.SequentialObservationDemo

variable {α : Type*} {X : Finset (α × α × α)}

def axis : Fin 3 → (α × α × α) → α :=
  ![fun p => p.1,fun p => p.2.1,fun p => p.2.2]

def plane : Fin 3 → (α × α × α) → (α × α) :=
  ![fun p => p.2,fun p => (p.1,p.2.2),fun p => (p.1,p.2.1)]

theorem planes (X : Finset (α × α × α)) :
    (X.card:ℝ)^2 ≤ ∏ i : Fin 3,((X.image (plane i)).card:ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl|ne
  · simp
  have r : reveals X univ plane axis := by
    intro i _ j _ lt x _ y _ e
    fin_cases i <;> fin_cases j <;> first | contradiction | (simp [axis,plane,Prod.ext_iff] at e ⊢; aesop)
  have unique (i : Fin 3) : Function.Injective (join (plane i) (axis i : (α × α × α) → α)) := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    fin_cases i <;> simp [plane,axis,join] at h ⊢ <;> tauto
  have cap (i : Fin 3) (_ : i ∈ univ) (x) (hx : x ∈ X) :
      mass X (join (plane i) (axis i)) x ≤ 1 := by
    have one : fibre X (join (plane i) (axis i)) (join (plane i) (axis i) x) = {x} := by
      ext y
      rw [in_fibre,mem_singleton]
      exact ⟨fun p => unique i p.2,by rintro rfl;exact ⟨hx,rfl⟩⟩
    simp [mass,one]
  have bound := product_bound (M:=fun _ => 1) (L:=fun i => ((X.image (plane i)).card:ℝ))
    ne r (Nat.cast_le.mpr card_image_le) (fun i _ => by
      apply le_of_eq
      congr 3
      exact Subsingleton.elim _ _) cap
  simp only [card_univ,Fintype.card_fin,mul_one] at bound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < X.card)
  exact le_trans (le_of_eq (by ring)) bound

end GoldbachCircleToolkit.SequentialObservationDemo
