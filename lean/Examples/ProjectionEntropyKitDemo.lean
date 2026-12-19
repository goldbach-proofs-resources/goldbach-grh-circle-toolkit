import GoldbachCircleToolkit.ProjectionEntropyKit

/-!
# Two observations of a pair

Tags can have arbitrary multiplicity. Rows with the same tag must have
equal or reversed endpoints. The same ordered pair may have many tags.
-/

open Finset GoldbachCircleToolkit.ProjectionEntropy
open scoped Classical

namespace GoldbachCircleToolkit.ProjectionEntropyDemo

variable {α β γ δ : Type*} {X : Finset α} {u : α → β × β} {g : α → γ}

def endpoint (u : α → β × β) (i : Bool) (x : α) :=
  if i then (u x).1 else (u x).2

/-- Count distinct ordered pairs after forgetting the tag. -/
theorem endpointsDemo (key : Set.InjOn (join u g) ↑X)
    (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → u y=u x ∨ u y=(u x).swap) :
    Capacity X u g (endpoint u) 2 := by
  refine ⟨key,?_⟩
  intro Y sub
  let A := Y.image (endpoint u true)
  let B := Y.image (endpoint u false)
  let D := A ×ˢ B
  have hit (x) (hx : x ∈ Y) : u x ∈ D :=
    mem_product.mpr ⟨mem_image_of_mem (endpoint u true) hx,
      mem_image_of_mem (endpoint u false) hx⟩
  have cover : pairs Y u g ⊆ D.image (fun z => (z,z)) ∪ D.image (fun z => (z,z.swap)) := by
    intro p hp
    obtain ⟨x,hx,y,hy,t,rfl⟩ := pair_mem.mp hp
    rcases agree x (sub hx) y (sub hy) t with e|e
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨u x,hit x hx,by rw [e]⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨u x,hit x hx,by rw [e]⟩))
  have h : (pairs Y u g).card ≤ D.card+D.card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  have v : volume Y (endpoint u) = (D.card:ℝ) := by
    rw [volume,Fintype.prod_bool]
    unfold D A B
    rw [card_product,Nat.cast_mul]
  rw [v,two_mul]
  exact_mod_cast h

/-- The same bound works after conditioning on any extra observation s. -/
theorem taggedDemo (ne : X.Nonempty) (key : Set.InjOn (join u g) ↑X)
    (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → u y=u x ∨ u y=(u x).swap)
    (s : α → δ) (n : ℕ) (hn : 0 < n) (small : (X.card:ℝ) < 2^n) :
    Real.log X.card+entropy X (join s u)-entropy X (join s g)-entropy X s ≤
      (∑ i,(entropy X (join s (endpoint u i))-entropy X s))+overhead 2 n 2 2 := by
  simpa only [Fintype.card_bool] using collision_entropy (endpointsDemo key agree)
    s ne (by norm_num) hn (by norm_num) small

end GoldbachCircleToolkit.ProjectionEntropyDemo
