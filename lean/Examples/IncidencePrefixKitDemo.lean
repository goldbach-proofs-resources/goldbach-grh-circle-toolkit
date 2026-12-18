import GoldbachCircleToolkit.IncidencePrefixKit

/-!
# Simultaneous truncations and representatives

The first example keeps the same sets as the truncation level varies.
The second finds distinct representatives above vertex-specific cutoffs.
-/

namespace GoldbachCircleToolkit.IncidencePrefixDemo

open Finset IncidencePrefix
open scoped Classical

variable {α β : Type*} {I : Finset β} {f : β → Finset α} {u : β → α → ℝ}
  {d : ℕ} {sel : β → Finset α}

theorem clipped (good : Shares I f u d sel) (i : β) (hi : i ∈ I)
    (nn : ∀ x ∈ f i,0 ≤ u i x) (C : ℝ) (cp : 0 ≤ C) :
    ∑ x ∈ f i,min (u i x) C ≤
      (d:ℝ)*(∑ x ∈ sel i,min (u i x) C)+((d:ℝ)-1)*C :=
  (good.1 i hi).2 (fun x => min (u i x) C) C cp (fun _ _ => min_le_right ..)
    (fun x hx => le_min (nn x ((good.1 _ hi).1 hx)) cp)
    (fun _ _ _ _ le => min_le_min le le_rfl)

theorem threshold_choice (dp : 0 < d) (lim : degree I f d)
    (cut : β → ℝ) (many : ∀ i ∈ I,d ≤ ((f i).filter fun x => cut i ≤ u i x).card) :
    ∃ g : ↥I → α,Function.Injective g ∧
      ∀ i : ↥I,g i ∈ f i.val ∧ cut i.val ≤ u i.val (g i) := by
  obtain ⟨S,good⟩ := distribute I f u dp lim
  have some_item (i : ↥I) : ∃ x ∈ S i.val,cut i.val ≤ u i.val x := by
    have count := good.tails i.property dp (cut i.val)
    have pos := (Nat.div_pos (many _ i.property) dp).trans_le count
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,mem_filter.mp hx⟩
  choose g hg high using some_item
  refine ⟨g,?_,fun i => ⟨(good.1 _ i.property).1 (hg i),high i⟩⟩
  intro i j eq
  apply Subtype.ext
  by_contra ne
  exact disjoint_left.mp (good.2 _ i.property _ j.property ne) (hg i) (eq.symm ▸ hg j)

end GoldbachCircleToolkit.IncidencePrefixDemo
