import Mathlib

/-!
# Hall's theorem with an additive deficiency

Representatives are defined on the selected subtype only. Neither the label
type nor any of the individual lists is required to be nonempty.

Contributed by lmhy006 under Apache-2.0.
-/

namespace GoldbachCircleToolkit.HallDeficiency

open Finset

variable {ι α : Type*} [DecidableEq α]

/-- A system of distinct representatives indexed by T. -/
def HasReps (N : ι → Finset α) (T : Finset ι) : Prop :=
  ∃ f : T → α, Function.Injective f ∧ ∀ x : T, f x ∈ N x

/-- The neighborhood inequalities with common slack m characterize
the existence of a selection missing at most m indices. -/
theorem hall_iff (S : Finset ι) (N : ι → Finset α) (m : ℕ) :
    (∀ X ⊆ S, X.card ≤ (X.biUnion N).card + m) ↔
      ∃ T ⊆ S, HasReps N T ∧ S.card ≤ T.card + m := by
  classical
  constructor
  · intro h
    let B : Finset (Fin m) := univ
    let L (x : S) := (N x).disjSum B
    have hall (X : Finset S) : X.card ≤ (X.biUnion L).card := by
      by_cases hx : X.Nonempty
      · let V := X.image (fun x : S => x.val)
        have hv : V ⊆ S := by
          intro x hm
          obtain ⟨y,_,rfl⟩ := mem_image.mp hm
          exact y.property
        have hc : V.card = X.card := card_image_of_injective _ Subtype.val_injective
        have hs : (V.biUnion N).disjSum B ⊆ X.biUnion L := by
          intro z hz
          rcases z with a|b
          · obtain ⟨x,hx,ha⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
            obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
            exact mem_biUnion.mpr ⟨y,hy,inl_mem_disjSum.mpr ha⟩
          · obtain ⟨x,hx⟩ := hx
            exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (mem_univ b)⟩
        refine le_trans ?_ (card_le_card hs)
        rw [card_disjSum,← hc,show B.card = m by simp [B]]
        exact h V hv
      · simp [not_nonempty_iff_eq_empty.mp hx]
    obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
    let T := S.filter fun x => ∃ hx : x ∈ S, ∃ a, f ⟨x,hx⟩ = Sum.inl a
    have ht : T ⊆ S := filter_subset ..
    have left (x : T) : ∃ a, f ⟨x,ht x.property⟩ = Sum.inl a := by
      obtain ⟨_,a,ha⟩ := (mem_filter.mp x.property).2
      exact ⟨a,ha⟩
    choose g hg using left
    refine ⟨T,ht,⟨g,?_,?_⟩,?_⟩
    · intro x y he
      apply Subtype.ext
      exact congrArg (fun u : S => u.val) (hi ((hg x).trans ((congrArg Sum.inl he).trans (hg y).symm)))
    · intro x
      have hx := hf ⟨x,ht x.property⟩
      rw [hg x] at hx
      exact inl_mem_disjSum.mp hx
    · let U := S \ T
      have hu : U ⊆ S := sdiff_subset
      have right (x : U) : ∃ b, f ⟨x,hu x.property⟩ = Sum.inr b := by
        rcases e : f ⟨x,hu x.property⟩ with a|b
        · exact ((mem_sdiff.mp x.property).2
            (mem_filter.mpr ⟨hu x.property,hu x.property,a,e⟩)).elim
        · exact ⟨b,rfl⟩
      choose k hk using right
      have hki : Function.Injective k := by
        intro x y he
        apply Subtype.ext
        exact congrArg (fun u : S => u.val) (hi ((hk x).trans ((congrArg Sum.inr he).trans (hk y).symm)))
      have hc := Fintype.card_le_of_injective k hki
      rw [Fintype.card_coe,Fintype.card_fin] at hc
      unfold U at hc
      rw [card_sdiff_of_subset ht] at hc
      omega
  · rintro ⟨T,ht,⟨f,hi,hf⟩,hm⟩ X hx
    let j : ↥(X ∩ T) → ↥T := fun x => ⟨x,(mem_inter.mp x.property).2⟩
    let g : ↥(X ∩ T) → ↥(X.biUnion N) := fun x =>
      ⟨f (j x),mem_biUnion.mpr ⟨x,(mem_inter.mp x.property).1,hf (j x)⟩⟩
    have hg : Function.Injective g := by
      intro x y he
      exact Subtype.ext (congrArg (fun u : T => u.val) (hi (show f (j x) = f (j y) from congrArg (fun u : ↥(X.biUnion N) => u.val) he)))
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe,Fintype.card_coe] at hc
    have hle := card_le_card (union_subset hx ht)
    have heq := card_union_add_card_inter X T
    omega

/-- The maximum neighborhood deficit is attained as the exact number
of omitted indices by some optimal choice of representatives. -/
theorem optimal_selection (S : Finset ι) (N : ι → Finset α) :
    ∃ T ⊆ S, HasReps N T ∧
      T.card + S.powerset.sup (fun X => X.card - (X.biUnion N).card) = S.card := by
  let d := S.powerset.sup (fun X => X.card - (X.biUnion N).card)
  have hall (X : Finset ι) (hx : X ⊆ S) : X.card ≤ (X.biUnion N).card + d := by
    have h : X.card - (X.biUnion N).card ≤ d :=
      le_sup (f:=fun V => V.card - (V.biUnion N).card) (mem_powerset.mpr hx)
    omega
  obtain ⟨T,ht,hr,hc⟩ := (hall_iff S N d).mp hall
  have hle := card_le_card ht
  have hmin := (hall_iff S N (S.card - T.card)).mpr ⟨T,ht,hr,by omega⟩
  have hd : d ≤ S.card - T.card := by
    refine Finset.sup_le fun X hx => ?_
    have h := hmin X (mem_powerset.mp hx)
    omega
  exact ⟨T,ht,hr,show T.card + d = S.card by omega⟩

end GoldbachCircleToolkit.HallDeficiency
