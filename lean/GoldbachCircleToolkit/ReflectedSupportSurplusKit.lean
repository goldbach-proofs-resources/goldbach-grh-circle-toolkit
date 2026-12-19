/-
Copyright (c) 2026 LogTruSoul. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the author's independent Goldbach release, commit
388a5f38310981e6fec4bacf7f70c546f02f2adf. See the attribution card.
-/
import Mathlib.Data.Finset.Card

/-! Inclusion-exclusion for reflected finite supports with arbitrary deletion.
The map only needs to be an involution on the finite carrier.
-/

open Classical Finset

namespace GoldbachCircleToolkit.ReflectedSupportSurplus

/-- Points of the carrier in the first support whose reflected point lies in the second. -/
noncomputable def meetings {α : Type*} (U : Finset α) (r : α → α) (P Q : α → Prop) :
    Finset α :=
  U.filter (fun a => P a ∧ Q (r a))

/-- Identify the meeting points with the intersection of the first support and
the reflected second support. -/
theorem meetings_eq_inter_image {α : Type*} [DecidableEq α] (U : Finset α)
    (r : α → α) (P Q : α → Prop) (hclosed : ∀ a ∈ U, r a ∈ U)
    (hinv : ∀ a ∈ U, r (r a) = a) :
    meetings U r P Q = (U.filter P) ∩ ((U.filter Q).image r) := by
  classical
  ext a
  simp only [meetings, mem_filter, mem_inter, mem_image]
  constructor
  · rintro ⟨ha, hp, hq⟩
    exact ⟨⟨ha, hp⟩, r a, ⟨hclosed a ha, hq⟩, hinv a ha⟩
  · rintro ⟨⟨ha, hp⟩, b, ⟨hb, hq⟩, rfl⟩
    exact ⟨ha, hp, by rwa [hinv b hb]⟩

/-- Any cardinality surplus of the two supports forces at least as many meetings. -/
theorem card_add_card_le_carrier_add_meetings {α : Type*} [DecidableEq α] (U : Finset α)
    (r : α → α) (P Q : α → Prop) (hclosed : ∀ a ∈ U, r a ∈ U)
    (hinv : ∀ a ∈ U, r (r a) = a) :
    (U.filter P).card + (U.filter Q).card ≤ U.card + (meetings U r P Q).card := by
  classical
  let A := U.filter P
  let B := U.filter Q
  let C := B.image r
  have hC : C.card = B.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have haU := (mem_filter.mp ha).1
    have hbU := (mem_filter.mp hb).1
    calc
      a = r (r a) := (hinv a haU).symm
      _ = r (r b) := congrArg r hab
      _ = b := hinv b hbU
  have hUnion : A ∪ C ⊆ U := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact (mem_filter.mp ha).1
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact hclosed b (mem_filter.mp hb).1
  have hBound := card_le_card hUnion
  have hIdentity := card_union_add_card_inter A C
  rw [meetings_eq_inter_image U r P Q hclosed hinv]
  change A.card + B.card ≤ U.card + (A ∩ C).card
  omega

/-- The reflected-support bound with the size of an arbitrary forbidden set charged
against the surplus. The forbidden set can include points outside the carrier. -/
theorem card_add_card_le_carrier_add_remaining_add_forbidden {α : Type*}
    [DecidableEq α] (U : Finset α) (r : α → α) (P Q : α → Prop) (E : Finset α)
    (hclosed : ∀ a ∈ U, r a ∈ U) (hinv : ∀ a ∈ U, r (r a) = a) :
    (U.filter P).card + (U.filter Q).card ≤
      U.card + ((meetings U r P Q) \ E).card + E.card := by
  have hMeet := card_add_card_le_carrier_add_meetings U r P Q hclosed hinv
  have hSplit := card_sdiff_add_card_inter (meetings U r P Q) E
  have hDeleted := card_le_card (inter_subset_right : meetings U r P Q ∩ E ⊆ E)
  omega

end GoldbachCircleToolkit.ReflectedSupportSurplus
