import GoldbachCircleToolkit.GoodHeightSlotKit

/-!
# Examples for `GoodHeightSlotKit`

Instances of `exists_goodHeight` for the empty set and for `1000` points of `Fin 1000`, the
sharp `1 / 2` bound for a single ordinate, and two lattice computations showing that the slot
grid is attained.  The `sharp` examples exercise `exists_goodHeight_sharp` at `S.card = 1` and
`S.card = 1000`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

namespace GoldbachCircleToolkit.GoodHeightSlot

theorem goodHeightSlotKitDemo {α : Type*} (S : Finset α) (ordinate : α → ℝ) (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1),
      ∀ a ∈ S, (1 : ℝ) / (2 * (1 + (S.card : ℝ))) ≤ |u - ordinate a| :=
  exists_goodHeight S ordinate T

theorem demo_empty {α : Type*} (ordinate : α → ℝ) (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1),
      ∀ a ∈ (∅ : Finset α),
        (1 : ℝ) / (2 * (1 + ((∅ : Finset α).card : ℝ))) ≤ |u - ordinate a| :=
  exists_goodHeight (∅ : Finset α) ordinate T

theorem demo_empty_constant {α : Type*} :
    (1 : ℝ) / (2 * (1 + ((∅ : Finset α).card : ℝ))) = 1 / 2 := by
  norm_num [Finset.card_empty]

theorem demo_large_card (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1), ∀ a : Fin 1000, (1 : ℝ) / 2002 ≤ |u - (a : ℝ)| := by
  have h := exists_goodHeight (Finset.univ : Finset (Fin 1000))
    (fun a : Fin 1000 => (a : ℝ)) T
  have hd : (1 : ℝ) / (2 * (1 + ((Finset.univ : Finset (Fin 1000)).card : ℝ))) = 1 / 2002 := by
    norm_num [Finset.card_univ, Fintype.card_fin]
  rw [hd] at h
  simpa using h

theorem demo_singleton_slot_tight (T : ℝ) :
    |(T + (0 : ℝ) / 2) - (T + 1 / 4)| = 1 / 4 ∧
      |(T + (1 : ℝ) / 2) - (T + 1 / 4)| = 1 / 4 := by
  constructor
  · rw [show T + (0 : ℝ) / 2 - (T + 1 / 4) = -(1 / 4) by ring]
    norm_num
  · rw [show T + (1 : ℝ) / 2 - (T + 1 / 4) = 1 / 4 by ring]
    norm_num

theorem demo_singleton_grid_tight (T : ℝ) (k : ℕ) (hk : k = 0 ∨ k = 1) :
    |(T + (k : ℝ) / 2) - (T + 1 / 4)| ≤ 1 / 4 := by
  rcases hk with rfl | rfl
  · rw [show T + ((0 : ℕ) : ℝ) / 2 - (T + 1 / 4) = -(1 / 4) by ring]
    norm_num
  · rw [show T + ((1 : ℕ) : ℝ) / 2 - (T + 1 / 4) = 1 / 4 by ring]
    norm_num

theorem demo_two_point_optimal (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |u - 1 / 4| ≤ 1 / 4 ∨ |u - 3 / 4| ≤ 1 / 4 := by
  rcases le_or_gt u (1 / 2) with h | h
  · left
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  · right
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]

theorem demo_singleton_global_sharp (T x : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1), (1 : ℝ) / 2 ≤ |u - x| := by
  by_cases h : x ≤ T + 1 / 2
  · refine ⟨T + 1, ?_, ?_⟩
    · constructor <;> linarith
    · rw [abs_of_nonneg] <;> linarith
  · have hx : T + 1 / 2 < x := by linarith
    refine ⟨T, ?_, ?_⟩
    · constructor <;> linarith
    · rw [abs_of_nonpos] <;> linarith

theorem demo_singleton_global_optimal (T u : ℝ) (hu : u ∈ Set.Icc T (T + 1)) :
    |u - (T + 1 / 2)| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

theorem demo_sharp_large_card (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1), ∀ a : Fin 1000, (1 : ℝ) / 2000 ≤ |u - (a : ℝ)| := by
  have h := exists_goodHeight_sharp (Finset.univ : Finset (Fin 1000))
    (fun a : Fin 1000 => (a : ℝ)) T (by simp)
  have hd : (1 : ℝ) / (2 * ((Finset.univ : Finset (Fin 1000)).card : ℝ)) = 1 / 2000 := by
    norm_num [Finset.card_univ, Fintype.card_fin]
  rw [hd] at h
  simpa using h

theorem demo_sharp_singleton (T x : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1), (1 : ℝ) / 2 ≤ |u - x| := by
  simpa using exists_goodHeight_sharp ({x} : Finset ℝ) (fun y => y) T (by simp)

end GoldbachCircleToolkit.GoodHeightSlot
