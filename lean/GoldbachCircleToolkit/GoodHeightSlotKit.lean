import Mathlib

/-!
# A good-height slot for a finite set of real ordinates

Given a finite set `S`, an ordinate map `ordinate : α → ℝ` and a real `T`, there is a point `u`
in the closed interval `[T, T + 1]` whose distance to every `ordinate a`, `a ∈ S`, is at least
`1 / (2 * (S.card + 1))`. The proof is a finite pigeonhole: the interval is cut into
`S.card + 1` slots spaced `1 / (S.card + 1)` apart, a single ordinate can spoil at most one
slot, and at most `S.card` of the `S.card + 1` slots are spoiled.

For `1 ≤ S.card` the same argument with `S.card` slots spaced `1 / S.card` apart gives the
sharper constant `1 / (2 * S.card)` (`exists_goodHeight_sharp`). The `S.card + 1` form is kept
because it applies to every finite `S`, including `S = ∅`, where a grid of `S.card` slots
cannot be indexed.

## Main declarations

* `exists_goodHeight`: the `1 / (2 * (S.card + 1))` bound for every finite `S`;
* `exists_goodHeight_sharp`: the `1 / (2 * S.card)` bound under `1 ≤ S.card`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

namespace GoldbachCircleToolkit.GoodHeightSlot

private lemma card_filter_le_one {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ s, ∀ y ∈ s, P x → P y → x = y) :
    (s.filter P).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  exact h x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem exists_goodHeight {α : Type*} (S : Finset α) (ordinate : α → ℝ) (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1), ∀ a ∈ S, (1 : ℝ) / (2 * (1 + (S.card : ℝ))) ≤ |u - ordinate a| := by
  classical
  let d : ℝ := 1 / (2 * (1 + (S.card : ℝ)))
  let K : Finset ℕ := Finset.range (S.card + 1)
  let u : ℕ → ℝ := fun k => T + (k : ℝ) / ((S.card : ℝ) + 1)
  let B : Finset ℕ := S.biUnion (fun a => K.filter (fun k => |u k - ordinate a| < d))
  have hd_two : 2 * d = 1 / ((S.card : ℝ) + 1) := by
    simp only [d]
    field_simp
    ring
  have hpair : ∀ a ∈ S, ∀ x ∈ K, ∀ y ∈ K,
      |u x - ordinate a| < d → |u y - ordinate a| < d → x = y := by
    intro a ha x hx y hy hpx hpy
    by_contra hne
    have key : ∀ x y : ℕ, x < y → |u x - ordinate a| < d → |u y - ordinate a| < d → False := by
      intro x y hxy hpx hpy
      have hdiff : |u x - u y| < 2 * d := by
        have h1 : |u x - u y| ≤ |u x - ordinate a| + |u y - ordinate a| := by
          have h := abs_add_le (u x - ordinate a) (ordinate a - u y)
          rw [show u x - ordinate a + (ordinate a - u y) = u x - u y by ring] at h
          rwa [abs_sub_comm (ordinate a) (u y)] at h
        nlinarith [hpx, hpy]
      have huv : u y - u x = ((y - x : ℕ) : ℝ) / ((S.card : ℝ) + 1) := by
        simp only [u]
        rw [Nat.cast_sub (Nat.le_of_lt hxy)]
        ring
      have hge : (1 : ℝ) / ((S.card : ℝ) + 1) ≤ |u x - u y| := by
        have hnum : (1 : ℝ) ≤ ((y - x : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hxy)
        have hden : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
        calc (1 : ℝ) / ((S.card : ℝ) + 1) ≤ ((y - x : ℕ) : ℝ) / ((S.card : ℝ) + 1) :=
              div_le_div_of_nonneg_right hnum hden.le
          _ = |u x - u y| := by
              rw [abs_sub_comm, huv]
              rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le)]
      linarith
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key x y hlt hpx hpy
    · exact key y x hlt hpy hpx
  have hcardB : B.card ≤ S.card := by
    calc B.card ≤ ∑ a ∈ S, (K.filter (fun k => |u k - ordinate a| < d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ S, 1 := by
          refine Finset.sum_le_sum ?_
          intro a ha
          exact card_filter_le_one K _ (hpair a ha)
      _ = S.card := by simp
  have hproper : ¬ K ⊆ B := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hKcard : K.card = S.card + 1 := by simp [K]
    omega
  obtain ⟨k, hkK, hkB⟩ := Finset.not_subset.mp hproper
  refine ⟨u k, ?_, ?_⟩
  · constructor
    · have hnonneg : (0 : ℝ) ≤ (k : ℝ) / ((S.card : ℝ) + 1) := by positivity
      simp only [u]
      linarith
    · have hk : k ≤ S.card := by
        have : k < S.card + 1 := by simpa [K] using hkK
        omega
      have hfrac : (k : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.le_succ_of_le hk
      simp only [u]
      linarith
  · intro a ha
    have hnot : k ∉ K.filter (fun k => |u k - ordinate a| < d) := by
      intro hmem
      exact hkB (Finset.mem_biUnion.mpr ⟨a, ha, hmem⟩)
    by_contra hlt
    rw [not_le] at hlt
    exact hnot (Finset.mem_filter.mpr ⟨hkK, hlt⟩)

/-- **The sharp constant, `N ≥ 1`.**  If `1 ≤ S.card` then the interval `[T, T + 1]` contains a
point at distance at least `1 / (2 * S.card)` from every `ordinate a`, `a ∈ S`.

The grid here has `S.card` slots spaced `1 / S.card` apart, so a single ordinate can spoil at
most one of them and `S.card` ordinates leave a slot free. -/
theorem exists_goodHeight_sharp {α : Type*} (S : Finset α) (ordinate : α → ℝ) (T : ℝ)
    (hN : 1 ≤ S.card) :
    ∃ u ∈ Set.Icc T (T + 1),
      ∀ a ∈ S, (1 : ℝ) / (2 * (S.card : ℝ)) ≤ |u - ordinate a| := by
  classical
  have hNpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hN)
  let d : ℝ := 1 / (2 * (S.card : ℝ))
  let K : Finset ℕ := Finset.range (S.card + 1)
  let u : ℕ → ℝ := fun k => T + (k : ℝ) / (S.card : ℝ)
  let B : Finset ℕ := S.biUnion (fun a => K.filter (fun k => |u k - ordinate a| < d))
  have hd_two : 2 * d = 1 / (S.card : ℝ) := by
    simp only [d]
    field_simp
  have hpair : ∀ a ∈ S, ∀ x ∈ K, ∀ y ∈ K,
      |u x - ordinate a| < d → |u y - ordinate a| < d → x = y := by
    intro a ha x hx y hy hpx hpy
    by_contra hne
    have key : ∀ x y : ℕ, x < y → |u x - ordinate a| < d → |u y - ordinate a| < d → False := by
      intro x y hxy hpx hpy
      have hdiff : |u x - u y| < 2 * d := by
        have h1 : |u x - u y| ≤ |u x - ordinate a| + |u y - ordinate a| := by
          have h := abs_add_le (u x - ordinate a) (ordinate a - u y)
          rw [show u x - ordinate a + (ordinate a - u y) = u x - u y by ring] at h
          rwa [abs_sub_comm (ordinate a) (u y)] at h
        nlinarith [hpx, hpy]
      have huv : u y - u x = ((y - x : ℕ) : ℝ) / (S.card : ℝ) := by
        simp only [u]
        rw [Nat.cast_sub (Nat.le_of_lt hxy)]
        ring
      have hge : (1 : ℝ) / (S.card : ℝ) ≤ |u x - u y| := by
        have hnum : (1 : ℝ) ≤ ((y - x : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hxy)
        calc (1 : ℝ) / (S.card : ℝ) ≤ ((y - x : ℕ) : ℝ) / (S.card : ℝ) :=
              div_le_div_of_nonneg_right hnum hNpos.le
          _ = |u x - u y| := by
              rw [abs_sub_comm, huv]
              rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
      linarith
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key x y hlt hpx hpy
    · exact key y x hlt hpy hpx
  have hcardB : B.card ≤ S.card := by
    calc B.card ≤ ∑ a ∈ S, (K.filter (fun k => |u k - ordinate a| < d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ S, 1 := by
          refine Finset.sum_le_sum ?_
          intro a ha
          exact card_filter_le_one K _ (hpair a ha)
      _ = S.card := by simp
  have hproper : ¬ K ⊆ B := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hKcard : K.card = S.card + 1 := by simp [K]
    omega
  obtain ⟨k, hkK, hkB⟩ := Finset.not_subset.mp hproper
  refine ⟨u k, ?_, ?_⟩
  · constructor
    · have hnonneg : (0 : ℝ) ≤ (k : ℝ) / (S.card : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hNpos.le
      simp only [u]
      linarith
    · have hk : k ≤ S.card := by
        have : k < S.card + 1 := by simpa [K] using hkK
        omega
      have hfrac : (k : ℝ) / (S.card : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        exact_mod_cast hk
      simp only [u]
      linarith
  · intro a ha
    have hnot : k ∉ K.filter (fun k => |u k - ordinate a| < d) := by
      intro hmem
      exact hkB (Finset.mem_biUnion.mpr ⟨a, ha, hmem⟩)
    by_contra hlt
    rw [not_le] at hlt
    exact hnot (Finset.mem_filter.mpr ⟨hkK, hlt⟩)

end GoldbachCircleToolkit.GoodHeightSlot
