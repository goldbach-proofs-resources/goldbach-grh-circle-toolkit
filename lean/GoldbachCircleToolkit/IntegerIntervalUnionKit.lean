/-
Copyright (c) 2026 heyishengrou. Released under Apache-2.0.
Original development with OpenAI GPT-6 in Codex.

Equal-length half-open integer intervals. Theorem card_eq computes the union
size from adjacent gaps, card_succ gives its exact first difference, and
marginal_antitone proves that the gain decreases weakly with the width.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace GoldbachCircleToolkit.IntegerIntervalUnion

open Finset

/-- Integers in at least one interval [a, a + w) with a in s. -/
def covered (s : Finset ℤ) (w : ℕ) : Finset ℤ :=
  s.biUnion fun a => Ico a (a + (w : ℤ))

/-- Consecutive distances on a nondecreasing list. Repeated starts give zero. -/
def gaps (xs : List ℤ) : List ℕ :=
  xs.zipWith (fun a b => (b - a).toNat) xs.tail

/-- The contribution from all starts except the last. -/
def cappedSum (w : ℕ) (ds : List ℕ) : ℕ :=
  (ds.map (fun d => min w d)).sum

/-- Count gaps that strictly exceed the width. -/
def longer (w : ℕ) (ds : List ℕ) : ℕ :=
  (ds.filter (fun d => decide (w < d))).length

theorem mem_covered {s : Finset ℤ} {w : ℕ} {x : ℤ} :
    x ∈ covered s w ↔ ∃ a ∈ s, a ≤ x ∧ x < a + (w : ℤ) := by
  simp [covered]

/-- When b is the least old start, inserting a ≤ b adds exactly the
points of the new interval to the left of b. This includes a = b. -/
theorem card_insert_least {s : Finset ℤ} {a b : ℤ} (w : ℕ) (hab : a ≤ b)
    (hb : b ∈ s) (hle : ∀ c ∈ s, b ≤ c) :
    (covered (insert a s) w).card = min w (b - a).toNat + (covered s w).card := by
  let part := Ico a (min (a + (w : ℤ)) b)
  have split : covered (insert a s) w = part ∪ covered s w := by
    ext x
    rw [mem_covered, mem_union, mem_covered]
    constructor
    · rintro ⟨c, hc, lo, hi⟩
      rcases mem_insert.mp hc with rfl | old
      · by_cases h : x < b
        · exact Or.inl (mem_Ico.mpr ⟨lo, lt_min hi h⟩)
        · exact Or.inr ⟨b, hb, by omega, by omega⟩
      · exact Or.inr ⟨c, old, lo, hi⟩
    · rintro (hx | ⟨c, hc, lo, hi⟩)
      · obtain ⟨lo, hi⟩ := mem_Ico.mp hx
        exact ⟨a, mem_insert_self _ _, lo, (lt_min_iff.mp hi).1⟩
      · exact ⟨c, mem_insert_of_mem hc, lo, hi⟩
  have sep : Disjoint part (covered s w) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨c, hc, lo, _⟩ := mem_covered.mp hy
    exact (not_lt_of_ge ((hle c hc).trans lo)) (lt_min_iff.mp (mem_Ico.mp hx).2).2
  have size : part.card = min w (b - a).toNat := by
    unfold part
    rw [Int.card_Ico]
    omega
  rw [split, card_union_of_disjoint sep, size]

/-- Evaluate the coverage without sorting again when the caller already
has a nondecreasing list. The list need not be duplicate-free. -/
theorem card_of_pairwise (xs : List ℤ) (w : ℕ) (h : xs.Pairwise (· ≤ ·)) :
    (covered xs.toFinset w).card =
      (if xs = [] then 0 else w) + cappedSum w (gaps xs) := by
  induction xs with
  | nil => simp [covered, cappedSum, gaps]
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp [covered, cappedSum, gaps, Int.card_Ico]
    | cons b rest =>
      obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
      have low : ∀ c ∈ (b :: rest).toFinset, b ≤ c := by
        intro c hc
        rcases List.mem_cons.mp (List.mem_toFinset.mp hc) with rfl | hr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs).1 c hr
      have step : gaps (a :: b :: rest) = (b - a).toNat :: gaps (b :: rest) := rfl
      rw [List.toFinset_cons, card_insert_least w (ha b (by simp)) (by simp) low, ih hs, step]
      simp [cappedSum, Nat.add_left_comm]

/-- For a nonempty set of starts, add the final width and one capped term per gap.
No enumeration of the covered integers occurs on the right. -/
theorem card_eq (s : Finset ℤ) (w : ℕ) :
    (covered s w).card =
      (if s = ∅ then 0 else w) + cappedSum w (gaps (s.sort (· ≤ ·))) := by
  have h := card_of_pairwise _ w (s.pairwise_sort (· ≤ ·))
  have empty : s.sort (· ≤ ·) = [] ↔ s = ∅ := by
    constructor
    · intro e
      simpa using congrArg List.toFinset e
    · rintro rfl
      simp
  simpa only [sort_toFinset, empty] using h

private theorem capped_succ (w : ℕ) (ds : List ℕ) :
    cappedSum (w + 1) ds = cappedSum w ds + longer w ds := by
  induction ds with
  | nil => simp [cappedSum, longer]
  | cons d ds ih =>
    unfold cappedSum longer at *
    by_cases hd : w < d <;> simp [hd] <;> omega

/-- Touching intervals (gap = w) contribute no extra term. -/
theorem card_succ (s : Finset ℤ) (w : ℕ) :
    (covered s (w+1)).card = (covered s w).card + (if s = ∅ then 0 else 1) +
      longer w (gaps (s.sort (· ≤ ·))) := by
  rw [card_eq, card_eq s w, capped_succ]
  split <;> omega

private theorem longer_le {u v : ℕ} (h : u ≤ v) (ds : List ℕ) :
    longer v ds ≤ longer u ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    unfold longer at *
    by_cases hu : u < d
    · by_cases hv : v < d <;> simp [hu, hv] <;> omega
    · have hv : ¬ v < d := by omega
      simpa [hu, hv] using ih

/-- Discrete concavity in the common width. -/
theorem marginal_antitone (s : Finset ℤ) :
    Antitone (fun w : ℕ => (covered s (w+1)).card - (covered s w).card) := by
  intro u v h
  dsimp
  rw [card_succ s v, card_succ s u]
  have := longer_le h (gaps (s.sort (· ≤ ·)))
  omega

end GoldbachCircleToolkit.IntegerIntervalUnion
