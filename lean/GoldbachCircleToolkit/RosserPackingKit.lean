/-
Copyright (c) 2026 Asaiuta. Released under Apache-2.0.

Exact three-bin partitions for lists of weighted objects, with a bridge from
alternating Rosser prefix tests. Main results: `partition_three` and
`partition_rosser_tail`. Original formalization; the alternating tests are
the logarithmic form of the classical linear sieve support conditions.
See Lichtman, A modification of the linear sieve, and the count of twin
primes, (3-1). This is a finite packing statement only.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

namespace GoldbachCircleToolkit.RosserPacking

variable {α : Type*} (w : α → ℝ)

/-- Each item uses at most a third of the remaining total capacity. -/
def Cubic : ℝ → List α → Prop
  | _, [] => True
  | r, x :: xs => 3 * w x ≤ r ∧ Cubic (r - w x) xs

/-- A partition into lists with no overflow. Permutation preserves multiplicities,
even when two different objects have equal weight. -/
def Partition (xs : List α) (a b c : ℝ) : Prop :=
  ∃ l m n : List α, xs.Perm (l ++ (m ++ n)) ∧
    (l.map w).sum ≤ a ∧ (m.map w).sum ≤ b ∧ (n.map w).sum ≤ c

variable {w} {xs ys : List α} {r a b c s : ℝ}

/-- The test is sufficient for every split of the total capacity, without
requiring that the objects are sorted or their weights are distinct. -/
theorem partition_three (h : Cubic w r xs) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : r ≤ a + b + c) : Partition w xs a b c := by
  induction xs generalizing r a b c with
  | nil => exact ⟨[], [], [], .refl _, by simpa, by simpa, by simpa⟩
  | cons x xs ih =>
    rw [Cubic] at h
    obtain ⟨hx, hs⟩ := h
    by_cases h₁ : w x ≤ a
    · obtain ⟨l, m, n, hp, hl, hm, hn⟩ := ih hs (sub_nonneg.mpr h₁) hb hc (by linarith)
      exact ⟨x :: l, m, n, hp.cons x, by rw [List.map_cons, List.sum_cons]; linarith, hm, hn⟩
    by_cases h₂ : w x ≤ b
    · obtain ⟨l, m, n, hp, hl, hm, hn⟩ := ih hs ha (sub_nonneg.mpr h₂) hc (by linarith)
      exact ⟨l, x :: m, n, (hp.cons x).trans List.perm_middle.symm, hl,
        by rw [List.map_cons, List.sum_cons]; linarith, hn⟩
    obtain ⟨l, m, n, hp, hl, hm, hn⟩ := ih hs ha hb (show 0 ≤ c - w x by linarith) (by linarith)
    rw [← List.append_assoc] at hp
    refine ⟨l, m, x :: n, ?_, hl, hm, by rw [List.map_cons, List.sum_cons]; linarith⟩
    rw [← List.append_assoc]
    exact (hp.cons x).trans List.perm_middle.symm

/-- Extra capacity may be carried along a packing test. -/
theorem Cubic.mono (h : Cubic w r xs) (hrs : r ≤ s) : Cubic w s xs := by
  induction xs generalizing r s with
  | nil => trivial
  | cons x xs ih =>
    rw [Cubic] at h ⊢
    exact ⟨h.1.trans hrs, ih h.2 (by linarith)⟩

/-- Append a second list at the actual residual capacity. -/
theorem cubic_append_iff : Cubic w r (xs ++ ys) ↔
    Cubic w r xs ∧ Cubic w (r - (xs.map w).sum) ys := by
  induction xs generalizing r with
  | nil => simp [Cubic]
  | cons x xs ih =>
    simp only [List.cons_append, Cubic, ih, List.map_cons, List.sum_cons, sub_add_eq_sub_sub,
      and_assoc]

variable (w)

/-- On a decreasing list, apply the cubic test at the odd positions when
`first` is true, at the even ones otherwise. The first unchecked position
needs a separate quadratic bound. -/
def Alternating : Bool → ℝ → List α → Prop
  | _, _, [] => True
  | first, r, x :: xs => (first = true → 3 * w x ≤ r) ∧
      (∀ y ∈ xs, w y ≤ w x) ∧ Alternating (!first) (r - w x) xs

variable {w} {first : Bool}

/-- A reserve bounding each item converts the alternating test to a full
cubic test and stays available for any separately certified tail. -/
theorem cubic_of_alternating (h : Alternating w first r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ s)
    (hfirst : first = false → ∀ x ∈ xs, 2 * w x ≤ r) :
    Cubic w (r + s) xs ∧ (xs.map w).sum ≤ r := by
  induction xs generalizing r first with
  | nil => exact ⟨trivial, by simpa using hr⟩
  | cons x xs ih =>
    rw [Alternating] at h
    obtain ⟨hx, hdesc, htail⟩ := h
    obtain ⟨hp, hs⟩ := hw x (by simp)
    have htwo : 2 * w x ≤ r := by
      cases first with
      | false => exact hfirst rfl x (by simp)
      | true => linarith only [hx rfl, hp]
    have next : (!first) = false → ∀ y ∈ xs, 2 * w y ≤ r - w x := by
      intro ht y hy
      have hf : first = true := by simpa using ht
      linarith only [hx hf, hdesc y hy]
    obtain ⟨hc, hl⟩ := ih htail (by linarith) (fun y hy => hw y (by simp [hy])) next
    rw [Cubic, List.map_cons, List.sum_cons, show r + s - w x = r - w x + s by linarith]
    exact ⟨⟨by linarith, hc⟩, by linarith⟩

/-- Pack an alternating list and a reserved tail together. Neither part may
overflow any of the three capacities in the resulting partition. -/
theorem partition_rosser_tail (h : Alternating w first r xs) (hr : 0 ≤ r)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ s)
    (hfirst : first = false → ∀ x ∈ xs, 2 * w x ≤ r) (hy : Cubic w s ys)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : r + s ≤ a + b + c) :
    Partition w (xs ++ ys) a b c := by
  obtain ⟨hxs, hsum⟩ := cubic_of_alternating h hr hw hfirst
  exact partition_three (cubic_append_iff.mpr ⟨hxs, hy.mono (by linarith)⟩) ha hb hc ht

end GoldbachCircleToolkit.RosserPacking
