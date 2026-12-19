import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Matchings for sums in an arithmetic progression

Keep the pairs in a finite product whose sums belong to a progression. Within
each residue class, rank the elements of each side separately, starting at zero.
The color of a pair is the sum of its ranks modulo a common degree bound.

The neighbors of any one vertex form a consecutive block in the opposite
residue class. Thus distinct neighbors have different ranks modulo the bound.
Each color gives a matching, even if the sets have gaps or overlap. The two
coordinates are treated as separate sides of a bipartite graph.
-/

open Finset

namespace GoldbachCircleToolkit.ProgressionSumMatchingKit

variable {A B T : Finset ℕ} {m q k D M x y a n : ℕ}

/-- A sum in the half-open interval with the prescribed residue. -/
abbrev Hit (m q k n : ℕ) : Prop :=
  m ≤ n ∧ n < m + q * k ∧ n ≡ m [MOD q]

/-- For a positive step the interval test is equivalent to membership in the progression. -/
theorem hit_iff (pos : 0 < q) :
    Hit m q k n ↔ ∃ j < k, n = m + q * j := by
  constructor
  · rintro ⟨lo, hi, eq⟩
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' lo).mp eq.symm
    exact ⟨j, (Nat.mul_lt_mul_left pos).mp (by omega), by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj pos) _,
      Nat.add_mul_mod_self_left m q j⟩

/-- The possible partners of a fixed vertex on the opposite side. -/
def neighbors (m q k : ℕ) (T : Finset ℕ) (a : ℕ) :=
  T.filter fun x => Hit m q k (a + x)

/-- All ordered pairs with an admissible sum. -/
def edges (m q k : ℕ) (A B : Finset ℕ) :=
  (A ×ˢ B).filter fun e => Hit m q k (e.1 + e.2)

/-- Elements strictly below the given value in its residue class. -/
def earlier (q : ℕ) (T : Finset ℕ) (x : ℕ) :=
  T.filter fun t => t < x ∧ t ≡ x [MOD q]

/-- Zero-based rank within a residue class of a finite set. -/
def rank (q : ℕ) (T : Finset ℕ) (x : ℕ) := (earlier q T x).card

/-- The gap in ranks of two neighbors is positive and strictly less than
the degree of their common vertex. -/
theorem rank_gap (hx : x ∈ neighbors m q k T a)
    (hy : y ∈ neighbors m q k T a) (lt : x < y) :
    rank q T x < rank q T y ∧ rank q T y < rank q T x + (neighbors m q k T a).card := by
  obtain ⟨xt, lo, _, xm⟩ := mem_filter.mp hx
  obtain ⟨_, _, hi, ym⟩ := mem_filter.mp hy
  have xy : x ≡ y [MOD q] :=
    Nat.ModEq.add_left_cancel (show a ≡ a [MOD q] from rfl) (xm.trans ym.symm)
  have sub : earlier q T x ⊆ earlier q T y := by
    intro t ht
    obtain ⟨tt, tx, c⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨tt, lt_trans tx lt, c.trans xy⟩
  have more : earlier q T x ⊂ earlier q T y := by
    refine ⟨sub, fun reverse => ?_⟩
    have h := reverse (mem_filter.mpr ⟨xt, lt, xy⟩ : x ∈ earlier q T y)
    exact (lt_irrefl x) (mem_filter.mp h).2.1
  have band : earlier q T y \ earlier q T x ⊂ neighbors m q k T a := by
    constructor
    · intro t ht
      obtain ⟨ty, out⟩ := mem_sdiff.mp ht
      obtain ⟨tt, lt', ty'⟩ := mem_filter.mp ty
      have low : ¬ t < x := fun tx => out (mem_filter.mpr ⟨tt, tx, ty'.trans xy.symm⟩)
      exact mem_filter.mpr ⟨tt, by omega, by omega, (ty'.add_left a).trans ym⟩
    · intro reverse
      have bad := (mem_sdiff.mp (reverse hy)).1
      exact (lt_irrefl y) (mem_filter.mp bad).2.1
  refine ⟨card_lt_card more, ?_⟩
  have := card_lt_card band
  have count := card_sdiff_add_card_eq_card sub
  unfold rank
  omega

/-- Ranks modulo a degree bound distinguish neighbors of the same vertex. -/
theorem rank_unique (deg : (neighbors m q k T a).card ≤ D)
    (hx : x ∈ neighbors m q k T a) (hy : y ∈ neighbors m q k T a)
    (same : rank q T x ≡ rank q T y [MOD D]) : x = y := by
  have sep : ∀ b c, b ∈ neighbors m q k T a → c ∈ neighbors m q k T a →
      rank q T b ≡ rank q T c [MOD D] → ¬ b < c := by
    intro b c hb hc eq lt
    obtain ⟨up, gap⟩ := rank_gap hb hc lt
    have dvd := (Nat.modEq_iff_dvd' up.le).mp eq
    have := Nat.le_of_dvd (by omega) dvd
    omega
  exact le_antisymm (le_of_not_gt (sep _ _ hy hx same.symm))
    (le_of_not_gt (sep _ _ hx hy same))

/-- Color a pair using both residue-class ranks. -/
def color (q D : ℕ) (A B : Finset ℕ) (e : ℕ × ℕ) :=
  (rank q A e.1 + rank q B e.2) % D

/-- The edges of a single color. -/
def batch (m q k D : ℕ) (A B : Finset ℕ) (c : ℕ) :=
  (edges m q k A B).filter fun e => color q D A B e = c

/-- Each coordinate is injective on the family of pairs. -/
def Matching (F : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (F : Set (ℕ × ℕ))

/-- A common upper bound on the row and column sizes. -/
structure Degrees (m q k D : ℕ) (A B : Finset ℕ) : Prop where
  rows : ∀ a ∈ A, (neighbors m q k B a).card ≤ D
  cols : ∀ b ∈ B, (neighbors m q k A b).card ≤ D

/-- Describe a color class directly by the conditions on a pair. -/
theorem mem_batch {c : ℕ} {e : ℕ × ℕ} :
    e ∈ batch m q k D A B c ↔ (e.1 ∈ A ∧ e.2 ∈ B) ∧
        Hit m q k (e.1 + e.2) ∧ color q D A B e = c := by
  simp only [batch, edges, mem_filter, mem_product, and_assoc]

/-- Under the degree bound, no color class repeats a left or a right vertex. -/
theorem matching (cap : Degrees m q k D A B) (c : ℕ) :
    Matching (batch m q k D A B c) := by
  constructor
  · intro e he f hf eq
    obtain ⟨⟨ea, eb⟩, en, ec⟩ := mem_batch.mp he
    obtain ⟨⟨_, fb⟩, fn, fc⟩ := mem_batch.mp hf
    refine Prod.ext eq (rank_unique (cap.rows _ ea) (mem_filter.mpr ⟨eb, en⟩)
      (mem_filter.mpr ⟨fb, by rw [eq]; exact fn⟩) ?_)
    exact Nat.ModEq.add_left_cancel (show rank q A e.1 ≡ rank q A f.1 [MOD D] by rw [eq])
      (ec.trans fc.symm)
  · intro e he f hf eq
    obtain ⟨⟨ea, eb⟩, en, ec⟩ := mem_batch.mp he
    obtain ⟨⟨fa, _⟩, fn, fc⟩ := mem_batch.mp hf
    refine Prod.ext (rank_unique (cap.cols _ eb)
      (mem_filter.mpr ⟨ea, by rw [Nat.add_comm]; exact en⟩)
      (mem_filter.mpr ⟨fa, by rw [eq, Nat.add_comm]; exact fn⟩) ?_) eq
    exact Nat.ModEq.add_right_cancel (show rank q B e.2 ≡ rank q B f.2 [MOD D] by rw [eq])
      (ec.trans fc.symm)

/-- For a positive number of colors the class sizes sum to the number of edges. -/
theorem partition (pos : 0 < D) :
    (edges m q k A B).card = ∑ c ∈ range D, (batch m q k D A B c).card := by
  exact card_eq_sum_card_fiberwise (f := color q D A B) fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)

/-- Find a class of size at least M from a lower bound on the total number of edges. -/
theorem large (pos : 0 < D) (count : D * M ≤ (edges m q k A B).card) :
    ∃ c < D, M ≤ (batch m q k D A B c).card := by
  have bound : (∑ _c ∈ range D, M) ≤ ∑ c ∈ range D, (batch m q k D A B c).card := by
    rw [← partition pos, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    exact count
  obtain ⟨c, hc, le⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr pos.ne') bound
  exact ⟨c, mem_range.mp hc, le⟩

/-- Every edge belongs to exactly one class in the prescribed range. -/
theorem unique_class (pos : 0 < D) {e : ℕ × ℕ} (he : e ∈ edges m q k A B) :
    ∃! c : ℕ, c < D ∧ e ∈ batch m q k D A B c := by
  refine ⟨color q D A B e, ⟨Nat.mod_lt _ pos, mem_filter.mpr ⟨he, rfl⟩⟩, ?_⟩
  exact fun _ h => (mem_filter.mp h.2).2.symm

/-- Number of ordered representations of a given sum in the product. -/
def reps (A B : Finset ℕ) (n : ℕ) :=
  ((A ×ˢ B).filter fun e => e.1 + e.2 = n).card

/-- Count the edges by summing the representation counts over the progression. -/
theorem by_target (step : 0 < q) (m k : ℕ) (A B : Finset ℕ) :
    (edges m q k A B).card = ∑ j ∈ range k, reps A B (m + q * j) := by
  let V := (range k).image fun j => m + q * j
  have cover : Set.MapsTo (fun e : ℕ × ℕ => e.1 + e.2) (edges m q k A B) V := by
    intro e he
    obtain ⟨j, hj, h⟩ := (hit_iff step).mp (mem_filter.mp he).2
    exact mem_image.mpr ⟨j, mem_range.mpr hj, h.symm⟩
  have inj : Set.InjOn (fun j => m + q * j) (range k) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left step (Nat.add_left_cancel h)
  rw [card_eq_sum_card_fiberwise cover]
  unfold V
  rw [sum_image inj]
  refine sum_congr rfl fun j hj => ?_
  unfold reps
  congr 1
  ext e
  simp only [edges, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, (hit_iff step).mpr ⟨j, mem_range.mp hj, h.2⟩⟩, h.2⟩⟩

end GoldbachCircleToolkit.ProgressionSumMatchingKit
