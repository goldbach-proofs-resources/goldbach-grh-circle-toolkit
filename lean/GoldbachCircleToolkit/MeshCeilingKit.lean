/-
Copyright (c) 2026 Dts0 and TsumiKazu. All rights reserved.
Adapted from the public Goldbach proof catalogue module
Conjectures.Goldbach.FixedEvenJointProductOnCommonThresholdGrid
at commit 6805be36aee17b5bd8c5836198b9fe441d00e44e.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Weighted mesh-ceiling sandwich

For a finite index set `S` carrying nonnegative factors `x i`, `y i`, nonnegative
weights `w i`, and a mesh width `h > 0`, suppose every product fits below `M`
mesh cells: `x i * y i <= M * h`.  The staircase sum

`V = h * sum_{m < M} sum_{i in S, m * h < x i * y i} w i`

then sandwiches the weighted product sum `U = sum_{i in S} w i * (x i * y i)`:

`0 <= V - U <= h * sum_{i in S} w i`.

The proof counts, for each `i`, the number of strictly exceeded mesh levels as
`ceil (x i * y i / h)` using `Nat.lt_ceil` and `Nat.ceil_lt_add_one`, then sums
the per-index error against the nonnegative weights.  The auxiliary theorem
`card_filter_lt` records the counting identity by itself.

This is a standalone general-purpose tool: it uses neither a particular
threshold grid nor any task-specific definitions.
-/

namespace GoldbachCircleToolkit
namespace MeshCeiling

theorem mesh_ceiling_sandwich (n M : ℕ) (S : Finset (Fin n)) (x y w : Fin n → ℝ) (h : ℝ)
    (hh : 0 < h)
    (hb : ∀ i ∈ S, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ w i ∧ x i * y i ≤ (M : ℝ) * h) :
    0 ≤ h * (∑ m ∈ Finset.range M,
          ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        - ∑ i ∈ S, w i * (x i * y i)
      ∧ h * (∑ m ∈ Finset.range M,
          ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        - ∑ i ∈ S, w i * (x i * y i) ≤ h * ∑ i ∈ S, w i := by
  classical
  set lev : Fin n → ℕ := fun i => Nat.ceil (x i * y i / h) with hlev
  have hlev_le : ∀ i ∈ S, lev i ≤ M := by
    intro i hi
    have hle : x i * y i ≤ (M : ℝ) * h := (hb i hi).2.2.2
    have : x i * y i / h ≤ (M : ℝ) := by
      rw [div_le_iff₀ hh]
      linarith
    simpa [hlev] using (Nat.ceil_le.mpr this)
  have hfilter : ∀ i ∈ S,
      (Finset.range M).filter (fun m : ℕ => (m : ℝ) * h < x i * y i) = Finset.range (lev i) := by
    intro i hi
    have hM := hlev_le i hi
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmM, hlt⟩
      have : (m : ℝ) < x i * y i / h := (lt_div_iff₀ hh).mpr hlt
      exact Nat.lt_ceil.mpr (by simpa [hlev] using this)
    · intro hm
      have hmlt : (m : ℝ) < x i * y i / h := Nat.lt_ceil.mp (by simpa [hlev] using hm)
      have hlt : (m : ℝ) * h < x i * y i := (lt_div_iff₀ hh).mp hmlt
      exact ⟨lt_of_lt_of_le hm hM, hlt⟩
  have hinner : ∀ i ∈ S,
      (∑ m ∈ Finset.range M, (if (m : ℝ) * h < x i * y i then w i else 0))
        = w i * (lev i : ℝ) := by
    intro i hi
    rw [← Finset.sum_filter, hfilter i hi, Finset.sum_const, Finset.card_range]
    simp [mul_comm]
  have hswap :
      (∑ m ∈ Finset.range M, ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        = ∑ i ∈ S, w i * (lev i : ℝ) := by
    calc (∑ m ∈ Finset.range M, ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        = ∑ m ∈ Finset.range M, ∑ i ∈ S, (if (m : ℝ) * h < x i * y i then w i else 0) := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          rw [Finset.sum_filter]
      _ = ∑ i ∈ S, ∑ m ∈ Finset.range M, (if (m : ℝ) * h < x i * y i then w i else 0) :=
          Finset.sum_comm
      _ = ∑ i ∈ S, w i * (lev i : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hinner i hi
  have hlow : ∀ i ∈ S, x i * y i ≤ h * (lev i : ℝ) := by
    intro i hi
    have h0 : 0 ≤ x i * y i := mul_nonneg (hb i hi).1 (hb i hi).2.1
    have := Nat.le_ceil (x i * y i / h)
    have : x i * y i ≤ (lev i : ℝ) * h := by
      rw [div_le_iff₀ hh] at this
      simpa [hlev] using this
    linarith
  have hup : ∀ i ∈ S, h * (lev i : ℝ) ≤ x i * y i + h := by
    intro i hi
    have h0 : 0 ≤ x i * y i := mul_nonneg (hb i hi).1 (hb i hi).2.1
    have hdiv : 0 ≤ x i * y i / h := div_nonneg h0 hh.le
    have hc := Nat.ceil_lt_add_one hdiv
    have hmul : (lev i : ℝ) * h < (x i * y i / h + 1) * h := by
      simpa [hlev] using mul_lt_mul_of_pos_right hc hh
    have hsimp : (x i * y i / h + 1) * h = x i * y i + h := by
      field_simp
    rw [hsimp] at hmul
    linarith
  have hV : h * (∑ i ∈ S, w i * (lev i : ℝ)) = ∑ i ∈ S, w i * (h * (lev i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by ring)
  have hVU :
      h * (∑ i ∈ S, w i * (lev i : ℝ)) - ∑ i ∈ S, w i * (x i * y i)
        = ∑ i ∈ S, w i * (h * (lev i : ℝ) - x i * y i) := by
    simp only [hV, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => by ring)
  rw [hswap, hVU]
  constructor
  · refine Finset.sum_nonneg ?_
    intro i hi
    have hw0 : 0 ≤ w i := (hb i hi).2.2.1
    have := hlow i hi
    nlinarith
  · calc ∑ i ∈ S, w i * (h * (lev i : ℝ) - x i * y i)
        ≤ ∑ i ∈ S, w i * h := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hw0 : 0 ≤ w i := (hb i hi).2.2.1
          have := hup i hi
          nlinarith
      _ = h * ∑ i ∈ S, w i := by
          rw [show (∑ i ∈ S, w i * h) = ∑ i ∈ S, h * w i by
            exact Finset.sum_congr rfl (fun i _ => by ring)]
          rw [Finset.mul_sum]

/-- Counting core of the sandwich: for `0 ≤ t ≤ M * h` the number of mesh levels `m < M` with
`m * h < t` is exactly `⌈t / h⌉`. -/
theorem card_filter_lt (M : ℕ) (t h : ℝ) (hh : 0 < h) (_ht0 : 0 ≤ t) (htM : t ≤ (M : ℝ) * h) :
    ((Finset.range M).filter (fun m : ℕ => (m : ℝ) * h < t)).card = Nat.ceil (t / h) := by
  have hdiv : t / h ≤ (M : ℝ) := by
    rw [div_le_iff₀ hh]
    linarith
  have hM : Nat.ceil (t / h) ≤ M := Nat.ceil_le.mpr hdiv
  have hset : (Finset.range M).filter (fun m : ℕ => (m : ℝ) * h < t)
      = Finset.range (Nat.ceil (t / h)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmM, hlt⟩
      have : (m : ℝ) < t / h := (lt_div_iff₀ hh).mpr hlt
      exact Nat.lt_ceil.mpr this
    · intro hm
      have hmlt : (m : ℝ) < t / h := Nat.lt_ceil.mp hm
      have hlt : (m : ℝ) * h < t := (lt_div_iff₀ hh).mp hmlt
      exact ⟨lt_of_lt_of_le hm hM, hlt⟩
  rw [hset, Finset.card_range]

end MeshCeiling
end GoldbachCircleToolkit
