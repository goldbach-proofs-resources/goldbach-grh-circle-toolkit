/-
Grid rounding with exact linear constraints

`GoldbachCircleToolkit.GridRounding.exists_box_vertex` makes the columns at strictly
interior coordinates linearly independent in a feasible slice of a closed box.
`exists_rounding` uses the neighbouring grid points as the bounds of each interval.
It preserves all prescribed linear measurements and leaves at most one off-grid
coordinate per equation. The grid is two-sided and the entries may be negative.

Independent formalization by REDMAY1968, via finite elimination.
Released under Apache-2.0.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

noncomputable section
namespace GoldbachCircleToolkit.GridRounding

variable {ι κ : Type*} [Fintype ι]

/-- A point in a box can be replaced by another with the same linear measurements
such that the columns at the strictly interior coordinates are linearly independent.
This also covers zero-width intervals and arbitrary families of equations. -/
theorem exists_box_vertex (lo hi x : ι → ℝ) (v : ι → κ → ℝ)
    (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) :
    ∃ y : ι → ℝ, (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧
      (∀ k, ∑ i, y i * v i k = ∑ i, x i * v i k) ∧
      LinearIndepOn ℝ v (↑(univ.filter fun i => lo i < y i ∧ y i < hi i) : Set ι) := by
  let measure (z : ι → ℝ) (k : κ) := ∑ i, z i * v i k
  let free (z : ι → ℝ) := univ.filter fun j => lo j < z j ∧ z j < hi j
  -- Choose a feasible point with as few interior coordinates as possible.
  let P (n : ℕ) := ∃ y : ι → ℝ, (∀ j, lo j ≤ y j ∧ y j ≤ hi j) ∧
    (∀ k, measure y k = measure x k) ∧ (free y).card = n
  have start : ∃ n, P n := ⟨_, x, hx, fun _ => rfl, rfl⟩
  obtain ⟨y, hy, hm, hmin⟩ := Nat.find_spec start
  refine ⟨y, hy, hm, ?_⟩
  change LinearIndepOn ℝ v (free y : Set ι)
  apply linearIndepOn_finset_iff.mpr
  intro g hg i hiS
  by_contra hgi
  -- Follow a dependence until the first moving coordinate reaches a face.
  let moving := (free y).filter fun j => g j ≠ 0
  have nonempty : moving.Nonempty := ⟨i, mem_filter.mpr ⟨hiS, hgi⟩⟩
  let reach (j : ι) :=
    if 0 < g j then (hi j - y j) / g j else (y j - lo j) / (-g j)
  obtain ⟨a, ha, least⟩ := exists_min_image moving reach nonempty
  let ε := reach a
  have hε : 0 < ε := by
    obtain ⟨haf, hga⟩ := mem_filter.mp ha
    obtain ⟨hl, hu⟩ := (mem_filter.mp haf).2
    dsimp only [ε, reach]
    split_ifs with h
    · exact div_pos (sub_pos.mpr hu) h
    · exact div_pos (sub_pos.mpr hl) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hga))
  let d (j : ι) := if j ∈ free y then ε * g j else 0
  let z (j : ι) := y j + d j
  have stopped (j : ι) (hj : j ∉ moving) : z j = y j := by
    by_cases hf : j ∈ free y
    · have hz : g j = 0 := by
        by_contra hn
        exact hj (mem_filter.mpr ⟨hf, hn⟩)
      simp [z, d, hz]
    · simp [z, d, hf]
  have moved (j : ι) (hj : j ∈ moving) :
      (lo j ≤ z j ∧ z j ≤ hi j) ∧ (j ∈ free z → ε < reach j) := by
    obtain ⟨hf, hn⟩ := mem_filter.mp hj
    obtain ⟨hl, hu⟩ := (mem_filter.mp hf).2
    have step : z j = y j + ε * g j := by simp only [z, d, ite_eq_left hf]
    have bound : ε ≤ reach j := least j hj
    by_cases hp : 0 < g j
    · rw [show reach j = (hi j - y j) / g j from ite_eq_left hp, le_div_iff₀ hp] at bound
      have pos := mul_pos hε hp
      refine ⟨⟨by linarith only [hl, pos, step], by linarith only [bound, step]⟩, ?_⟩
      intro h
      rw [show reach j = (hi j - y j) / g j from ite_eq_left hp, lt_div_iff₀ hp]
      linarith only [(mem_filter.mp h).2.2, step]
    · have neg := lt_of_le_of_ne (le_of_not_gt hp) hn
      have hneg := neg_pos.mpr neg
      rw [show reach j = (y j - lo j) / (-g j) from ite_eq_right hp, le_div_iff₀ hneg] at bound
      have hn' := mul_neg_of_pos_of_neg hε neg
      refine ⟨⟨by linarith only [bound, step], by linarith only [hu, hn', step]⟩, ?_⟩
      intro h
      rw [show reach j = (y j - lo j) / (-g j) from ite_eq_right hp, lt_div_iff₀ hneg]
      linarith only [(mem_filter.mp h).2.1, step]
  have hz (j : ι) : lo j ≤ z j ∧ z j ≤ hi j := by
    by_cases hj : j ∈ moving
    · exact (moved j hj).1
    · rw [stopped j hj]
      exact hy j
  have hmeasure (k : κ) : measure z k = measure x k := by
    have hk := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have zero : measure d k = 0 := by
      calc
        measure d k = ∑ j, if j ∈ free y then ε * (g j * v j k) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j ∈ free y <;> simp [d, hj, mul_assoc]
        _ = ε * ∑ j ∈ free y, g j * v j k := by
          rw [← sum_filter]
          simp [Finset.mul_sum]
        _ = 0 := by rw [hk, mul_zero]
    simp only [z, measure, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (hm k) zero).trans (add_zero _)
  have shrink : free z ⊂ free y := by
    constructor
    · intro j hj
      by_cases h : j ∈ moving
      · exact (mem_filter.mp h).1
      · obtain ⟨mem, l, u⟩ := mem_filter.mp hj
        rw [stopped j h] at l u
        exact mem_filter.mpr ⟨mem, l, u⟩
    · intro sub
      exact lt_irrefl ε ((moved a ha).2 (sub (mem_filter.mp ha).1))
  have hlt := card_lt_card shrink
  rw [hmin] at hlt
  exact Nat.find_min start hlt ⟨z, hz, hmeasure, rfl⟩

/-- Multiples of `1 / N`, expressed using the scaled value. -/
def OnGrid (N : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = N * x

/-- The closed interval between the adjacent grid points bracketing `x`.
At a grid point this interval is a singleton. -/
def InCell (N : ℕ) (x y : ℝ) : Prop :=
  (⌊N * x⌋ : ℝ) ≤ N * y ∧ N * y ≤ (⌈N * x⌉ : ℝ)

/-- Grid points are fixed by any rounding that stays in the prescribed cell. -/
theorem fixed_of_onGrid {N : ℕ} (hN : 0 < N) {x y : ℝ} (hx : OnGrid N x)
    (hy : InCell N x y) : y = x := by
  obtain ⟨z, hz⟩ := hx
  unfold InCell at hy
  rw [← hz, Int.floor_intCast, Int.ceil_intCast] at hy
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)
    ((le_antisymm hy.2 hy.1).trans hz)

/-- Round within each closed grid cell, preserving all linear equations exactly.
The number of coordinates left off the grid is at most the number of equations. -/
theorem exists_rounding [Fintype κ] {N : ℕ} (hN : 0 < N) (x : ι → ℝ) (v : ι → κ → ℝ) :
    ∃ y : ι → ℝ, (∀ i, InCell N (x i) (y i)) ∧
      (∀ k, ∑ i, y i * v i k = ∑ i, x i * v i k) ∧
      (univ.filter fun i => ¬ OnGrid N (y i)).card ≤ Fintype.card κ := by
  have h : (0 : ℝ) < N := by positivity
  let lo (i : ι) := (⌊N * x i⌋ : ℝ) / N
  let hi (i : ι) := (⌈N * x i⌉ : ℝ) / N
  have cell (i : ι) (t : ℝ) : lo i ≤ t ∧ t ≤ hi i ↔ InCell N (x i) t := by
    simp only [lo, hi, div_le_iff₀ h, le_div_iff₀ h, mul_comm t, InCell]
  have hx (i : ι) : lo i ≤ x i ∧ x i ≤ hi i :=
    (cell i _).mpr ⟨Int.floor_le _, Int.le_ceil _⟩
  obtain ⟨y, hy, hm, hind⟩ := exists_box_vertex lo hi x v hx
  refine ⟨y, fun i => (cell i _).mp (hy i), hm, ?_⟩
  let S := univ.filter fun i => lo i < y i ∧ y i < hi i
  have hs : LinearIndependent ℝ (fun i : ↥S => v i.val) := hind
  have card : S.card ≤ Fintype.card κ := by
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using
      hs.fintype_card_le_finrank
  refine le_trans (card_le_card ?_) card
  intro i hiS
  have off := (mem_filter.mp hiS).2
  obtain ⟨hl, hu⟩ := (cell i _).mp (hy i)
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · unfold lo
    rw [div_lt_iff₀ h, mul_comm (y i)]
    exact lt_of_le_of_ne hl (fun e => off ⟨_, e⟩)
  · unfold hi
    rw [lt_div_iff₀ h, mul_comm (y i)]
    exact lt_of_le_of_ne hu (fun e => off ⟨_, e.symm⟩)

end GoldbachCircleToolkit.GridRounding
end
