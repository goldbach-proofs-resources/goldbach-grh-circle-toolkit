/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Common row and column covers from soft spectral weights

In fixed row and column bases the entries of each table represent squared moduli.
A hard projection deletes the same coordinates from every table, even for an infinite
family. The weights and their trace and energy bounds are inputs. No spectral gap,
choice of eigenbases or existence of weights is asserted here.

Main entry points: `roundCover`, `eight`, `clipped_bound`.
See docs/attribution.d/TwoSidedSpectralCoverKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.TwoSidedSpectralCover

variable {I J K : Type*} [Fintype I] [Fintype J]

/-- A trace budget pays for each selected direction at the stated minimum price. -/
theorem paid (R : Finset I) (p : I → ℝ) {c A : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i ∈ R, c ≤ p i) (h : ∑ i, p i ≤ A) :
    c * R.card ≤ A := by
  calc
    _ = ∑ _i ∈ R, c := by simp [mul_comm]
    _ ≤ ∑ i ∈ R, p i := Finset.sum_le_sum hc
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun i _ _ => hp i)).trans h

variable [DecidableEq I] [DecidableEq J]

/-- Positive weight floors on the undeleted coordinates control the entire remaining
rectangle. The weights outside that rectangle need only be nonnegative. -/
theorem rectangle (R : Finset I) (C : Finset J) (w : I → ℝ) (v : J → ℝ)
    (u : I → J → ℝ) {r t E : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (hR : ∀ i, i ∉ R → r ≤ w i) (hC : ∀ j, j ∉ C → t ≤ v j)
    (hu : ∀ i j, 0 ≤ u i j) (he : ∑ i, ∑ j, w i * v j * u i j ≤ E) :
    (∑ i with i ∉ R, ∑ j with j ∉ C, u i j) ≤ E / (r * t) := by
  apply (le_div_iff₀ (mul_pos hr ht)).mpr
  refine le_trans ?_ he
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ R
  · rw [ite_eq_right (not_not.mpr hi), zero_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hv j)) (hu i j)
  rw [ite_eq_left hi, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ C
  · rw [ite_eq_right (not_not.mpr hj), zero_mul]
    exact mul_nonneg (mul_nonneg (hw i) (hv j)) (hu i j)
  rw [ite_eq_left hj, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hR i hi) (hC j hj) ht.le (hw i)) (hu i j)

omit [DecidableEq I] in
/-- Below the retention threshold, the missing weight pays at least `z * (1 - r)`. -/
theorem traceCost (w : I → ℝ) {z r A : ℝ} (hz : 0 ≤ z) (hr : r < 1)
    (hw : ∀ i, w i ≤ 1) (h : z * (∑ i, (1 - w i)) ≤ A) :
    z * (Finset.univ.filter fun i => w i < r).card ≤ A / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  rw [mul_right_comm]
  rw [Finset.mul_sum] at h
  exact paid _ (fun i => z * (1 - w i))
    (fun i => mul_nonneg hz (sub_nonneg.mpr (hw i)))
    (fun i hi => mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Finset.mem_filter.mp hi).2.le 1) hz) h

/-- Independently tunable thresholds give separate row, column and residual guarantees.
The two trace budgets are common to the family. Each table can have its own energy cap. -/
theorem roundCover (w : I → ℝ) (v : J → ℝ) (u : K → I → J → ℝ)
    {z r t A B : ℝ} {E : K → ℝ} (hz : 0 ≤ z)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ k i j, 0 ≤ u k i j)
    (hA : z * (∑ i, (1 - w i)) ≤ A) (hB : z * (∑ j, (1 - v j)) ≤ B)
    (he : ∀ k, ∑ i, ∑ j, w i * v j * u k i j ≤ E k) :
    ∃ (R : Finset I) (C : Finset J), z * R.card ≤ A / (1 - r) ∧
      z * C.card ≤ B / (1 - t) ∧
      ∀ k, (∑ i with i ∉ R, ∑ j with j ∉ C, u k i j) ≤ E k / (r * t) := by
  refine ⟨_, _, traceCost w hz hr.2 (fun i => (hw i).2) hA,
    traceCost v hz ht.2 (fun j => (hv j).2) hB, fun k => ?_⟩
  exact rectangle _ _ w v (u k) hr.1 ht.1 (fun i => (hw i).1) (fun j => (hv j).1)
    (fun i hi => le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    (fun j hj => le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    (hu k) (he k)

/-- At half retention, equal budgets give two rank costs of at most `2s` each
and a residual of at most `4s` simultaneously on every table. -/
theorem eight (w : I → ℝ) (v : J → ℝ) (u : K → I → J → ℝ)
    {z s : ℝ} (hz : 0 ≤ z)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ k i j, 0 ≤ u k i j)
    (hA : z * (∑ i, (1 - w i)) ≤ s) (hB : z * (∑ j, (1 - v j)) ≤ s)
    (he : ∀ k, ∑ i, ∑ j, w i * v j * u k i j ≤ s) :
    ∃ (R : Finset I) (C : Finset J), ∀ k, z * (R.card + (C.card : ℝ)) +
      (∑ i with i ∉ R, ∑ j with j ∉ C, u k i j) ≤ 8 * s := by
  have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨R, C, hR, hC, H⟩ := roundCover w v u (E := fun _ => s) hz hh hh hw hv hu hA hB he
  norm_num [div_eq_mul_inv] at hR hC H
  exact ⟨R, C, fun k => by linarith only [hR, hC, H k]⟩

/-- For nonnegative squared singular values, clipped trace bounds pay full price
for all directions at or above `z`. A common resolvent energy bound pays for the rest. -/
theorem clipped_bound (a : I → ℝ) (b : J → ℝ) (u : K → I → J → ℝ)
    {z s e : ℝ} (hz : 0 < z) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hu : ∀ k i j, 0 ≤ u k i j)
    (hA : ∑ i, min (a i) z ≤ s) (hB : ∑ j, min (b j) z ≤ s)
    (he : ∀ k, ∑ i, ∑ j, z / (z + a i) * (z / (z + b j)) * u k i j ≤ e) :
    ∃ (R : Finset I) (C : Finset J), ∀ k, z * (R.card + (C.card : ℝ)) +
      (∑ i with i ∉ R, ∑ j with j ∉ C, u k i j) ≤ 2 * s + 4 * e := by
  let R := Finset.univ.filter fun i => z ≤ a i
  let C := Finset.univ.filter fun j => z ≤ b j
  have hR : z * R.card ≤ s := paid R (fun i => min (a i) z)
    (fun i => le_min (ha i) hz.le) (fun i hi => le_min (Finset.mem_filter.mp hi).2 le_rfl) hA
  have hC : z * C.card ≤ s := paid C (fun j => min (b j) z)
    (fun j => le_min (hb j) hz.le) (fun j hj => le_min (Finset.mem_filter.mp hj).2 le_rfl) hB
  have half (x : ℝ) (hx : 0 ≤ x) (h : ¬ z ≤ x) : 1 / 2 ≤ z / (z + x) := by
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hz hx)).mpr
    linarith
  refine ⟨R, C, fun k => ?_⟩
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have H := rectangle R C (fun i => z / (z + a i)) (fun j => z / (z + b j)) (u k) hh hh
    (fun i => div_nonneg hz.le (add_nonneg hz.le (ha i)))
    (fun j => div_nonneg hz.le (add_nonneg hz.le (hb j)))
    (fun i hi => half _ (ha i) fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    (fun j hj => half _ (hb j) fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    (hu k) (he k)
  norm_num [div_eq_mul_inv] at H
  linarith only [hR, hC, H]

end GoldbachCircleToolkit.TwoSidedSpectralCover
