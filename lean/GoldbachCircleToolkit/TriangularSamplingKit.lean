/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Two trials on a triangular grid

A point is a triple of nonnegative integers with sum `n`. Pick a coordinate
and its value uniformly, then sample uniformly on the resulting slice.
If the first trial fails, sample again on **the same slice**. For the retry,
use the uniform distribution half the time. Otherwise choose an end of the
slice uniformly and sample among the nearest `s + 1` points to that end,
or the whole slice if shorter. Here `s` is the fixed coordinate value.

For any success probabilities `f` on the grid, `success_ge` bounds the gain
from the second trial below by `firstMean n f * (1 - firstMean n f)^2 / 64`.
The result holds for every `n`, including the one-point grid.
-/

open Finset
open scoped Classical BigOperators

namespace GoldbachCircleToolkit.TriangularSampling

noncomputable section

/-- The three coordinates are indexed by `0`, `1`, and `2`. -/
abbrev GridPoint := Fin 3 → ℕ

/-- Nonnegative integer triples whose coordinates sum to `n`. -/
def triangle (n : ℕ) : Finset GridPoint :=
  Finset.Nat.antidiagonalTuple 3 n

/-- The slice where coordinate `i` is `s`. -/
def slice (n : ℕ) (i : Fin 3) (s : ℕ) : Finset GridPoint :=
  (triangle n).filter fun p => p i = s

/-- Per-point mass on a nonempty slice. -/
def uniformWeight (n s : ℕ) : ℝ := ((n - s + 1 : ℕ) : ℝ)⁻¹

/-- Conditional mass on the end with the largest values of coordinate `j ≠ i`. -/
def endWeight (n : ℕ) (i j : Fin 3) (p : GridPoint) : ℝ :=
  if n ≤ 2 * p i + p j then ((min (p i) (n - p i) + 1 : ℕ) : ℝ)⁻¹ else 0

/-- Marginal distribution of the first point on `triangle n`. -/
def firstWeight (n : ℕ) (p : GridPoint) : ℝ :=
  (∑ i : Fin 3, uniformWeight n (p i)) / (3 * ((n : ℝ) + 1))

/-- Conditional distribution of the second point on `slice n i s`. -/
def retryWeight (n : ℕ) (i : Fin 3) (p : GridPoint) : ℝ :=
  uniformWeight n (p i) / 2 + (∑ j ∈ univ.erase i, endWeight n i j p) / 4

/-- Probability of success on the first trial. -/
def firstMean (n : ℕ) (f : GridPoint → ℝ) : ℝ :=
  ∑ p ∈ triangle n, firstWeight n p * f p

/-- Success probability on a uniform draw from one slice. -/
def sliceMean (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) (s : ℕ) : ℝ :=
  𝔼 p ∈ slice n i s, f p

/-- Success probability on the retry, conditional on the chosen slice. -/
def retryMean (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) (s : ℕ) : ℝ :=
  ∑ p ∈ slice n i s, retryWeight n i p * f p

/-- Probability of at least one success in two conditionally independent trials. -/
def twoTrialSuccess (n : ℕ) (f : GridPoint → ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ s ∈ range (n + 1),
    (sliceMean n f i s + (1 - sliceMean n f i s) * retryMean n f i s)) /
      (3 * ((n : ℝ) + 1))

variable {n s : ℕ} {i j : Fin 3} {p : GridPoint} {f : GridPoint → ℝ}

private theorem coord_le (h : p 0 + p 1 + p 2 = n) (i : Fin 3) : p i ≤ n := by
  fin_cases i <;> simp <;> omega

private theorem mem_triangle : p ∈ triangle n ↔ p 0 + p 1 + p 2 = n := by
  rw [triangle, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]

private theorem mem_slice : p ∈ slice n i s ↔ p ∈ triangle n ∧ p i = s := mem_filter

private theorem two_le (hp : p ∈ triangle n) (h : i ≠ j) : p i + p j ≤ n := by
  rw [mem_triangle] at hp
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

private def pointAt (n : ℕ) (i j : Fin 3) (s b : ℕ) : GridPoint :=
  fun k => if k = i then s else if k = j then b else n - s - b

private theorem first_coord (n : ℕ) (i j : Fin 3) (s b : ℕ) :
    pointAt n i j s b i = s := by simp [pointAt]

private theorem second_coord (n : ℕ) (h : i ≠ j) (s b : ℕ) :
    pointAt n i j s b j = b := by simp [pointAt, h.symm]

private theorem pointAt_mem {b : ℕ} (h : i ≠ j) (hb : s + b ≤ n) :
    pointAt n i j s b ∈ triangle n := by
  rw [mem_triangle]
  fin_cases i <;> fin_cases j <;> simp [pointAt] at h ⊢ <;> omega

private theorem pointAt_eq (hp : p ∈ triangle n) (h : i ≠ j) :
    pointAt n i j (p i) (p j) = p := by
  rw [mem_triangle] at hp
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pointAt] at h ⊢ <;> omega

private theorem count_from (h : i ≠ j) (hs : s ≤ n) (b : ℕ) :
    ((slice n i s).filter fun p => b ≤ p j).card = n - s + 1 - b := by
  have he : (slice n i s).filter (fun p => b ≤ p j) =
      (Icc b (n - s)).image (pointAt n i j s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hb⟩ := mem_filter.mp hp
      obtain ⟨ht, rfl⟩ := mem_slice.mp hp
      exact mem_image.mpr ⟨p j, mem_Icc.mpr ⟨hb, by have := two_le ht h; omega⟩,
        pointAt_eq ht h⟩
    · intro hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      rw [mem_Icc] at ha
      exact mem_filter.mpr ⟨mem_slice.mpr ⟨pointAt_mem h (by omega), first_coord _ _ _ _ _⟩,
        by rw [second_coord _ h]; exact ha.1⟩
  have hinj : Function.Injective (pointAt n i j s) :=
    fun _ _ e => by simpa only [second_coord _ h] using congrFun e j
  rw [he, card_image_of_injective _ hinj, Nat.card_Icc]

theorem card_slice (i : Fin 3) (hs : s ≤ n) : (slice n i s).card = n - s + 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  simpa using count_from hj.symm hs 0

theorem slice_nonempty (i : Fin 3) (hs : s ≤ n) : (slice n i s).Nonempty :=
  card_pos.mp (by rw [card_slice i hs]; omega)

theorem triangle_nonempty (n : ℕ) : (triangle n).Nonempty :=
  (slice_nonempty 0 (Nat.zero_le n)).mono (filter_subset _ _)

private theorem sum_slices (n : ℕ) (i : Fin 3) (f : GridPoint → ℝ) :
    (∑ s ∈ range (n + 1), ∑ p ∈ slice n i s, f p) = ∑ p ∈ triangle n, f p :=
  sum_fiberwise_of_maps_to (s := triangle n) (t := range (n + 1)) (g := fun p : GridPoint => p i)
    (fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (coord_le (mem_triangle.mp hp) i))) f

private theorem uniformWeight_pos (n s : ℕ) : 0 < uniformWeight n s := by unfold uniformWeight; positivity

private theorem endWeight_nonneg (n : ℕ) (i j : Fin 3) (p : GridPoint) : 0 ≤ endWeight n i j p := by
  unfold endWeight
  split <;> positivity

theorem firstWeight_pos (n : ℕ) (p : GridPoint) : 0 < firstWeight n p :=
  div_pos (sum_pos (fun _ _ => uniformWeight_pos _ _) univ_nonempty) (by positivity)

theorem retryWeight_pos (n : ℕ) (i : Fin 3) (p : GridPoint) : 0 < retryWeight n i p := by
  exact add_pos_of_pos_of_nonneg (half_pos (uniformWeight_pos _ _))
    (div_nonneg (sum_nonneg fun _ _ => endWeight_nonneg _ _ _ _) (by norm_num))

/-- Choosing uniformly near one end gives total mass one on each valid slice. -/
theorem sum_endWeight (h : i ≠ j) (hs : s ≤ n) :
    ∑ p ∈ slice n i s, endWeight n i j p = 1 := by
  let w := ((min s (n - s) + 1 : ℕ) : ℝ)
  have he (p : GridPoint) (hp : p ∈ slice n i s) :
      endWeight n i j p = if n - 2 * s ≤ p j then w⁻¹ else 0 := by
    simp only [endWeight, (mem_slice.mp hp).2, w,
      show n - 2 * s ≤ p j ↔ n ≤ 2 * s + p j by omega]
  rw [sum_congr rfl he, ← sum_filter, sum_const, nsmul_eq_mul, count_from h hs]
  rw [show n - s + 1 - (n - 2 * s) = min s (n - s) + 1 by omega]
  exact mul_inv_cancel₀ (by unfold w; positivity : w ≠ 0)

theorem sliceMean_eq (f : GridPoint → ℝ) (i : Fin 3) (hs : s ≤ n) :
    sliceMean n f i s = ∑ p ∈ slice n i s, uniformWeight n (p i) * f p := by
  rw [sliceMean, expect_eq_sum_div_card, card_slice i hs, div_eq_inv_mul, mul_sum]
  exact sum_congr rfl (fun p hp => by rw [(mem_slice.mp hp).2]; rfl)

/-- The retry distribution has unit mass conditional on the chosen slice. -/
theorem sum_retryWeight (i : Fin 3) (hs : s ≤ n) :
    ∑ p ∈ slice n i s, retryWeight n i p = 1 := by
  have hu := sliceMean_eq (fun _ => 1) i hs
  simp only [sliceMean, expect_const (slice_nonempty i hs), mul_one] at hu
  simp only [retryWeight, sum_add_distrib, ← sum_div, ← hu]
  rw [sum_comm, sum_congr rfl (g := fun _ => (1 : ℝ))
    (fun j hj => sum_endWeight (mem_erase.mp hj).1.symm hs)]
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _)]
  norm_num

private def total (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :=
  ∑ s ∈ range (n + 1), sliceMean n f i s

private theorem total_eq (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :
    total n f i = ∑ p ∈ triangle n, uniformWeight n (p i) * f p := by
  rw [total, ← sum_slices n i]
  exact sum_congr rfl fun _ hs => sliceMean_eq f i (Nat.le_of_lt_succ (mem_range.mp hs))

theorem firstMean_eq (n : ℕ) (f : GridPoint → ℝ) :
    firstMean n f = (∑ i : Fin 3, ∑ s ∈ range (n + 1), sliceMean n f i s) /
      (3 * ((n : ℝ) + 1)) := by
  change _ = (∑ i : Fin 3, total n f i) / _
  simp_rw [total_eq]
  rw [sum_comm, firstMean, sum_div]
  exact sum_congr rfl fun p _ => by rw [firstWeight, div_mul_eq_mul_div, sum_mul]

/-- The first draw has unit total mass over the whole grid. -/
theorem sum_firstWeight (n : ℕ) : ∑ p ∈ triangle n, firstWeight n p = 1 := by
  have hu (i : Fin 3) : total n (fun _ => 1) i = (n : ℝ) + 1 := by
    unfold total sliceMean
    rw [sum_congr (s₁ := range (n + 1)) rfl (g := fun _ => (1 : ℝ)) (fun s hs =>
      expect_const (slice_nonempty i (Nat.le_of_lt_succ (mem_range.mp hs))) 1)]
    simp
  have he := firstMean_eq n (fun _ => 1)
  simp only [firstMean, mul_one] at he
  change _ = (∑ i : Fin 3, total n (fun _ => 1) i) / _ at he
  simp only [hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  push_cast at he
  exact he.trans (div_self (by positivity))

theorem sliceMean_mem (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) (hs : s ≤ n) : sliceMean n f i s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expect_nonneg (fun p hp => (hf p (mem_slice.mp hp).1).1),
    expect_le (slice_nonempty i hs) (fun p hp => (hf p (mem_slice.mp hp).1).2)⟩

theorem retryMean_mem (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) (hs : s ≤ n) : retryMean n f i s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg (fun p hp =>
    mul_nonneg (retryWeight_pos _ _ _).le (hf p (mem_slice.mp hp).1).1), ?_⟩
  exact (sum_le_sum fun p hp => mul_le_of_le_one_right (retryWeight_pos n i p).le
    (hf p (mem_slice.mp hp).1).2).trans_eq (sum_retryWeight i hs)

theorem firstMean_mem (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    firstMean n f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg (fun p hp => mul_nonneg (firstWeight_pos _ _).le (hf p hp).1), ?_⟩
  exact (sum_le_sum fun p hp => mul_le_of_le_one_right (firstWeight_pos n p).le
    (hf p hp).2).trans_eq (sum_firstWeight n)

private theorem sliceMean_compl (f : GridPoint → ℝ) (i : Fin 3) (hs : s ≤ n) :
    sliceMean n (fun p => 1 - f p) i s = 1 - sliceMean n f i s := by
  rw [sliceMean, expect_sub_distrib, expect_const (slice_nonempty i hs)]
  rfl

theorem firstMean_compl (n : ℕ) (f : GridPoint → ℝ) :
    firstMean n (fun p => 1 - f p) = 1 - firstMean n f := by
  simp only [firstMean, mul_sub, mul_one, sum_sub_distrib, sum_firstWeight]

/-- Success when the direction is fixed and the slice is still random. -/
def directional (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) : ℝ :=
  𝔼 s ∈ range (n + 1),
    (sliceMean n f i s + (1 - sliceMean n f i s) * retryMean n f i s)

theorem twoTrialSuccess_eq (n : ℕ) (f : GridPoint → ℝ) :
    twoTrialSuccess n f = 𝔼 i : Fin 3, directional n f i := by
  simp only [twoTrialSuccess, directional, expect_eq_sum_div_card, card_range, card_univ,
    Fintype.card_fin, ← sum_div]
  push_cast
  rw [div_div, mul_comm (3 : ℝ)]

/-- Expand the trials as a pair of draws with replacement. The first point
is uniform on its slice. The second has conditional law `retryWeight`. -/
theorem directional_eq (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :
    directional n f i = 𝔼 s ∈ range (n + 1), 𝔼 p ∈ slice n i s,
      ∑ q ∈ slice n i s, retryWeight n i q * (f p + (1 - f p) * f q) := by
  unfold directional
  apply expect_congr rfl
  intro s hs
  have h := Nat.le_of_lt_succ (mem_range.mp hs)
  have he (p : GridPoint) :
      (∑ q ∈ slice n i s, retryWeight n i q * (f p + (1 - f p) * f q)) =
        f p + (1 - f p) * retryMean n f i s := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_retryWeight i h, one_mul]
    rw [retryMean, mul_sum]
    exact congrArg (f p + ·) (sum_congr rfl fun q _ => by ring)
  simp_rw [he]
  rw [expect_add_distrib, ← expect_mul, expect_sub_distrib, expect_const (slice_nonempty i h)]
  rfl

theorem twoTrialSuccess_mem (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    twoTrialSuccess n f ∈ Set.Icc (0 : ℝ) 1 := by
  have he (i : Fin 3) (s : ℕ) (hs : s ∈ range (n + 1)) :
      sliceMean n f i s + (1 - sliceMean n f i s) * retryMean n f i s ∈
        Set.Icc (0 : ℝ) 1 := by
    have h := Nat.le_of_lt_succ (mem_range.mp hs)
    obtain ⟨ha, hb⟩ := sliceMean_mem hf i h
    obtain ⟨hx, hy⟩ := retryMean_mem hf i h
    exact ⟨add_nonneg ha (mul_nonneg (sub_nonneg.mpr hb) hx),
      by linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy)]⟩
  rw [twoTrialSuccess_eq]
  exact ⟨expect_nonneg (fun i _ => expect_nonneg (fun s hs => (he i s hs).1)),
    expect_le univ_nonempty (fun i _ => expect_le (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun s hs => (he i s hs).2))⟩

/-! ### Comparing two directions on the lower square -/

private def low (n : ℕ) := (range (n + 1)).filter (fun s => 2 * s ≤ n)

private def base (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :=
  ∑ s ∈ low n, sliceMean n f i s

private def gain (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :=
  ∑ s ∈ range (n + 1), (1 - sliceMean n f i s) * retryMean n f i s

private theorem compl_mem (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ p ∈ triangle n, 1 - f p ∈ Set.Icc (0 : ℝ) 1 :=
  fun p hp => ⟨sub_nonneg.mpr (hf p hp).2, sub_le_self _ (hf p hp).1⟩

private theorem base_nonneg (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    0 ≤ base n f i :=
  sum_nonneg fun _ hs => (sliceMean_mem hf i
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1))).1

private theorem gain_nonneg (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    0 ≤ gain n f i := by
  apply sum_nonneg
  intro s hs
  have h := Nat.le_of_lt_succ (mem_range.mp hs)
  exact mul_nonneg (sub_nonneg.mpr (sliceMean_mem hf i h).2) (retryMean_mem hf i h).1

private theorem uniform_part (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) (hs : s ≤ n) : sliceMean n f i s ≤ 2 * retryMean n f i s := by
  rw [sliceMean_eq f i hs, retryMean, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf p (mem_slice.mp hp).1).1
  rw [retryWeight]
  linarith [sum_nonneg (s := univ.erase i) fun j _ => endWeight_nonneg n i j p]

private theorem along_slice (n : ℕ) (f g : GridPoint → ℝ) (i : Fin 3) :
    (∑ p ∈ triangle n, sliceMean n f i (p i) * g p) =
      ∑ s ∈ range (n + 1), ((slice n i s).card : ℝ) *
        (sliceMean n f i s * sliceMean n g i s) := by
  rw [← sum_slices n i]
  apply sum_congr rfl
  intro s _
  rw [mul_left_comm, show ((slice n i s).card : ℝ) * sliceMean n g i s =
    ∑ p ∈ slice n i s, g p from card_mul_expect _ _, mul_sum]
  exact sum_congr rfl (fun p hp => by rw [(mem_slice.mp hp).2])

private theorem error_sum (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    (∑ p ∈ triangle n, sliceMean n f i (p i) * (1 - f p)) ≤
      2 * ((n : ℝ) + 1) * gain n f i := by
  rw [along_slice, gain, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hs)
  have h₁ := sliceMean_mem hf i h
  have h₂ : ((slice n i s).card : ℝ) ≤ (n : ℝ) + 1 := by
    rw [card_slice i h]
    exact_mod_cast Nat.succ_le_succ (Nat.sub_le n s)
  rw [sliceMean_compl f i h]
  apply (mul_le_mul_of_nonneg_right h₂
    (mul_nonneg h₁.1 (sub_nonneg.mpr h₁.2))).trans
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (uniform_part hf i h) (sub_nonneg.mpr h₁.2))
    (by positivity : 0 ≤ (n : ℝ) + 1)]

private theorem square_sum (h : i ≠ j) {g : GridPoint → ℝ} (hg : ∀ p ∈ triangle n, 0 ≤ g p) :
    (∑ s ∈ low n, ∑ b ∈ low n, g (pointAt n i j s b)) ≤ ∑ p ∈ triangle n, g p := by
  let F (x : ℕ × ℕ) := pointAt n i j x.1 x.2
  have hinj : Function.Injective F := by
    intro x y e
    exact Prod.ext (by simpa only [F, first_coord] using congrFun e i)
      (by simpa only [F, second_coord _ h] using congrFun e j)
  rw [← sum_product' (f := fun s b => g (pointAt n i j s b))]
  change ∑ x ∈ low n ×ˢ low n, g (F x) ≤ _
  rw [← sum_image hinj.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => hg p hp)
  intro p hp
  obtain ⟨⟨s, b⟩, hsb, rfl⟩ := mem_image.mp hp
  have hs : 2 * s ≤ n := (mem_filter.mp (mem_product.mp hsb).1).2
  have hb : 2 * b ≤ n := (mem_filter.mp (mem_product.mp hsb).2).2
  exact pointAt_mem h (by omega)

private theorem base_product (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (h : i ≠ j) : base n f i * base n (fun p => 1 - f p) j ≤
      2 * ((n : ℝ) + 1) * (gain n f i + gain n f j) := by
  let g (p : GridPoint) := 1 - f p
  let u (p : GridPoint) := sliceMean n f i (p i)
  let v (p : GridPoint) := sliceMean n g j (p j)
  have hu (p : GridPoint) (hp : p ∈ triangle n) : u p ∈ Set.Icc (0 : ℝ) 1 :=
    sliceMean_mem hf i (coord_le (mem_triangle.mp hp) i)
  have hv (p : GridPoint) (hp : p ∈ triangle n) : v p ∈ Set.Icc (0 : ℝ) 1 :=
    sliceMean_mem (compl_mem hf) j (coord_le (mem_triangle.mp hp) j)
  have hm : (∑ p ∈ triangle n, v p * f p) = ∑ p ∈ triangle n, sliceMean n f j (p j) * g p := by
    unfold v
    rw [along_slice, along_slice]
    exact sum_congr rfl fun _ _ => by rw [mul_comm (sliceMean n g _ _)]
  have he : base n f i * base n g j ≤ ∑ p ∈ triangle n, u p * v p := by
    rw [base, base, sum_mul_sum]
    simpa only [u, v, first_coord, second_coord _ h] using
      square_sum h (g := fun p => u p * v p) (fun p hp => mul_nonneg (hu p hp).1 (hv p hp).1)
  apply he.trans
  rw [mul_add]
  refine le_trans ?_ (add_le_add (error_sum hf i) (hm.le.trans (error_sum hf j)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  change u p * v p ≤ u p * (1 - f p) + v p * f p
  have h₁ := mul_nonneg (mul_nonneg (hu p hp).1 (sub_nonneg.mpr (hv p hp).2))
    (sub_nonneg.mpr (hf p hp).2)
  have h₂ := mul_nonneg (mul_nonneg (hv p hp).1 (sub_nonneg.mpr (hu p hp).2)) (hf p hp).1
  linarith

/-! ### Controlling large coordinates by the two other directions -/

private def restrictLow (n : ℕ) (i : Fin 3) (g : GridPoint → ℝ) (p : GridPoint) :=
  if 2 * p i ≤ n then g p else 0

private theorem sum_low (n : ℕ) (i : Fin 3) (g : GridPoint → ℝ) :
    (∑ p ∈ triangle n, restrictLow n i g p) =
      ∑ s ∈ low n, ∑ p ∈ slice n i s, g p := by
  rw [← sum_slices n i, low, sum_filter]
  apply sum_congr rfl
  intro s _
  rw [ite_sum_zero]
  exact sum_congr rfl fun p hp => by rw [restrictLow, (mem_slice.mp hp).2]

private def lowUniform (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :=
  restrictLow n i (fun p => uniformWeight n (p i) * f p)

private def lowEnd (n : ℕ) (f : GridPoint → ℝ) (i j : Fin 3) :=
  restrictLow n i (fun p => endWeight n i j p * f p)

private theorem lowUniform_sum (n : ℕ) (f : GridPoint → ℝ) (i : Fin 3) :
    (∑ p ∈ triangle n, lowUniform n f i p) = base n f i := by
  rw [lowUniform, sum_low, base]
  exact sum_congr rfl fun s hs =>
    (sliceMean_eq f i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1))).symm

private theorem lowEnd_sum (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (h : i ≠ j) :
    (∑ p ∈ triangle n, lowEnd n f i j p) ≤ base n f i + 4 * gain n f i := by
  have hrow (s : ℕ) (hs : s ≤ n) :
      (∑ p ∈ slice n i s, endWeight n i j p * f p) ≤
        sliceMean n f i s + 4 * ((1 - sliceMean n f i s) * retryMean n f i s) := by
    have he : (∑ p ∈ slice n i s, endWeight n i j p * f p) ≤ 1 :=
      (sum_le_sum fun p hp => mul_le_of_le_one_right (endWeight_nonneg n i j p)
        (hf p (mem_slice.mp hp).1).2).trans_eq (sum_endWeight h hs)
    have hr : (∑ p ∈ slice n i s, endWeight n i j p * f p) ≤ 4 * retryMean n f i s := by
      rw [retryMean, mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hf p (mem_slice.mp hp).1).1
      rw [retryWeight]
      have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm, mem_univ _⟩
      linarith [uniformWeight_pos n (p i), single_le_sum (f := fun k => endWeight n i k p)
        (fun _ _ => endWeight_nonneg _ _ _ _) hj]
    obtain ⟨hx, hy⟩ := sliceMean_mem hf i hs
    linarith only [mul_nonneg hx (sub_nonneg.mpr he),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hr)]
  rw [lowEnd, sum_low]
  apply (sum_le_sum (fun s hs => hrow s
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1)))).trans
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro s hs _
  have h' := Nat.le_of_lt_succ (mem_range.mp hs)
  exact mul_nonneg (sub_nonneg.mpr (sliceMean_mem hf i h').2) (retryMean_mem hf i h').1

private theorem end_covers (hf : 0 ≤ f p) (hp : p ∈ triangle n)
    (h : i ≠ j) (hb : 2 * p i ≤ n) (hc : n ≤ 2 * p i + p j) :
    uniformWeight n (p j) * f p ≤ lowEnd n f i j p := by
  rw [lowEnd, restrictLow, ite_eq_left hb, endWeight, ite_eq_left hc]
  apply mul_le_mul_of_nonneg_right _ hf
  rw [uniformWeight, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact Nat.cast_le.mpr (by have := two_le hp h; omega)

private theorem total_bound {k : Fin 3} (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    total n f i ≤ base n f i + (base n f j + 4 * gain n f j) +
      (base n f k + 4 * gain n f k) := by
  rw [total_eq, ← lowUniform_sum]
  refine le_trans ?_ (add_le_add (add_le_add (le_refl _) (lowEnd_sum hf hij.symm))
    (lowEnd_sum hf hik.symm))
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have he (a : Fin 3) : 0 ≤ lowEnd n f a i p := by
    unfold lowEnd restrictLow
    split
    · exact mul_nonneg (endWeight_nonneg _ _ _ _) (hf p hp).1
    · exact le_rfl
  rw [lowUniform, restrictLow]
  split
  · exact (le_add_of_nonneg_right (he j)).trans (le_add_of_nonneg_right (he k))
  · next ht =>
    rw [zero_add]
    have ha := two_le hp hij
    have hb := two_le hp hik
    have hc : p i + p j + p k = n := by
      rw [mem_triangle] at hp
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> omega
    by_cases h : n ≤ 2 * p j + p i
    · exact (end_covers (hf p hp).1 hp hij.symm (by omega) h).trans
        (le_add_of_nonneg_right (he k))
    · exact (end_covers (hf p hp).1 hp hik.symm (by omega) (by omega)).trans
        (le_add_of_nonneg_left (he j))

private theorem either_low (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (h : i ≠ j) :
    (∑ p ∈ triangle n, f p) ≤ ((n : ℝ) + 1) * (base n f i + base n f j) := by
  rw [← lowUniform_sum, ← lowUniform_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p hp
  have hn (k : Fin 3) : 0 ≤ lowUniform n f k p := by
    unfold lowUniform restrictLow
    split
    · exact mul_nonneg (uniformWeight_pos _ _).le (hf p hp).1
    · exact le_rfl
  have hb (k : Fin 3) (hk : 2 * p k ≤ n) : f p ≤ ((n : ℝ) + 1) * lowUniform n f k p := by
    rw [lowUniform, restrictLow, ite_eq_left hk, ← mul_assoc, uniformWeight, ← div_eq_mul_inv]
    apply le_mul_of_one_le_left (hf p hp).1
    rw [one_le_div (by positivity)]
    exact_mod_cast Nat.succ_le_succ (Nat.sub_le n (p k))
  by_cases hi : 2 * p i ≤ n
  · exact (hb i hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn j)) (by positivity))
  · have hj : 2 * p j ≤ n := by have := two_le hp h; omega
    exact (hb j hj).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn i)) (by positivity))

/-! ### Area and two-trial success bounds -/

private theorem area_le (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    (∑ p ∈ triangle n, f p) ≤ ((n : ℝ) + 1)^2 := by
  rw [← sum_slices n 0]
  have he (s : ℕ) (hs : s ∈ range (n + 1)) :
      (∑ p ∈ slice n 0 s, f p) ≤ (n : ℝ) + 1 := by
    refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ))
      fun p hp => (hf p (mem_slice.mp hp).1).2) ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_slice 0 (Nat.le_of_lt_succ (mem_range.mp hs))]
    exact_mod_cast Nat.succ_le_succ (Nat.sub_le n s)
  apply (sum_le_sum he).trans_eq
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, sq]

-- For two slice labels, charge the product of the means to the earlier label.
-- A label occurs as the earlier one exactly as often as its slice has points.
private theorem total_sq (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    total n f i ^ 2 ≤ 2 * ∑ p ∈ triangle n, f p := by
  let r := sliceMean n f i
  let u (s b : ℕ) := if s ≤ b then r s else 0
  have h (s : ℕ) (hs : s ∈ range (n + 1)) : r s ∈ Set.Icc (0 : ℝ) 1 :=
    sliceMean_mem hf i (Nat.le_of_lt_succ (mem_range.mp hs))
  have he : (∑ s ∈ range (n + 1), ∑ b ∈ range (n + 1), u s b) = ∑ p ∈ triangle n, f p := by
    rw [← sum_slices n i]
    apply sum_congr rfl
    intro s hs
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    have hm : (range (n + 1)).filter (s ≤ ·) = Icc s n := by
      ext b
      simp only [mem_filter, mem_Icc, mem_range]
      omega
    unfold u
    rw [← sum_filter, hm, sum_const, nsmul_eq_mul, Nat.card_Icc,
      show n + 1 - s = n - s + 1 by omega, ← card_slice i hs']
    exact card_mul_expect _ _
  have he' : (∑ s ∈ range (n + 1), ∑ b ∈ range (n + 1), u b s) =
      ∑ p ∈ triangle n, f p := sum_comm.trans he
  rw [total, sq, sum_mul_sum, two_mul]
  refine le_trans ?_ (add_le_add he.le he'.le)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  change r s * r b ≤ u s b + u b s
  unfold u
  have h₁ := h s hs
  have h₂ := h b hb
  split <;> split <;>
    first | omega | linarith [h₁.1, h₂.1, mul_le_of_le_one_right h₁.1 h₂.2,
      mul_le_of_le_one_left h₂.1 h₁.2]

/-- The square of the first-trial probability is bounded by twice the
unnormalized mass divided by the area of the enclosing lattice square. -/
theorem mean_sq_le (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    ((n : ℝ) + 1)^2 * firstMean n f ^ 2 ≤ 2 * ∑ p ∈ triangle n, f p := by
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin 3)) (total n f) univ_nonempty
  have h : ((n : ℝ) + 1) * firstMean n f ≤ total n f i := by
    have he : (∑ j : Fin 3, total n f j) ≤ 3 * total n f i := by
      rw [Fin.sum_univ_three]
      linarith [hi 0 (mem_univ _), hi 1 (mem_univ _), hi 2 (mem_univ _)]
    rw [firstMean_eq]
    change ((n : ℝ) + 1) * ((∑ j : Fin 3, total n f j) / _) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n : ℝ) + 1)]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (firstMean_mem hf).1) h 2).trans
    (total_sq hf i)

-- Compare the low mass of each direction with failures in the other two.
private theorem base_area {k : Fin 3} (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    base n f i * (∑ p ∈ triangle n, (1 - f p)) ≤
      2 * ((n : ℝ) + 1)^2 * (2 * gain n f i + gain n f j + gain n f k) := by
  apply (mul_le_mul_of_nonneg_left (either_low (compl_mem hf) hjk) (base_nonneg hf i)).trans
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left (base_product hf hij) hn,
    mul_le_mul_of_nonneg_left (base_product hf hik) hn]

private theorem total_area (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin 3, total n f i) * (∑ p ∈ triangle n, (1 - f p)) ≤
      32 * ((n : ℝ) + 1)^2 * ∑ i : Fin 3, gain n f i := by
  let A := ∑ p ∈ triangle n, (1 - f p)
  let G := ∑ i : Fin 3, gain n f i
  let B := ∑ i : Fin 3, base n f i
  have hA : 0 ≤ A := sum_nonneg fun p hp => (compl_mem hf p hp).1
  have hG : 0 ≤ G := sum_nonneg fun i _ => gain_nonneg hf i
  have hB : B * A ≤ 8 * ((n : ℝ) + 1)^2 * G := by
    unfold A B G
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith only [base_area (i := 0) (j := 1) (k := 2) hf (by decide) (by decide) (by decide),
      base_area (i := 1) (j := 2) (k := 0) hf (by decide) (by decide) (by decide),
      base_area (i := 2) (j := 0) (k := 1) hf (by decide) (by decide) (by decide)]
  have ht : (∑ i : Fin 3, total n f i) ≤ 3 * B + 8 * G := by
    unfold B G
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    linarith only [total_bound (i := 0) (j := 1) (k := 2) hf (by decide) (by decide) (by decide),
      total_bound (i := 1) (j := 2) (k := 0) hf (by decide) (by decide) (by decide),
      total_bound (i := 2) (j := 0) (k := 1) hf (by decide) (by decide) (by decide)]
  have he : A ≤ ((n : ℝ) + 1)^2 := area_le (compl_mem hf)
  apply (mul_le_mul_of_nonneg_right ht hA).trans
  change _ ≤ 32 * ((n : ℝ) + 1)^2 * G
  linarith only [hB, mul_le_mul_of_nonneg_right he hG]

/-- A gain independent of the side length from one retry on the same slice. -/
theorem success_ge (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    firstMean n f + firstMean n f * (1 - firstMean n f)^2 / 64 ≤ twoTrialSuccess n f := by
  let N := (n : ℝ) + 1
  let T := ∑ i : Fin 3, total n f i
  let G := ∑ i : Fin 3, gain n f i
  have hN : 0 < N := by unfold N; positivity
  have hT : T = 3 * N * firstMean n f := by
    rw [firstMean_eq]
    exact (mul_div_cancel₀ T (by positivity : 3 * N ≠ 0)).symm
  have ht : 0 ≤ T := hT.ge.trans' (mul_nonneg (by positivity) (firstMean_mem hf).1)
  have hs : twoTrialSuccess n f = firstMean n f + G / (3 * N) := by
    simp only [twoTrialSuccess, sum_add_distrib]
    change (T + G) / (3 * N) = _
    rw [add_div, hT, mul_div_cancel_left₀ _ (by positivity : 3 * N ≠ 0)]
  have h := mean_sq_le (compl_mem hf)
  rw [firstMean_compl] at h
  rw [hs]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hN 2)
  calc
    _ = T * (N^2 * (1 - firstMean n f)^2) := by rw [hT]; ring
    _ ≤ T * (2 * ∑ p ∈ triangle n, (1 - f p)) := mul_le_mul_of_nonneg_left h ht
    _ ≤ N^2 * (G * 64) := by
      have he : T * (∑ p ∈ triangle n, (1 - f p)) ≤ 32 * N^2 * G := total_area hf
      linarith only [he]

/-- One direction achieves at least the guaranteed gain. -/
theorem exists_direction (hf : ∀ p ∈ triangle n, f p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i, firstMean n f + firstMean n f * (1 - firstMean n f)^2 / 64 ≤ directional n f i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (directional n f) univ_nonempty
  refine ⟨i, (success_ge hf).trans ?_⟩
  rw [twoTrialSuccess_eq]
  exact expect_le univ_nonempty hi

/-- First-trial hitting probability of an arbitrary finite target. -/
theorem firstMean_indicator (n : ℕ) (A : Finset GridPoint) :
    firstMean n (fun p => if p ∈ A then 1 else 0) =
      ∑ p ∈ triangle n ∩ A, firstWeight n p := by
  simp only [firstMean, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter]

/-- Two-trial hitting bound in terms of the first-trial mass of a target. -/
theorem success_ge_indicator (n : ℕ) (A : Finset GridPoint) :
    let d := ∑ p ∈ triangle n ∩ A, firstWeight n p
    d + d * (1 - d)^2 / 64 ≤ twoTrialSuccess n (fun p => if p ∈ A then 1 else 0) := by
  dsimp only
  rw [← firstMean_indicator]
  exact success_ge fun _ _ => by split <;> simp

end

end GoldbachCircleToolkit.TriangularSampling
