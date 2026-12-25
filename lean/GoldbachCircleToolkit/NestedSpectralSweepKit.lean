/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A finite spectral sweep

Given squared eigenvalues and nonnegative error rates per direction, find a positive
eigenvalue threshold retaining both rank and mass with controlled mean error.
Repeated eigenvalues enter together. All sums use the original multiplicities.
-/

open Finset

namespace GoldbachCircleToolkit.NestedSpectralSweep

/-- The width of each step can be chosen so that the cumulative width at every
breakpoint equals the breakpoint. -/
theorem exists_widths (D : Finset ℝ) (hD : ∀ t ∈ D, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ t ∈ D, ∑ u ∈ D with u ≤ t, w u = t := by
  induction D using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  | insert a D hlt ih =>
    obtain ⟨w, hw, hsum⟩ := ih fun t ht => hD t (mem_insert_of_mem ht)
    have hle : ∑ t ∈ D, w t ≤ a := by
      rcases D.eq_empty_or_nonempty with rfl | h
      · simpa using hD a (mem_insert_self _ _)
      · have hm := hsum _ (max'_mem D h)
        rw [filter_true_of_mem (fun t ht => le_max' D t ht)] at hm
        exact hm.le.trans (hlt _ (max'_mem D h)).le
    let v := fun t => if t = a then a - ∑ u ∈ D, w u else w t
    have ha : a ∉ D := fun h => lt_irrefl _ (hlt a h)
    have heq (t) (ht : t ∈ D) : v t = w t := ite_eq_right (hlt t ht).ne
    refine ⟨v, fun t => ?_, fun t ht => ?_⟩
    · unfold v
      split
      · exact sub_nonneg.mpr hle
      · exact hw _
    rcases mem_insert.mp ht with rfl | ht
    · rw [filter_true_of_mem (by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact le_rfl
            · exact (hlt x hx).le), sum_insert ha, sum_congr rfl heq]
      simp [v]
    · rw [filter_insert, ite_eq_right (not_le.mpr (hlt t ht))]
      exact (sum_congr rfl (fun u hu => heq u (mem_filter.mp hu).1)).trans (hsum t ht)

/-- Discard at most a quarter of the weighted rank for each threshold,
then compare the remaining cost with the remaining weighted rank. -/
private theorem extract (D : Finset ℝ) (w n m c : ℝ → ℝ) {s z E : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hn : ∀ t, 0 ≤ n t) (hs : 0 < s)
    (hc : ∀ t, 0 ≤ c t) (hz : ∑ t ∈ D, w t ≤ z)
    (htotal : s ≤ ∑ t ∈ D, w t * n t) (hE : ∑ t ∈ D, w t * c t ≤ E)
    (hsmall : ∑ t ∈ D with 4 * m t < s, w t * n t ≤ s / 4) :
    ∃ t ∈ D, 0 < w t ∧ s ≤ 4 * z * n t ∧ s ≤ 4 * m t ∧ s * c t ≤ 2 * E * n t := by
  have hzpos : 0 < z := by
    by_contra! h
    have hzero : ∀ t ∈ D, w t = 0 := by
      intro t ht
      exact le_antisymm ((single_le_sum (f := w) (fun j _ => hw j) ht).trans (hz.trans h)) (hw t)
    have heq : ∑ t ∈ D, w t * n t = 0 := sum_eq_zero fun t ht => by rw [hzero t ht, zero_mul]
    linarith
  let A := D.filter fun t => s ≤ 4 * m t
  let L := A.filter fun t => 4 * z * n t < s
  let G := A.filter fun t => s ≤ 4 * z * n t
  have hL : ∑ t ∈ L, w t * n t ≤ s / 4 := by
    have hsum : (∑ t ∈ L, w t) ≤ z :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ |>.trans (filter_subset _ _))
        fun i _ _ => hw i).trans hz
    apply le_of_mul_le_mul_left _ hzpos
    rw [mul_sum]
    calc
      _ ≤ ∑ t ∈ L, w t * (s / 4) := by
        refine sum_le_sum fun t ht => ?_
        linarith [mul_le_mul_of_nonneg_left (mem_filter.mp ht).2.le (hw t)]
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsum (by linarith)
  have hG : s / 2 ≤ ∑ t ∈ G, w t * n t := by
    have ha := sum_filter_add_sum_filter_not D (fun t => 4 * m t < s) (fun t => w t * n t)
    have hb := sum_filter_add_sum_filter_not A (fun t => 4 * z * n t < s) (fun t => w t * n t)
    simp only [not_lt] at ha hb
    change (∑ t ∈ L, w t * n t) + (∑ t ∈ G, w t * n t) = _ at hb
    unfold A at *
    linarith
  have hcost : ∑ t ∈ G, w t * c t ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ |>.trans (filter_subset _ _))
      fun i _ _ => mul_nonneg (hw i) (hc i)).trans hE
  have hEp := (sum_nonneg fun t _ => mul_nonneg (hw t) (hc t)).trans hE
  have hex : ∃ k ∈ G, 0 < w k := by
    by_contra! hnull
    have hle : ∑ t ∈ G, w t * n t ≤ 0 :=
      sum_nonpos fun t ht => mul_nonpos_of_nonpos_of_nonneg (hnull t ht) (hn t)
    linarith only [hG, hs, hle]
  obtain ⟨k, hk, hkpos⟩ := hex
  by_contra! h
  have hbad (t : ℝ) (ht : t ∈ G) (hp : 0 < w t) :
      2 * E * (w t * n t) < s * (w t * c t) := by
    have he := h t (mem_filter.mp (mem_filter.mp ht).1).1 hp
      (mem_filter.mp ht).2 (mem_filter.mp (mem_filter.mp ht).1).2
    linarith [mul_lt_mul_of_pos_left he hp]
  have hlt : 2 * E * (∑ t ∈ G, w t * n t) < s * (∑ t ∈ G, w t * c t) := by
    rw [mul_sum, mul_sum]
    refine sum_lt_sum (fun t ht => ?_) ⟨k, hk, hbad k hk hkpos⟩
    rcases (hw t).eq_or_lt with hwt | hwt
    · simp [← hwt]
    · exact (hbad t ht hwt).le
  linarith [mul_le_mul_of_nonneg_left hG hEp, mul_le_mul_of_nonneg_left hcost hs.le]


variable {ι : Type*}

/-- The finite layer-cake identity for arbitrary signed per-direction data. -/
theorem layer_sum (I : Finset ι) (x f : ι → ℝ) (D : Finset ℝ) (w : ℝ → ℝ)
    (hx : ∀ i ∈ I, x i ∈ D) (hw : ∀ t ∈ D, ∑ u ∈ D with u ≤ t, w u = t) :
    ∑ t ∈ D, w t * (∑ i ∈ I with t ≤ x i, f i) = ∑ i ∈ I, x i * f i := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, ← sum_mul, hw _ (hx i hi)]

/-- A positive level, drawn from the input weights, retains at least a quarter
of the mass and at least a quarter of the effective rank. Its mean error is
at most twice the global weighted mean (or the corresponding budget bound).
The inequalities are stated without division. -/
theorem exists_threshold (I : Finset ι) (x e : ι → ℝ) {z M E : ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i) (hz : ∀ i ∈ I, x i ≤ z)
    (he : ∀ i ∈ I, 0 ≤ e i) (hp : 0 < M) (hm : ∑ i ∈ I, x i = M)
    (hE : ∑ i ∈ I, x i * e i ≤ E) :
    ∃ t ∈ I.image x, 0 < t ∧ (I.filter fun i => t ≤ x i).Nonempty ∧
      M ≤ 4 * z * ((I.filter fun i => t ≤ x i).card : ℝ) ∧
      M ≤ 4 * (∑ i ∈ I with t ≤ x i, x i) ∧
      M * (∑ i ∈ I with t ≤ x i, e i) ≤
        2 * E * ((I.filter fun i => t ≤ x i).card : ℝ) := by
  let D := I.image x
  have hD (t) (ht : t ∈ D) : 0 ≤ t ∧ t ≤ z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact ⟨hx i hi, hz i hi⟩
  obtain ⟨w, hw, hsum⟩ := exists_widths D fun t ht => (hD t ht).1
  have hI : I.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hm
    exact hp.ne hm
  have hwidth : ∑ t ∈ D, w t ≤ z := by
    have hd : D.Nonempty := hI.image x
    have ht := max'_mem D hd
    have h := hsum _ ht
    rw [filter_true_of_mem (fun t ht => le_max' D t ht)] at h
    exact h.le.trans (hD _ ht).2
  let R := fun t => I.filter fun i => t ≤ x i
  let n := fun t => ((R t).card : ℝ)
  let m := fun t => ∑ i ∈ R t, x i
  let c := fun t => ∑ i ∈ R t, e i
  have hn (t) : 0 ≤ n t := Nat.cast_nonneg _
  have hc (t) : 0 ≤ c t := sum_nonneg fun i hi => he i (mem_filter.mp hi).1
  have hmem (i) (hi : i ∈ I) : x i ∈ D := mem_image_of_mem _ hi
  have htot : ∑ t ∈ D, w t * n t = M := by
    simpa [n, R, hm] using layer_sum I x (fun _ => 1) D w hmem hsum
  have hcost : ∑ t ∈ D, w t * c t ≤ E :=
    (layer_sum I x e D w hmem hsum).le.trans hE
  let B := D.filter fun t => 4 * m t < M
  have hsmall : ∑ t ∈ B, w t * n t ≤ M / 4 := by
    rcases B.eq_empty_or_nonempty with hb | hb
    · rw [hb, sum_empty]
      linarith
    let b := B.min' hb
    have hbM : 4 * m b < M := (mem_filter.mp (min'_mem B hb)).2
    have hsub (t) (ht : t ∈ B) : R t ⊆ R b := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
        (min'_le B t ht).trans (mem_filter.mp hi).2⟩
    let k := fun t => ∑ i ∈ R b with t ≤ x i, (1 : ℝ)
    have hk (t) (ht : t ∈ B) : n t = k t := by
      have hfilter : ((R b).filter fun i => t ≤ x i) = R t := by
        ext i
        exact ⟨fun hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,
          (mem_filter.mp hi).2⟩, fun hi => mem_filter.mpr ⟨hsub t ht hi, (mem_filter.mp hi).2⟩⟩
      simp [k, hfilter, n]
    have hkm : ∑ t ∈ D, w t * k t = m b := by
      simpa only [k, m, mul_one] using layer_sum (R b) x (fun _ => 1) D w
        (fun i hi => hmem i (mem_filter.mp hi).1) hsum
    calc
      _ = ∑ t ∈ B, w t * k t := sum_congr rfl fun t ht => by rw [hk t ht]
      _ ≤ ∑ t ∈ D, w t * k t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun t _ _ => mul_nonneg (hw t) (sum_nonneg fun _ _ => zero_le_one)
      _ ≤ _ := by linarith
  obtain ⟨t, ht, hwt, hrest⟩ := extract D w n m c hw hn hp hc hwidth htot.ge hcost hsmall
  have hpos : 0 < t := hwt.trans_le ((single_le_sum (f := w) (fun u _ => hw u)
    (show t ∈ D.filter (fun u => u ≤ t) from mem_filter.mpr ⟨ht, le_rfl⟩)).trans (hsum t ht).le)
  refine ⟨t, ht, hpos, ?_, hrest⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  exact ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩

end GoldbachCircleToolkit.NestedSpectralSweep
