/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipped mass under an energy budget

Each coordinate has a nonnegative unit rate and a cap on its reward.
A single energy price gives an upper bound even for allocations exceeding
their caps. Filling cheap coordinates and interpolating on one tied level
attains the bound. A final uniform scaling enforces the mass budget.

Main entry points: dual_bound, certified_optimal, exists_optimal.
See docs/attribution.d/ClippedAllocationKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.ClippedAllocation

open Finset
noncomputable section

variable {I : Type*} [Fintype I] {rate cap a : I → ℝ} {ε M μ : ℝ}

/-- The energy price bound before imposing the mass budget. -/
def price (rate cap : I → ℝ) (ε μ : ℝ) :=
  μ * ε + ∑ i, cap i * max (1 - μ * rate i) 0

/-- Every nonnegative price bounds the clipped reward. -/
theorem dual_bound (hr : ∀ i, 0 ≤ rate i) (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i, 0 ≤ a i) (he : ∑ i, rate i * a i ≤ ε) (hm : 0 ≤ μ) :
    ∑ i, min (a i) (cap i) ≤ price rate cap ε μ := by
  unfold price
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he hm) le_rfl)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := min (a i) (cap i)
  calc
    _ = μ * rate i * x + x * (1 - μ * rate i) := by dsimp [x]; ring
    _ ≤ _ := by
      rw [mul_assoc μ]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (hr i)) hm)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) (le_min (ha i) (hc i))).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_right _ _)))

/-- Include a separate budget on total mass. -/
theorem budget_bound (hr : ∀ i, 0 ≤ rate i) (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i, 0 ≤ a i) (he : ∑ i, rate i * a i ≤ ε)
    (hs : ∑ i, a i ≤ M) (hm : 0 ≤ μ) :
    ∑ i, min (a i) (cap i) ≤ min M (price rate cap ε μ) :=
  le_min ((sum_le_sum fun i _ => min_le_left (a i) (cap i)).trans hs)
    (dual_bound hr hc ha he hm)

/-- A price certificate allows arbitrary fills at break-even and unused energy at price zero. -/
structure Certificate (rate cap a : I → ℝ) (ε μ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  capped : ∀ i, a i ≤ cap i
  feasible : ∑ i, rate i * a i ≤ ε
  price_nonneg : 0 ≤ μ
  tight : μ * (∑ i, rate i * a i) = μ * ε
  cheap : ∀ i, μ * rate i < 1 → a i = cap i
  costly : ∀ i, 1 < μ * rate i → a i = 0

/-- Complementary slackness gives the exact value. -/
theorem Certificate.value (h : Certificate rate cap a ε μ) :
    ∑ i, a i = price rate cap ε μ := by
  unfold price
  rw [← h.tight, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (μ * rate i) 1 with hl | hl | hl
  · rw [max_eq_left (sub_nonneg.mpr hl.le), h.cheap i hl]
    ring
  · rw [← mul_assoc, hl, sub_self, max_self, mul_zero, add_zero, one_mul]
  · rw [max_eq_right (sub_nonpos.mpr hl.le), h.costly i hl]
    simp

/-- A certified allocation dominates every feasible competitor, including uncapped ones. -/
theorem certified_optimal (h : Certificate rate cap a ε μ) (hr : ∀ i, 0 ≤ rate i)
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) (he : ∑ i, rate i * b i ≤ ε) :
    ∑ i, min (b i) (cap i) ≤ ∑ i, min (a i) (cap i) := by
  simp_rw [min_eq_left (h.capped _)]
  rw [h.value]
  exact dual_bound hr (fun i => (h.nonneg i).trans (h.capped i)) hb he h.price_nonneg

/-- Fill all coordinates below the cutoff and a common fraction of those at it. -/
def fill (rate cap : I → ℝ) (t u : ℝ) (i : I) : ℝ :=
  (if rate i < t then cap i else 0) + (if rate i = t then u * cap i else 0)

/-- Interpolate between strict and weak cumulative costs at a positive cutoff. -/
theorem threshold_certificate {t : ℝ} (hc : ∀ i, 0 ≤ cap i) (ht : 0 < t)
    (hl : ∑ i with rate i < t, rate i * cap i ≤ ε)
    (hu : ε < ∑ i with rate i ≤ t, rate i * cap i) :
    ∃ u ∈ Set.Ico (0 : ℝ) 1, Certificate rate cap (fill rate cap t u) ε t⁻¹ := by
  let L := ∑ i with rate i < t, rate i * cap i
  let D := ∑ i with rate i = t, rate i * cap i
  have hsum : (∑ i with rate i ≤ t, rate i * cap i) = L + D := by
    unfold L D
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (rate i) t with h | h | h
    · simp [h.le, h, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne']
  rw [hsum] at hu
  change L ≤ ε at hl
  have hd : 0 < D := by linarith
  let u := (ε - L) / D
  have hn : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ho : u < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (∑ i, rate i * fill rate cap t u i) = ε := by
    calc
      _ = L + u * D := by
        unfold L D
        rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [fill, mul_add, mul_ite, mul_zero, mul_left_comm (rate i) u]
      _ = ε := by rw [show u * D = ε - L from div_mul_cancel₀ _ hd.ne']; ring
  refine ⟨u, ⟨hn, ho⟩, ?_, ?_, he.le, (inv_pos.mpr ht).le, by rw [he], ?_, ?_⟩
  · intro i
    unfold fill
    apply add_nonneg
    · split <;> first | exact hc i | exact le_rfl
    · split <;> first | exact mul_nonneg hn (hc i) | exact le_rfl
  · intro i
    by_cases h : rate i = t
    · simp [fill, h, mul_le_of_le_one_left (hc i) ho.le]
    · simp only [fill, ite_eq_right h, add_zero]
      split
      · exact le_rfl
      · exact hc i
  · intro i h
    have hi : rate i < t := by simpa using (inv_mul_lt_iff₀ ht).mp h
    simp [fill, hi, hi.ne]
  · intro i h
    have hi : t < rate i := by simpa using (lt_inv_mul_iff₀ ht).mp h
    simp [fill, hi.not_gt, hi.ne']

/-- Find the first level with unaffordable cumulative cost, or fill all caps at price zero. -/
theorem exists_certificate (hr : ∀ i, 0 ≤ rate i) (hc : ∀ i, 0 ≤ cap i) (he : 0 ≤ ε) :
    ∃ a μ, Certificate rate cap a ε μ := by
  by_cases h : ∑ i, rate i * cap i ≤ ε
  · exact ⟨cap, 0, hc, fun _ => le_rfl, h, le_rfl, by simp, fun _ _ => rfl,
      fun _ h' => by rw [zero_mul] at h'; exact (not_lt_of_ge zero_le_one h').elim⟩
  let C (t : ℝ) := ∑ i with rate i ≤ t, rate i * cap i
  let S := univ.filter fun i => ε < C (rate i)
  have hn : S.Nonempty := by
    have hu : (univ : Finset I).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at h
      exact h he
    obtain ⟨j, _, hj⟩ := exists_max_image univ rate hu
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    unfold C
    rw [filter_true_of_mem hj]
    exact lt_of_not_ge h
  obtain ⟨k, hk, hmin⟩ := exists_min_image S rate hn
  have hu := (mem_filter.mp hk).2
  have hp : 0 < rate k := by
    by_contra! hn
    have hz : C (rate k) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [le_antisymm (((mem_filter.mp hi).2).trans hn) (hr i), zero_mul]
    exact (hu.trans_le hz.le).not_ge he
  have hl : ∑ i with rate i < rate k, rate i * cap i ≤ ε := by
    let T := univ.filter fun i => rate i < rate k
    by_cases ht : T.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := exists_max_image T rate ht
      have hjk := (mem_filter.mp hj).2
      have ht' : T = univ.filter fun i => rate i ≤ rate j := by
        ext i
        exact ⟨fun hi => mem_filter.mpr ⟨mem_univ _, hjmax i hi⟩,
          fun hi => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hi).2 hjk⟩⟩
      change ∑ i ∈ T, rate i * cap i ≤ ε
      rw [ht']
      exact le_of_not_gt fun hj' => hjk.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _, hj'⟩))
    · change ∑ i ∈ T, rate i * cap i ≤ ε
      rwa [not_nonempty_iff_eq_empty.mp ht, sum_empty]
  obtain ⟨u, _, hf⟩ := threshold_certificate hc hp hl hu
  exact ⟨_, _, hf⟩

/-- Exact finite duality with arbitrary nonnegative budgets, including zero.
The witness lies inside the caps and reaches the minimum of the two upper bounds. -/
theorem exists_optimal (hr : ∀ i, 0 ≤ rate i) (hc : ∀ i, 0 ≤ cap i)
    (he : 0 ≤ ε) (hs : 0 ≤ M) :
    ∃ a : I → ℝ, ∃ μ : ℝ, 0 ≤ μ ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ cap i) ∧
      (∑ i, rate i * a i) ≤ ε ∧ (∑ i, a i) ≤ M ∧
      (∑ i, min (a i) (cap i)) = min M (price rate cap ε μ) ∧
      ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → (∑ i, rate i * b i) ≤ ε → (∑ i, b i) ≤ M →
        (∑ i, min (b i) (cap i)) ≤ ∑ i, min (a i) (cap i) := by
  obtain ⟨x, μ, h⟩ := exists_certificate hr hc he
  obtain ⟨u, hu, hv, hx⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      u * (∑ i, x i) = min M (price rate cap ε μ) := by
    rw [← h.value]
    rcases le_or_gt (∑ i, x i) M with ht | ht
    · exact ⟨1, zero_le_one, le_rfl, by rw [one_mul, min_eq_right ht]⟩
    · have hp := hs.trans_lt ht
      exact ⟨M / (∑ i, x i), div_nonneg hs hp.le, ((div_lt_one hp).mpr ht).le,
        by rw [div_mul_cancel₀ _ hp.ne', min_eq_left ht.le]⟩
  let a (i : I) := u * x i
  have ha (i : I) : a i ≤ x i := mul_le_of_le_one_left (h.nonneg i) hv
  have hc' (i : I) := (ha i).trans (h.capped i)
  have hsum : (∑ i, a i) = min M (price rate cap ε μ) := by
    unfold a
    rw [← mul_sum, hx]
  have hval : (∑ i, min (a i) (cap i)) = min M (price rate cap ε μ) := by
    simp_rw [min_eq_left (hc' _)]
    exact hsum
  refine ⟨a, μ, h.price_nonneg, fun i => mul_nonneg hu (h.nonneg i), hc', ?_,
    hsum.le.trans (min_le_left _ _), hval, ?_⟩
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hr i)).trans h.feasible
  · intro b hb he' hs'
    rw [hval]
    exact budget_bound hr hc hb he' hs' h.price_nonneg

end
end GoldbachCircleToolkit.ClippedAllocation
