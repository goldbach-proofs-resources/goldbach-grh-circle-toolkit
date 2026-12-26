/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Extract a small family of test vectors or a shared column from weak responses. Includes signed column extraction and tail estimates with an explicit quadratic error.
-/
namespace GoldbachCircleToolkit.WeakTestSelection

/-! List bounds for a common phase. Only real parts of off-diagonal entries are charged. -/
namespace PhaseList
open Finset

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (g : E) {s S u b : ℝ}
    (hg : ‖g‖ ^ 2 ≤ s) (hv : ∀ i, ‖v i‖ ^ 2 ≤ S)
    (hoff : ∀ i j, i ≠ j → (inner ℂ (v i) (v j)).re ≤ u)
    (hlarge : ∀ i, b ≤ (inner ℂ (v i) g).re)
    (hb : 0 ≤ b) (hs : 0 ≤ s)

include hv hoff in
theorem sum_energy :
    ‖∑ i, v i‖ ^ 2 ≤ (Fintype.card I : ℝ) * S +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * u := by
  classical
  have hd (i : I) : (inner ℂ (v i) (v i)).re ≤ S := by
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v i)).trans_le (hv i)
  have he : ‖∑ i, v i‖ ^ 2 = (inner ℂ (∑ i, v i) (∑ i, v i)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [he]
  simp only [sum_inner, inner_sum, Complex.re_sum]
  calc
    _ ≤ ∑ i : I, ∑ j : I, (u + if i = j then S - u else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, add_sub_cancel]
        exact hd i
      · rw [ite_eq_right h, add_zero]
        exact hoff j i (Ne.symm h)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, nsmul_eq_mul,
        card_univ]
      ring

include hg hv hoff hlarge hb hs in
theorem card_sq_le :
    (Fintype.card I : ℝ) ^ 2 * b ^ 2 ≤ s * ((Fintype.card I : ℝ) * S +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * u) := by
  have hl : (Fintype.card I : ℝ) * b ≤ ‖∑ i, v i‖ * ‖g‖ := by
    refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) (∑ i, v i) g)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [sum_inner, Complex.re_sum]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hlarge i)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hb) hl 2).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul hg (sum_energy v hv hoff) (sq_nonneg _) hs

include hg hv hoff hlarge hb hs in
/-- A real-part gap between response and cross correlation bounds the list size. -/
theorem card_le (hgap : s * u < b ^ 2) (hn : 0 < Fintype.card I) :
    (Fintype.card I : ℝ) ≤ s * (S - u) / (b ^ 2 - s * u) := by
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (Fintype.card I : ℝ))
  have h := card_sq_le v g hg hv hoff hlarge hb hs
  rw [← sub_nonneg] at h ⊢
  exact le_of_le_of_eq h (by ring)

end PhaseList

/-! Packing and covering by oriented real responses to a common test vector. -/
namespace WeakPacking
open Finset
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flip a vector only when its response to the common test is negative. -/
noncomputable def orient (y x : E) : E := if 0 ≤ inner ℝ x y then x else -x

theorem orient_norm (y x : E) : ‖orient y x‖ = ‖x‖ := by
  unfold orient
  split <;> simp

theorem orient_response (y x : E) : inner ℝ (orient y x) y = |inner ℝ x y| := by
  unfold orient
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rw [inner_neg_left, abs_of_neg (lt_of_not_ge ‹_›)]

theorem orient_pair (y x z : E) :
    |inner ℝ (orient y x) (orient y z)| = |inner ℝ x z| := by
  unfold orient
  split <;> split <;> simp [inner_neg_left, inner_neg_right]

variable (S : Finset I) (v : I → E) (y : E) (B η : ℝ)
    (hy : ‖y‖ ≤ 1) (hB : 0 ≤ B) (hη : 0 < η)
    (hv : ∀ i ∈ S, ‖v i‖ ^ 2 ≤ B)

/- One-sided separation suffices after calibration of the responses. -/
include hy hB hη hv in
/-- Use one-sided pair bounds when the response signs already agree. -/
theorem oriented_card (hr : ∀ i ∈ S, Real.sqrt η ≤ inner ℝ (v i) y)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (v i) (v j) ≤ η / 2) :
    (S.card : ℝ) ≤ 2 * B / η := by
  classical
  have hl : (S.card : ℝ) * Real.sqrt η ≤ ‖∑ i ∈ S, v i‖ := by
    calc
      _ = ∑ _i ∈ S, Real.sqrt η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, inner ℝ (v i) y := sum_le_sum hr
      _ = inner ℝ (∑ i ∈ S, v i) y := (sum_inner _ _ _).symm
      _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have hl2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hl 2
  rw [mul_pow, Real.sq_sqrt hη.le] at hl2
  have row (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, inner ℝ (v i) (v j)) ≤ B + S.card * (η / 2) := by
    rw [← add_sum_erase _ _ hi, real_inner_self_eq_norm_sq]
    refine add_le_add (hv i hi) ?_
    calc
      _ ≤ ∑ _j ∈ S.erase i, η / 2 := sum_le_sum fun j hj =>
        hs i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      _ ≤ ∑ _j ∈ S, η / 2 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => half_pos hη |>.le)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hu := sum_le_sum row
  rw [sum_const, nsmul_eq_mul] at hu
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hl2
  simp only [inner_sum] at hl2
  apply (le_div_iff₀ hη).mpr
  rcases (Nat.cast_nonneg (α := ℝ) S.card).eq_or_lt with he | he
  · rw [← he, zero_mul]
    exact mul_nonneg zero_le_two hB
  apply le_of_mul_le_mul_left _ he
  linarith only [hl2, hu]

variable (hr : ∀ i ∈ S, η ≤ (inner ℝ (v i) y) ^ 2)
include hy hB hη hv hr

/-- Calibrate the signs before applying the packing bound to absolute responses. -/
theorem card_le (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |inner ℝ (v i) (v j)| ≤ η / 2) :
    (S.card : ℝ) ≤ 2 * B / η := by
  refine oriented_card S (fun i => orient y (v i)) y B η hy hB hη
    (fun i hi => by rw [orient_norm]; exact hv i hi) ?_ ?_
  · intro i hi
    rw [orient_response, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hr i hi)
  · intro i hi j hj hij
    exact (le_abs_self _).trans ((orient_pair _ _ _).le.trans (hs i hi j hj hij))

omit hy hB hη hv hr in
private theorem maximal (K : I → I → ℝ) (hsymm : ∀ i j, K i j = K j i) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → K i j ≤ η / 2) ∧
      ∀ i ∈ S, i ∈ T ∨ ∃ j ∈ T, η / 2 < K i j := by
  classical
  let sep (T : Finset I) := ∀ i ∈ T, ∀ j ∈ T, i ≠ j → K i j ≤ η / 2
  let F := S.powerset.filter sep
  have hF : F.Nonempty := ⟨∅, by simp [F, sep]⟩
  obtain ⟨T, hT, hm⟩ := exists_max_image F card hF
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hsub
  refine ⟨T, ht, hsep, ?_⟩
  intro i hi
  by_cases h : i ∈ T
  · exact Or.inl h
  right
  by_contra! hn
  have hin : insert i T ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ht), ?_⟩
    intro j hj k hk hjk
    rcases mem_insert.mp hj with rfl | hjT <;> rcases mem_insert.mp hk with rfl | hkT
    · exact (hjk rfl).elim
    · exact hn k hkT
    · rw [hsymm]
      exact hn j hjT
    · exact hsep j hjT k hkT hjk
  have hh := hm _ hin
  rw [card_insert_of_notMem h] at hh
  exact Nat.not_succ_le_self _ hh

/-- An inclusion-maximal packing covers the other labels by strict correlations. -/
theorem extract :
    ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * B / η ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → |inner ℝ (v i) (v j)| ≤ η / 2) ∧
      ∀ i ∈ S, i ∈ T ∨ ∃ j ∈ T, η / 2 < |inner ℝ (v i) (v j)| := by
  obtain ⟨T, ht, hsep, hcover⟩ := maximal S η (fun i j => |inner ℝ (v i) (v j)|)
    (fun i j => congrArg abs (real_inner_comm _ _))
  exact ⟨T, ht, card_le T v y B η hy hB hη (fun i hi => hv i (ht hi))
    (fun i hi => hr i (ht hi)) hsep, hsep, hcover⟩

/-- With signs calibrated, the covering correlations themselves are positive. -/
theorem extract_oriented :
    ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * B / η ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → inner ℝ (orient y (v i)) (orient y (v j)) ≤ η / 2) ∧
      ∀ i ∈ S, i ∈ T ∨ ∃ j ∈ T, η / 2 < inner ℝ (orient y (v i)) (orient y (v j)) := by
  let u (i : I) := orient y (v i)
  obtain ⟨T, ht, hsep, hcover⟩ := maximal S η (fun i j => inner ℝ (u i) (u j))
    (fun i j => real_inner_comm _ _)
  refine ⟨T, ht, oriented_card T u y B η hy hB hη ?_ ?_ hsep, hsep, hcover⟩
  · intro i hi
    unfold u
    rw [orient_norm]
    exact hv i (ht hi)
  · intro i hi
    unfold u
    rw [orient_response, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hr i (ht hi))

end WeakPacking

/-! An indexed finite span with explicit residual energy and cardinality budgets. -/
namespace SparseTests

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1) (ε : ℝ) (hε : 0 < ε)

include hv hε

/-- Each failed test spends more than ε². The set stores distinct labels only. -/
theorem budget (n : ℕ) (y : E) (hy : ‖y‖ ^ 2 ≤ (n : ℝ) * ε ^ 2) :
    ∃ t : Finset ι, ∃ z ∈ Submodule.span ℝ (v '' (t : Set ι)),
      (t.card : ℝ) * ε ^ 2 + ‖y - z‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      ∀ i, |inner ℝ (v i) (y - z)| ≤ ε := by
  classical
  induction n generalizing y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hy
    have he : y = 0 := norm_eq_zero.mp (le_antisymm
      (le_of_sq_le_sq (by simpa using hy) le_rfl) (norm_nonneg _))
    exact ⟨∅, 0, Submodule.zero_mem _, by simp [he, hε.le]⟩
  | succ n ih =>
    by_cases h : ∀ i, |inner ℝ (v i) y| ≤ ε
    · exact ⟨∅, 0, Submodule.zero_mem _, by simpa using h⟩
    simp only [not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    let a := inner ℝ (v i) y
    let r := y - a • v i
    have hs : ‖r‖ ^ 2 + ‖a‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hnorm : ‖a • v i‖ ≤ ‖a‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hv i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      unfold r
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (v i) y, Real.norm_eq_abs, sq_abs]
      rw [Real.norm_eq_abs, sq_abs] at hsq
      change ‖y‖ ^ 2 - 2 * (a * a) + ‖a • v i‖ ^ 2 + a ^ 2 ≤ _
      linarith only [hsq]
    have ha : ε ^ 2 < ‖a‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ hi hε.le (by decide)
    rw [Nat.cast_succ, add_mul, one_mul] at hy
    have hr : ‖r‖ ^ 2 ≤ (n : ℝ) * ε ^ 2 := by linarith only [hy, hs, ha]
    obtain ⟨t, z, hz, hb, ht⟩ := ih r hr
    refine ⟨insert i t, a • v i + z, ?_, ?_, ?_⟩
    · apply Submodule.add_mem
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i, Finset.mem_insert_self _ _, rfl⟩)
      · exact Submodule.span_mono (Set.image_mono (show (t : Set ι) ⊆ ↑(insert i t : Finset ι)
          from fun j hj => Finset.mem_insert_of_mem hj)) hz
    · have hc : ((insert i t : Finset ι).card : ℝ) ≤ t.card + 1 := by
        exact_mod_cast Finset.card_insert_le i t
      rw [← sub_sub]
      change _ + ‖r - z‖ ^ 2 ≤ _
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ε), hb, hs, ha]
    · rw [← sub_sub]
      exact ht

/-- A unit vector admits a sparse approximation uniform over every indexed unit-ball test. -/
theorem approx (y : E) (hy : ‖y‖ ≤ 1) :
    ∃ t : Finset ι, (t.card : ℝ) ≤ 1 / ε ^ 2 ∧
      ∃ z ∈ Submodule.span ℝ (v '' (t : Set ι)), ‖y - z‖ ≤ 1 ∧
        ∀ i, |inner ℝ (v i) (y - z)| ≤ ε := by
  have hp := pow_pos hε 2
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
  have he : ‖y‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
  obtain ⟨t, z, hz, hb, ht⟩ := budget v hv ε hε n y (he.trans ((div_lt_iff₀ hp).mp hn).le)
  refine ⟨t, (le_div_iff₀ hp).mpr ?_, z, hz, ?_, ht⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hb.trans he)
  · exact (le_of_sq_le_sq ((le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) hp.le)).trans hb) (norm_nonneg _)).trans hy

end SparseTests

/-! A large weighted second moment forces a large bucket with substantial incidence.
The selected labels may have any total weight at most one. -/
namespace WeakBucket
open Finset

variable {K I : Type*} [Fintype K] {A B D η t : ℝ}

/-- The large-bucket energy is charged only when a coefficient is nonzero. -/
theorem row (a Y : K → ℝ) (ha : ∀ k, 0 ≤ a k) (hY : ∀ k, 0 ≤ Y k)
    (hA : ∑ k, a k ≤ A) (hD : ∑ k, a k ^ 2 ≤ D)
    (ht : 0 ≤ t) (hcut : A * t ≤ √η / 2) (he : 0 ≤ η) :
    (∑ k, a k * Y k) ^ 2 ≤ η / 2 +
      2 * D * ∑ k with t ≤ Y k, if a k ≠ 0 then Y k ^ 2 else 0 := by
  let S := univ.filter fun k => t ≤ Y k ∧ a k ≠ 0
  let T := univ.filter fun k => ¬ (t ≤ Y k ∧ a k ≠ 0)
  have hs : (∑ k ∈ S, a k * Y k) ^ 2 ≤
      D * ∑ k with t ≤ Y k, if a k ≠ 0 then Y k ^ 2 else 0 := by
    refine (sum_mul_sq_le_sq_mul_sq S a Y).trans ?_
    have hc : ∑ k ∈ S, a k ^ 2 ≤ D :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hD
    have hy : (∑ k ∈ S, Y k ^ 2) =
        ∑ k with t ≤ Y k, if a k ≠ 0 then Y k ^ 2 else 0 := by
      simp only [S, sum_filter, ite_and]
    rw [← hy]
    exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _)
  have hl : (∑ k ∈ T, a k * Y k) ≤ √η / 2 := by
    refine le_trans ?_ hcut
    calc
      _ ≤ ∑ k ∈ T, a k * t := by
        refine sum_le_sum fun k hk => ?_
        by_cases hz : a k = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left
          (lt_of_not_ge fun h => (mem_filter.mp hk).2 ⟨h, hz⟩).le (ha k)
      _ ≤ A * t := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun k _ _ => ha k)).trans hA) ht
  have hl2 := pow_le_pow_left₀ (sum_nonneg (s := T) fun k _ => mul_nonneg (ha k) (hY k)) hl 2
  have hid : (∑ k, a k * Y k) = (∑ k ∈ S, a k * Y k) + ∑ k ∈ T, a k * Y k :=
    (sum_filter_add_sum_filter_not univ _ _).symm
  rw [hid]
  nlinarith only [hs, hl2, Real.sq_sqrt he,
    sq_nonneg ((∑ k ∈ S, a k * Y k) - ∑ k ∈ T, a k * Y k)]

variable (s : Finset I) (w : I → ℝ) (a : I → K → ℝ) (Y : K → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (ha : ∀ i ∈ s, ∀ k, 0 ≤ a i k) (hY : ∀ k, 0 ≤ Y k)
    (hA : ∀ i ∈ s, ∑ k, a i k ≤ A) (hD : ∀ i ∈ s, ∑ k, a i k ^ 2 ≤ D)
    (hB : ∑ k, Y k ^ 2 ≤ B)
    (he : 0 < η) (hm : η ≤ ∑ i ∈ s, w i * (∑ k, a i k * Y k) ^ 2)
include hw hw1 ha hY hA hD hB he hm

theorem extract_at (ht : 0 ≤ t) (hcut : A * t ≤ √η / 2) :
    ∃ k, t ≤ Y k ∧ η / (4 * B * D) ≤ ∑ i ∈ s with a i k ≠ 0, w i := by
  let H := univ.filter fun k => t ≤ Y k
  let m (k : K) := ∑ i ∈ s with a i k ≠ 0, w i
  have hbase := hm.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (row (a i) Y (ha i hi) hY (hA i hi) (hD i hi) ht hcut he.le) (hw i hi))
  have swap : (∑ i ∈ s, w i * (2 * D * ∑ k ∈ H, if a i k ≠ 0 then Y k ^ 2 else 0)) =
      2 * D * ∑ k ∈ H, Y k ^ 2 * m k := by
    simp only [m, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> ac_rfl
  have low : η ≤ 4 * D * ∑ k ∈ H, Y k ^ 2 * m k := by
    simp only [mul_add, sum_add_distrib] at hbase
    rw [← sum_mul, swap] at hbase
    nlinarith only [hbase, mul_le_of_le_one_left (half_pos he).le hw1]
  have hn : H.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty, mul_zero] at low
    exact he.not_ge low
  obtain ⟨k, hk, hmax⟩ := exists_max_image H m hn
  have hm0 : 0 ≤ m k := sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  have hsn : s.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hm
    exact he.not_ge hm
  obtain ⟨i, hi⟩ := hsn
  have hd : 0 ≤ D := (sum_nonneg fun _ _ => sq_nonneg _).trans (hD i hi)
  have htop : (∑ j ∈ H, Y j ^ 2 * m j) ≤ B * m k := by
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (sq_nonneg _)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)).trans hB) hm0
  have hfin : η ≤ 4 * B * D * m k := by
    refine (low.trans (mul_le_mul_of_nonneg_left htop (mul_nonneg (by norm_num) hd))).trans_eq ?_
    ring
  have hden : 0 < 4 * B * D := pos_of_mul_pos_left (he.trans_le hfin) hm0
  exact ⟨k, (mem_filter.mp hk).2, (div_le_iff₀ hden).mpr (by rw [mul_comm]; exact hfin)⟩

/-- Find one column with large amplitude and substantial incidence among the selected rows. -/
theorem extract :
    ∃ k, √η / (2 * A) ≤ Y k ∧ η / (4 * B * D) ≤ ∑ i ∈ s with a i k ≠ 0, w i := by
  have hs : s.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hm
    exact he.not_ge hm
  obtain ⟨i, hi⟩ := hs
  have hA0 : 0 ≤ A := (sum_nonneg fun k _ => ha i hi k).trans (hA i hi)
  refine extract_at s w a Y hw hw1 ha hY hA hD hB he hm
    (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hA0)) ?_
  rcases hA0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  · rw [← div_div, mul_div_cancel₀ _ hpos.ne']

end WeakBucket

/-! Positive directional extraction from signed sums. The small terms are bounded
by the row mass times the direction threshold. -/
namespace DirectedBucket
open Finset

variable {K I : Type*} [Fintype K] {A B D η t : ℝ}

theorem row (a Y z : K → ℝ) (ha : ∀ k, 0 ≤ a k) (hY : ∀ k, 0 ≤ Y k)
    (hz : ∀ k, z k ≤ a k * Y k) (hA : ∑ k, a k ≤ A) (hD : ∑ k, a k ^ 2 ≤ D)
    (ht : 0 ≤ t) (hcut : A * t ≤ √η / 2) (he : 0 ≤ η) :
    (max 0 (∑ k, z k)) ^ 2 ≤ η / 2 +
      2 * D * ∑ k with t ≤ Y k, if a k * t ≤ z k ∧ 0 < a k then Y k ^ 2 else 0 := by
  let V (k : K) := if a k * t ≤ z k then Y k else max 0 (z k / a k)
  have hv (k : K) : 0 ≤ V k := by
    unfold V
    split
    · exact hY k
    · exact le_max_left _ _
  have hsum : max 0 (∑ k, z k) ≤ ∑ k, a k * V k := by
    refine max_le (sum_nonneg fun k _ => mul_nonneg (ha k) (hv k)) (sum_le_sum fun k _ => ?_)
    unfold V
    split
    · exact hz k
    · rcases (ha k).eq_or_lt with h0 | hp
      · simpa only [← h0, zero_mul] using hz k
      · rw [mul_comm]
        exact (div_le_iff₀ hp).mp (le_max_right _ _)
  refine (pow_le_pow_left₀ (le_max_left _ _) hsum 2).trans ?_
  have heq : (∑ k with t ≤ V k, if a k ≠ 0 then V k ^ 2 else 0) =
      ∑ k with t ≤ Y k, if a k * t ≤ z k ∧ 0 < a k then Y k ^ 2 else 0 := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : a k * t ≤ z k
    · have heq' : 0 < a k ↔ a k ≠ 0 := (ha k).lt_iff_ne.trans ne_comm
      simp [V, h, heq']
    · have hz' : V k = max 0 (z k / a k) := by simp [V, h]
      rw [hz']
      rcases (ha k).eq_or_lt with h0 | hp
      · simp [← h0]
      have hl : z k / a k < t := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact lt_of_not_ge h)
      rcases ht.eq_or_lt with ht0 | ht'
      · have hm : max 0 (z k / a k) = 0 := max_eq_left (hl.le.trans_eq ht0.symm)
        simp [h, hm]
      · have hn := not_le.mpr (max_lt ht' hl)
        simp [h, hn]
  rw [← heq]
  exact WeakBucket.row a V ha hv hA hD ht hcut he

variable (s : Finset I) (w : I → ℝ) (a z : I → K → ℝ) (Y : K → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (ha : ∀ i ∈ s, ∀ k, 0 ≤ a i k) (hY : ∀ k, 0 ≤ Y k)
    (hz : ∀ i ∈ s, ∀ k, z i k ≤ a i k * Y k)
    (hA : ∀ i ∈ s, ∑ k, a i k ≤ A) (hD : ∀ i ∈ s, ∑ k, a i k ^ 2 ≤ D)
    (hB : ∑ k, Y k ^ 2 ≤ B)
    (he : 0 < η) (hm : η ≤ ∑ i ∈ s, w i * (max 0 (∑ k, z i k)) ^ 2)
include hw hw1 ha hY hz hA hD hB he hm

theorem extract_at (ht : 0 ≤ t) (hcut : A * t ≤ √η / 2) :
    ∃ k, t ≤ Y k ∧ η / (4 * B * D) ≤
      ∑ i ∈ s with a i k * t ≤ z i k ∧ 0 < a i k, w i := by
  let H := univ.filter fun k => t ≤ Y k
  let m (k : K) := ∑ i ∈ s with a i k * t ≤ z i k ∧ 0 < a i k, w i
  have hbase := hm.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (row (a i) Y (z i) (ha i hi) hY (hz i hi) (hA i hi) (hD i hi) ht hcut he.le) (hw i hi))
  have swap : (∑ i ∈ s, w i * (2 * D * ∑ k ∈ H,
      if a i k * t ≤ z i k ∧ 0 < a i k then Y k ^ 2 else 0)) =
      2 * D * ∑ k ∈ H, Y k ^ 2 * m k := by
    simp only [m, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> ac_rfl
  have low : η ≤ 4 * D * ∑ k ∈ H, Y k ^ 2 * m k := by
    simp only [mul_add, sum_add_distrib] at hbase
    rw [← sum_mul, swap] at hbase
    nlinarith only [hbase, mul_le_of_le_one_left (half_pos he).le hw1]
  have hn : H.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty, mul_zero] at low
    exact he.not_ge low
  obtain ⟨k, hk, hmax⟩ := exists_max_image H m hn
  have hm0 : 0 ≤ m k := sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  have hsn : s.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hm
    exact he.not_ge hm
  obtain ⟨i, hi⟩ := hsn
  have hd : 0 ≤ D := (sum_nonneg fun _ _ => sq_nonneg _).trans (hD i hi)
  have htop : (∑ j ∈ H, Y j ^ 2 * m j) ≤ B * m k := by
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (sq_nonneg _)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)).trans hB) hm0
  have hfin : η ≤ 4 * B * D * m k := by
    refine (low.trans (mul_le_mul_of_nonneg_left htop (mul_nonneg (by norm_num) hd))).trans_eq ?_
    ring
  have hden : 0 < 4 * B * D := pos_of_mul_pos_left (he.trans_le hfin) hm0
  exact ⟨k, (mem_filter.mp hk).2, (div_le_iff₀ hden).mpr (by rw [mul_comm]; exact hfin)⟩


/-- Find a large column witnessed by sufficiently positive signed entries, counting only positive coefficients. -/
theorem extract :
    ∃ k, √η / (2 * A) ≤ Y k ∧ η / (4 * B * D) ≤
      ∑ i ∈ s with a i k * (√η / (2 * A)) ≤ z i k ∧ 0 < a i k, w i := by
  have hs : s.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hm
    exact he.not_ge hm
  obtain ⟨i, hi⟩ := hs
  have hA0 : 0 ≤ A := (sum_nonneg fun k _ => ha i hi k).trans (hA i hi)
  have ht : 0 ≤ √η / (2 * A) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hcut : A * (√η / (2 * A)) ≤ √η / 2 := by
    rcases hA0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    · rw [← div_div, mul_div_cancel₀ _ hpos.ne']
  exact extract_at s w a z Y hw hw1 ha hY hz hA hD hB he hm ht hcut

end DirectedBucket

/-! Weighted mass outside a reciprocal price threshold. -/
namespace WeakMass
open Finset

variable {I : Type*} (s : Finset I) (a b d x : I → ℝ) {t A B : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hd : ∀ i ∈ s, d i ≤ a i + b i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ht : 0 < t) (hA : ∑ i ∈ s, x i * a i ≤ A)
    (hB : ∑ i ∈ s, b i ^ 2 ≤ B ^ 2) (hB0 : 0 ≤ B)

include ha hb hd hx ht hA hB hB0

theorem weighted (w : I → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwW : ∀ i ∈ s, w i ≤ W) :
    ∑ i ∈ s, w i * d i ≤ (∑ i ∈ s with x i * t < 1, w i * d i) +
      W * t * A + B * Real.sqrt (∑ i ∈ s, w i ^ 2) := by
  have hwt := mul_nonneg hW ht.le
  have hcs : ∑ i ∈ s, b i * w i ≤ B * Real.sqrt (∑ i ∈ s, w i ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt s b w).trans ?_
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hB).trans_eq
      (Real.sqrt_sq hB0)) (Real.sqrt_nonneg _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hwt)) hcs)
  rw [sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  split
  · exact (le_add_of_nonneg_right (mul_nonneg hwt (mul_nonneg (hx i hi) (ha i hi)))).trans
      (le_add_of_nonneg_right (mul_nonneg (hb i hi) (hw i hi)))
  · rename_i h
    rw [zero_add, mul_comm (b i)]
    refine (mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)).trans ?_
    rw [mul_add, ← mul_assoc (W * t)]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (ha i hi)) le_rfl
    rw [mul_assoc, mul_comm t]
    exact (hwW i hi).trans (le_mul_of_one_le_right hW (le_of_not_gt h))

theorem dispersion {W : ℝ} (hW : 0 ≤ W)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hdW : ∀ i ∈ s, d i ≤ W) :
    ∑ i ∈ s, d i ^ 2 ≤ (∑ i ∈ s with x i * t < 1, d i ^ 2) +
      W * t * A + B * Real.sqrt (∑ i ∈ s, d i ^ 2) := by
  simpa only [pow_two] using weighted s a b d x ha hb hd hx ht hA hB hB0 d hW hd0 hdW

/-- Absorb the mixed error to recover total energy from the retained rows and two budgets. -/
theorem dispersion_absorbed {W : ℝ} (hW : 0 ≤ W)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hdW : ∀ i ∈ s, d i ≤ W) :
    ∑ i ∈ s, d i ^ 2 ≤ 2 * ((∑ i ∈ s with x i * t < 1, d i ^ 2) + W * t * A) + B ^ 2 := by
  have hh := sq_nonneg (B - Real.sqrt (∑ i ∈ s, d i ^ 2))
  rw [sub_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hh
  linarith only [hh, dispersion s a b d x ha hb hd hx ht hA hB hB0 hW hd0 hdW]

end WeakMass

/-! A single mass budget controls the whole low-score tail. -/
namespace WeakTail
open Finset

variable {I : Type*} (S : Finset I) (w y x : I → ℝ) (A : ℝ)
    (hy : ∀ i ∈ S, 0 ≤ y i) (hA : (∑ i ∈ S, y i) ≤ A)

include hy hA

theorem bound (t : ℝ) (ht : 0 ≤ t) (hs : ∀ i ∈ S, w i * x i ≤ t) :
    (∑ i ∈ S, w i * y i * x i) ≤ A * t := by
  calc
    _ ≤ ∑ i ∈ S, y i * t := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm (w i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs i hi) (hy i hi)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hA ht

theorem max_bound (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i) (hne : S.Nonempty) :
    (∑ i ∈ S, w i * y i * x i) ≤ A * S.sup' hne (fun i => w i * x i) := by
  have hs (i : I) (hi : i ∈ S) : w i * x i ≤ S.sup' hne (fun j => w j * x j) :=
    le_sup' (fun j => w j * x j) hi
  obtain ⟨i, hi⟩ := hne
  exact bound S w y x A hy hA _ ((mul_nonneg (hw i hi) (hx i hi)).trans (hs i hi)) hs

theorem bad_le (t : ℝ) (ht : 0 ≤ t) :
    (∑ i ∈ S with w i * x i ≤ t, w i * y i * x i) ≤ A * t := by
  refine bound _ w y x A (fun i hi => hy i (mem_filter.mp hi).1) ?_ t ht
    (fun _ hi => (mem_filter.mp hi).2)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hy i hi)).trans hA

/-- A threshold chosen from the total mass budget retains at least half the response. -/
theorem good_half (t : ℝ) (ht : 0 ≤ t)
    (h : 2 * A * t ≤ ∑ i ∈ S, w i * y i * x i) :
    (∑ i ∈ S, w i * y i * x i) / 2 ≤ ∑ i ∈ S with t < w i * x i, w i * y i * x i := by
  have he := sum_filter_add_sum_filter_not S (fun i => w i * x i ≤ t)
    (fun i => w i * y i * x i)
  simp only [not_le] at he
  linarith only [h, he, bad_le S w y x A hy hA t ht]

end WeakTail

end GoldbachCircleToolkit.WeakTestSelection
