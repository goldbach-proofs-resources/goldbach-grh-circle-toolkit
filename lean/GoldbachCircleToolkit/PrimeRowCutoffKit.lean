/-
Copyright (c) 2026 TBBnozomi. All rights reserved.

The count in card_omitted_le adapts the prime product argument of
logtrusoul's abl_primeFactors_card_le_log from goldbach-proofs PR #9882,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90, Part008.lean.
That file has no separate copyright notice. The other lemmas and the
example were developed here for finite rows with varying cutoffs.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Moving upper endpoints and omitted prime divisors

* `norm_coprime_sub_le` bounds the change on imposing coprimality.
* `moving_rows_le` reduces row-dependent endpoints to fixed endpoints
  and a sparse set of pairs.
* `moving_coprime_primes_le` combines these operations. The deletion cost
  occurs once per row, independent of the number of grid points.
-/

namespace GoldbachCircleToolkit.PrimeRowCutoff
open Finset
noncomputable section

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- Count only prime divisors lying in the specified set. A large lower
bound on the primes reduces the loss from imposing coprimality. -/
theorem card_omitted_le {b L : ℕ} (hb : 0 < b) (hL : 1 < L)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ L ≤ p) :
    ((s.filter (fun p => ¬ p.Coprime b)).card : ℝ) ≤ Real.log b / Real.log L := by
  let t := s.filter (fun p => ¬ p.Coprime b)
  have ht : t ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    have hpr := (hs p hp).1
    exact Nat.mem_primeFactors.mpr
      ⟨hpr, not_not.mp (hpr.coprime_iff_not_dvd.not.mp hn), hb.ne'⟩
  have hpow : L ^ t.card ≤ b := calc
    L ^ t.card = ∏ _p ∈ t, L := (prod_const _).symm
    _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => (hs p (mem_filter.mp hp).1).2
    _ ≤ b := Nat.le_of_dvd hb ((prod_dvd_prod_of_subset t _ id ht).trans
      (Nat.prod_primeFactors_dvd b))
  have hl : (1 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ (Real.log_pos hl)]
  have he : (L : ℝ) ^ t.card ≤ b := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) he

/-- A bound on the norm of the difference, valid for any finite prime set
and any coefficients in a seminormed additive commutative group. -/
theorem norm_coprime_sub_le {b L : ℕ} (hb : 0 < b) (hL : 1 < L)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ L ≤ p)
    (f : ℕ → E) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p ∈ s, ‖f p‖ ≤ C) :
    ‖(∑ p ∈ s.filter (fun p => p.Coprime b), f p) - ∑ p ∈ s, f p‖ ≤
      Real.log b / Real.log L * C := by
  let t := s.filter (fun p => ¬ p.Coprime b)
  have he : (∑ p ∈ s.filter (fun p => p.Coprime b), f p) - ∑ p ∈ s, f p =
      -(∑ p ∈ t, f p) := by
    rw [← sum_filter_add_sum_filter_not s (fun p => p.Coprime b) f, sub_add_cancel_left]
  rw [he, norm_neg]
  calc
    _ ≤ ∑ _p ∈ t, C := (norm_sum_le _ _).trans
      (sum_le_sum fun p hp => hf p (mem_filter.mp hp).1)
    _ = t.card * C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_omitted_le hb hL s hs) hC

/-- The terms included in one row between two integer endpoints. -/
def row (P : ℕ → Prop) [DecidablePred P] (Y Z : ℕ) (f : ℕ → E) : E :=
  ∑ n ∈ (Ioc Y Z).filter P, f n

/-- Rounding to a multiple of the step relative to the left endpoint. -/
def roundDown (Y w X : ℕ) : ℕ := Y + w * ((X - Y) / w)

theorem roundDown_spec {Y w X : ℕ} (hw : 0 < w) (hx : Y ≤ X) :
    Y ≤ roundDown Y w X ∧ roundDown Y w X ≤ X ∧ X - roundDown Y w X ≤ w - 1 := by
  unfold roundDown
  have hdiv := Nat.div_add_mod (X - Y) w
  have := Nat.mod_lt (X - Y) hw
  omega

variable (P : ℕ → Prop) [DecidablePred P]

/-- Triangle inequality at a cut in a filtered interval. -/
theorem norm_row_cut {Y A Z : ℕ} (hy : Y ≤ A) (hz : A ≤ Z) (f : ℕ → E) :
    ‖row P Y Z f‖ ≤ ‖row P Y A f‖ + ∑ n ∈ (Ioc A Z).filter P, ‖f n‖ := by
  have hd : Disjoint ((Ioc Y A).filter P) ((Ioc A Z).filter P) := by
    refine disjoint_left.mpr fun n hl hr => ?_
    exact (not_lt.mpr (mem_Ioc.mp (mem_filter.mp hl).1).2)
      (mem_Ioc.mp (mem_filter.mp hr).1).1
  unfold row
  rw [← Ioc_union_Ioc_eq_Ioc hy hz, filter_union, sum_union hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

/-- The grid estimate only needs rows whose upper endpoint reaches the
grid point. The row at the left endpoint has sum zero. -/
theorem grid_rows_le (s : Finset ι) (Y D w : ℕ) (X : ι → ℕ) (f : ι → ℕ → E)
    (hx : ∀ i ∈ s, Y ≤ X i ∧ X i ≤ Y + D) {B : ℝ}
    (fixed : ∀ j ∈ Icc 1 (D / w),
      ∑ i ∈ s.filter (fun i => Y + w * j ≤ X i), ‖row P Y (Y + w * j) (f i)‖ ≤ B) :
    ∑ i ∈ s, ‖row P Y (roundDown Y w (X i)) (f i)‖ ≤ (D / w : ℕ) * B := by
  let g (i : ι) (j : ℕ) : ℝ :=
    if Y + w * j ≤ X i then ‖row P Y (Y + w * j) (f i)‖ else 0
  have hg (i : ι) (j : ℕ) : 0 ≤ g i j := by unfold g; split <;> simp
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ Icc 1 (D / w), g i j := by
      refine sum_le_sum fun i hi => ?_
      let j := (X i - Y) / w
      by_cases hj : j = 0
      · have hz : roundDown Y w (X i) = Y := by
          change Y + w * j = _
          simp [hj]
        rw [hz, row, Ioc_self, filter_empty, sum_empty, norm_zero]
        exact sum_nonneg (fun a _ => hg i a)
      have hj' : j ∈ Icc 1 (D / w) :=
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj, Nat.div_le_div_right
          (by have := hx i hi; omega)⟩
      have hreach : Y + w * j ≤ X i := by
        have hd : w * j ≤ X i - Y := Nat.mul_div_le _ _
        have := (hx i hi).1
        omega
      refine le_trans ?_ (single_le_sum (f := g i) (fun a _ => hg i a) hj')
      unfold g
      rw [ite_eq_left hreach]
      exact le_rfl
    _ = ∑ j ∈ Icc 1 (D / w), ∑ i ∈ s, g i j := sum_comm
    _ ≤ ∑ _j ∈ Icc 1 (D / w), B := by
      refine sum_le_sum fun j hj => ?_
      simpa only [sum_filter, g] using fixed j hj
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- A bound on the mass of any sparse set of pairs suffices to control
the total error from rounding down all upper endpoints. -/
theorem trailing_rows_le (s : Finset ι) (Y D w : ℕ) (X : ι → ℕ) (f : ι → ℕ → E)
    (hw : 0 < w) (hx : ∀ i ∈ s, Y ≤ X i ∧ X i ≤ Y + D) {R : ℝ}
    (sparse : ∀ t : Finset (ι × ℕ), t ⊆ s ×ˢ ((Ioc Y (Y + D)).filter P) →
      t.card ≤ s.card * (w - 1) → ∑ z ∈ t, ‖f z.1 z.2‖ ≤ R) :
    (∑ i ∈ s, ∑ n ∈ (Ioc (roundDown Y w (X i)) (X i)).filter P, ‖f i n‖) ≤ R := by
  classical
  let t (i : ι) := ({i} : Finset ι) ×ˢ (Ioc (roundDown Y w (X i)) (X i)).filter P
  have hd : (↑s : Set ι).PairwiseDisjoint t := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => hij ?_
    exact (mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1)
  have hsub : s.biUnion t ⊆ s ×ˢ ((Ioc Y (Y + D)).filter P) := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
    obtain ⟨he, hp⟩ := mem_product.mp hz
    obtain ⟨hl, hr⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hl
    exact mem_product.mpr ⟨(mem_singleton.mp he).symm ▸ hi, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(roundDown_spec hw (hx i hi).1).1.trans_lt ha,
        hb.trans (hx i hi).2⟩,hr⟩⟩
  have hc : (s.biUnion t).card ≤ s.card * (w - 1) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ s, (w - 1) := by
        apply sum_le_sum
        intro i hi
        unfold t
        rw [card_product, card_singleton, one_mul]
        exact (card_filter_le _ _).trans (by
          rw [Nat.card_Ioc]
          exact (roundDown_spec hw (hx i hi).1).2.2)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h := sparse _ hsub hc
  rw [sum_biUnion hd] at h
  simpa only [t, sum_product, sum_singleton] using h

/-- Pass from fixed endpoints to independently varying upper endpoints.
A grid of step `w` costs at most `D / w` fixed bounds. At most `w - 1`
entries per row remain. The weights can be included in `f`. -/
theorem moving_rows_le (s : Finset ι) (Y D w : ℕ) (X : ι → ℕ) (f : ι → ℕ → E)
    (hw : 0 < w) (hx : ∀ i ∈ s, Y ≤ X i ∧ X i ≤ Y + D) {B R : ℝ}
    (fixed : ∀ j ∈ Icc 1 (D / w),
      ∑ i ∈ s.filter (fun i => Y + w * j ≤ X i), ‖row P Y (Y + w * j) (f i)‖ ≤ B)
    (sparse : ∀ t : Finset (ι × ℕ), t ⊆ s ×ˢ ((Ioc Y (Y + D)).filter P) →
      t.card ≤ s.card * (w - 1) → ∑ z ∈ t, ‖f z.1 z.2‖ ≤ R) :
    ∑ i ∈ s, ‖row P Y (X i) (f i)‖ ≤ (D / w : ℕ) * B + R := by
  refine le_trans ?_ (add_le_add (grid_rows_le P s Y D w X f hx fixed)
    (trailing_rows_le P s Y D w X f hw hx sparse))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha, hb, _⟩ := roundDown_spec hw (hx i hi).1
  exact norm_row_cut P ha hb (f i)

/-- Apply the moving endpoint bound to primes before deleting the divisors
of `b i`. The fixed estimates involve no coprimality restriction. -/
theorem moving_coprime_primes_le (s : Finset ι) (Y D w : ℕ) (X b : ι → ℕ)
    (f : ι → ℕ → E) (C : ι → ℝ) (hw : 0 < w)
    (hx : ∀ i ∈ s, Y ≤ X i ∧ X i ≤ Y + D)
    (hb : ∀ i ∈ s, 0 < b i) (hc : ∀ i ∈ s, 0 ≤ C i)
    (hf : ∀ i ∈ s, ∀ p ∈ (Ioc Y (X i)).filter Nat.Prime, ‖f i p‖ ≤ C i)
    {B R : ℝ}
    (fixed : ∀ j ∈ Icc 1 (D / w),
      ∑ i ∈ s.filter (fun i => Y + w * j ≤ X i),
        ‖row Nat.Prime Y (Y + w * j) (f i)‖ ≤ B)
    (sparse : ∀ t : Finset (ι × ℕ), t ⊆ s ×ˢ ((Ioc Y (Y + D)).filter Nat.Prime) →
      t.card ≤ s.card * (w - 1) → ∑ z ∈ t, ‖f z.1 z.2‖ ≤ R) :
    ∑ i ∈ s, ‖∑ p ∈ ((Ioc Y (X i)).filter Nat.Prime).filter
          (fun p => p.Coprime (b i)), f i p‖ ≤
      (D / w : ℕ) * B + R +
        ∑ i ∈ s, Real.log (b i) / Real.log (↑(max 2 (Y + 1) : ℕ) : ℝ) * C i := by
  refine le_trans ?_ (add_le_add (moving_rows_le Nat.Prime s Y D w X f hw hx fixed sparse) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp (p : ℕ) (h : p ∈ (Ioc Y (X i)).filter Nat.Prime) :
      p.Prime ∧ max 2 (Y + 1) ≤ p := by
    obtain ⟨hp, pr⟩ := mem_filter.mp h
    exact ⟨pr, max_le pr.two_le (mem_Ioc.mp hp).1⟩
  have ha := norm_coprime_sub_le (hb i hi) (by omega : 1 < max 2 (Y + 1)) _ hp
    (f i) (hc i hi) (hf i hi)
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ha)

end
end GoldbachCircleToolkit.PrimeRowCutoff
