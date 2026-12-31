/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Finite families of simultaneous inequalities and the concavity of entropy
for finite nonnegative measures. Only Mathlib is needed.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteConcavity

/-- On a compact space of choices, suppose every convex combination of
two score vectors can be dominated by an attainable score vector.
If every strictly positive weighting admits a nonnegative total score,
one choice attains nonnegative scores in every coordinate. -/
theorem simultaneous_nonneg {ι Z : Type*} [Fintype ι] [TopologicalSpace Z]
    {K : Set Z} (hK : IsCompact K) (g : Z → ι → ℝ)
    (hg : ∀ i, ContinuousOn (fun z => g z i) K)
    (combine : ∀ r ∈ K, ∀ s ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ t ∈ K, ∀ i, a * g r i + b * g s i ≤ g t i)
    (test : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∃ t ∈ K, 0 ≤ ∑ i, w i * g t i) :
    ∃ t ∈ K, ∀ i, 0 ≤ g t i := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc (i : ι) : Continuous (fun t : K => g t.val i) :=
    continuousOn_iff_continuous_domRestrict.mp (hg i)
  let D : Set (ι → ℝ) := {v | ∃ t : K, ∀ i, v i ≤ g t i}
  have closed : IsClosed D := by
    let B : Set ((ι → ℝ) × K) := {p | ∀ i, p.1 i ≤ g p.2 i}
    have e : D = Prod.fst '' B := by
      ext v
      exact ⟨fun ⟨t, ht⟩ => ⟨(v, t), ht, rfl⟩, by
        rintro ⟨⟨v,t⟩, ht, rfl⟩
        exact ⟨t, ht⟩⟩
    rw [e]
    apply isClosedMap_fst_of_compactSpace
    unfold B
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).comp continuous_fst) ((hc i).comp continuous_snd)
  have convex : Convex ℝ D := by
    rintro x ⟨r, hr⟩ y ⟨s, hs⟩ a b ha hb h
    obtain ⟨t, ht, hle⟩ := combine r r.property s s.property a b ha hb h
    exact ⟨⟨t, ht⟩, fun i => (add_le_add (mul_le_mul_of_nonneg_left (hr i) ha)
      (mul_le_mul_of_nonneg_left (hs i) hb)).trans (hle i)⟩
  suffices h : (0 : ι → ℝ) ∈ D by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, t.property, ht⟩
  by_contra h
  obtain ⟨L, c, hL, hc0⟩ := geometric_hahn_banach_closed_point convex closed h
  rw [map_zero] at hc0
  let u : ι → ℝ := fun i => L (Pi.single i 1)
  let w : ι → ℝ := fun i => max (u i) 0
  let P : Set (ℝ × K) := {p | 0 ≤ ∑ i, (w i + p.1) * g p.2 i}
  have cp : IsClosed P := isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
    (continuous_const.add continuous_fst).mul ((hc i).comp continuous_snd))
  have limit : Set.Ici (0 : ℝ) ⊆ Prod.fst '' P := by
    rw [← closure_Ioi]
    apply closure_minimal _ (isClosedMap_fst_of_compactSpace P cp)
    intro ε hε
    obtain ⟨t, ht, ht'⟩ := test (fun i => w i + ε)
      (fun i => add_pos_of_nonneg_of_pos (le_max_right _ _) hε)
    exact ⟨(ε, ⟨t, ht⟩), ht', rfl⟩
  obtain ⟨⟨e, t⟩, ht, he⟩ := limit (Set.self_mem_Ici)
  change e = 0 at he
  subst e
  change 0 ≤ ∑ i, (w i + 0) * g t i at ht
  simp only [add_zero] at ht
  let v := fun i => if 0 ≤ u i then g t i else min (g t i) 0
  have hv : v ∈ D := ⟨t, fun i => by unfold v; split; exact le_rfl; exact min_le_left _ _⟩
  have expand : L v = ∑ i, u i * v i := by
    have idv : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L v = L (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg L idv.symm
      _ = _ := by simp [map_sum, u, mul_comm]
  refine (not_le.mpr ((hL v hv).trans hc0)) (ht.trans ?_)
  rw [expand]
  apply Finset.sum_le_sum
  intro i _
  unfold v w
  split
  · rename_i hi
    rw [max_eq_left hi]
  · rename_i hi
    rw [max_eq_right (le_of_not_ge hi), zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (min_le_right _ _)

/-- Shannon entropy of a finite measure multiplied by its total mass.
The zero measure has value zero, including on an empty index set. -/
noncomputable def massEntropy {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, Real.negMulLog (x i)) - Real.negMulLog (∑ i ∈ s, x i)

/-- Arbitrarily weighted mixtures of finite nonnegative measures.
The weights, like the measures, need no normalization. -/
theorem massEntropy_mixture {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : κ → ℝ) (x : κ → ι → ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (hx : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ x j i) :
    ∑ j ∈ t, w j * massEntropy s (x j) ≤
      massEntropy s (fun i => ∑ j ∈ t, w j * x j i) := by
  let m (v : ι → ℝ) := ∑ i ∈ s, v i
  let prob (v : ι → ℝ) (i : ι) := v i / m v
  have recover (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (i : ι) (hi : i ∈ s) :
      m v * prob v i = v i := by
    by_cases h : m v = 0
    · have hle : v i ≤ m v := Finset.single_le_sum hv hi
      rw [h, zero_mul, le_antisymm (hle.trans_eq h) (hv i hi)]
    exact mul_div_cancel₀ (v i) h
  have repr (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) :
      massEntropy s v = ∑ i ∈ s, m v * Real.negMulLog (prob v i) := by
    by_cases h : m v = 0
    · have he (i : ι) (hi : i ∈ s) : v i = 0 := by rw [← recover v hv i hi, h, zero_mul]
      change (∑ i ∈ s, Real.negMulLog (v i)) - Real.negMulLog (m v) = _
      rw [Finset.sum_eq_zero (fun i hi => by rw [he i hi]; simp), h]
      simp
    have total : ∑ i ∈ s, prob v i = 1 := by
      unfold prob
      rw [← Finset.sum_div]
      exact div_self h
    have split (i : ι) (hi : i ∈ s) : Real.negMulLog (v i) =
        prob v i * Real.negMulLog (m v) + m v * Real.negMulLog (prob v i) := by
      rw [← Real.negMulLog_mul, recover v hv i hi]
    unfold massEntropy
    rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
    exact add_sub_cancel_left _ _
  let y (i : ι) := ∑ j ∈ t, w j * x j i
  let c (j : κ) := w j * m (x j)
  have hy (i : ι) (hi : i ∈ s) : 0 ≤ y i :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hx j hj i hi)
  have hc (j : κ) (hj : j ∈ t) : 0 ≤ c j :=
    mul_nonneg (hw j hj) (Finset.sum_nonneg (hx j hj))
  have hm : ∑ j ∈ t, c j = m y := by
    unfold c m y
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have row (j : κ) (hj : j ∈ t) : w j * massEntropy s (x j) =
      ∑ i ∈ s, c j * Real.negMulLog (prob (x j) i) := by
    rw [repr _ (hx j hj), Finset.mul_sum]
    simp only [c, mul_assoc]
  rw [Finset.sum_congr rfl row, Finset.sum_comm, repr y hy]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (Finset.sum_nonneg hy : 0 ≤ m y).eq_or_lt with h | h
  · change 0 = m y at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hc).mp (hm.trans h.symm)
    rw [← h, zero_mul, Finset.sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul])]
  have hsum : ∑ j ∈ t, c j / m y = 1 := by rw [← Finset.sum_div, hm, div_self h.ne']
  have step := Real.concaveOn_negMulLog.le_map_sum
    (fun j hj => div_nonneg (hc j hj) h.le) hsum
    (fun j hj => show prob (x j) i ∈ Set.Ici (0 : ℝ) from
      div_nonneg (hx j hj i hi) (Finset.sum_nonneg (hx j hj)))
  have mix : ∑ j ∈ t, c j * prob (x j) i = y i := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold c
    rw [mul_assoc, recover _ (hx j hj) i hi]
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, mix] at step
  exact (div_le_iff₀' h).mp step

end GoldbachCircleToolkit.FiniteConcavity
