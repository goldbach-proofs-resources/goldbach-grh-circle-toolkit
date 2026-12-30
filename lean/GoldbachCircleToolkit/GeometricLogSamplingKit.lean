/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from JHFYZ's public WK02 sampling argument in goldbach-proofs,
PR #16118, commit d45ad830d6f08a31438bc97e73652f840896368d.
Only the finite window comparison is adapted. The two sets, scale ratio and
grid are arbitrary here, and each complete cell has exact mass log q.
-/
import Mathlib

/-!
# Sampling sets on a geometric grid

Suppose membership in A at x forces membership in B from x through q * x
within a positive half-open window. A grid of ratio q converts the logarithmic
mass of A to a count in B, and the count in A to a lower bound on the mass of B.
Both estimates lose at most the last cell. The upper bound needs only coverage,
whereas the lower bound needs only separation.

Use `geometric_compare` with a finite geometric progression, or the two one-sided
bounds separately for other grids. The sets may be superlevel sets at different
thresholds. Neither a global monotonicity assumption nor a zeta hypothesis is needed.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace GoldbachCircleToolkit.GeometricLogSampling

/-- The integral of dt/t over the part of A in [l,u). -/
def logMass (l u : ℝ) (A : Set ℝ) : ℝ :=
  ∫ t in Set.Ico l u ∩ A, 1 / t

/-- Sample points in the window that belong to A. -/
def hits (s : Finset ℝ) (l u : ℝ) (A : Set ℝ) : Finset ℝ :=
  s.filter fun x => x ∈ Set.Ico l u ∩ A

/-- Moving to the right by at most a factor q carries A into B inside the window. -/
def Persists (q l u : ℝ) (A B : Set ℝ) : Prop :=
  ∀ x ∈ Set.Ico l u ∩ A, ∀ y ∈ Set.Ico l u, x ≤ y → y ≤ q * x → y ∈ B

/-- The finite set of values b * q^j for natural indices j < n. -/
def grid (b q : ℝ) (n : ℕ) : Finset ℝ :=
  (range n).image fun j => b * q ^ j

variable {q l u b : ℝ} {s : Finset ℝ} {A B : Set ℝ} {n : ℕ}

private def weight (S : Set ℝ) : ℝ → ℝ :=
  S.indicator fun t => 1 / t

private lemma weight_integrable (hl : 0 < l) (hu : MeasurableSet A)
    (hs : A ⊆ Set.Ico l u) : Integrable (weight A) := by
  have h : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc l u) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id ?_)
    exact fun _ ht => (hl.trans_le ht.1).ne'
  exact (integrable_indicator_iff hu).mpr (h.mono_set (hs.trans Set.Ico_subset_Icc_self))

private lemma weight_nonneg (hl : 0 < l) (hs : A ⊆ Set.Ico l u) (t : ℝ) :
    0 ≤ weight A t := by
  exact Set.indicator_nonneg (fun _ h => one_div_nonneg.mpr (hl.trans_le (hs h).1).le) t

private lemma cell_mass (hq : 1 < q) (hb : 0 < b) :
    (∫ t, weight (Set.Ico b (q * b)) t) = Real.log q := by
  have he : b ≤ q * b := le_mul_of_one_le_left hb.le hq.le
  rw [weight, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le he, integral_one_div_of_pos hb (hb.trans_le he),
    mul_div_cancel_right₀ _ hb.ne']

/-- A right endpoint in (x,q*x] for each x below the final cell suffices
to bound logarithmic mass by a sample count. No spacing is required. -/
theorem logMass_le_hits (hl : 0 < l) (hlu : l ≤ u) (hq : 1 < q)
    (hA : MeasurableSet A) (hp : Persists q l u A B)
    (hcover : ∀ x ∈ Set.Ico l u, q * x < u → ∃ y ∈ s, x < y ∧ y ≤ q * x) :
    logMass l u A ≤ ((hits s l u B).card + 1 : ℝ) * Real.log q := by
  let S := hits s l u B
  let f (y : ℝ) := weight (Set.Ico (y / q) y)
  have hq0 := zero_lt_one.trans hq
  have hu := hl.trans_le hlu
  have pos (y) (hy : y ∈ S) : 0 < y := hl.trans_le (mem_filter.mp hy).2.1.1
  have nn (y) (hy : 0 < y) (t) : 0 ≤ f y t :=
    weight_nonneg (div_pos hy hq0) (Set.Subset.refl _) t
  have int (y) (hy : 0 < y) : Integrable (f y) :=
    weight_integrable (div_pos hy hq0) measurableSet_Ico (Set.Subset.refl _)
  have mass (y) (hy : 0 < y) : (∫ t, f y t) = Real.log q := by
    simpa only [mul_div_cancel₀ _ hq0.ne'] using cell_mass hq (div_pos hy hq0)
  have hint : ∀ y ∈ S, Integrable (f y) := fun y hy => int y (pos y hy)
  have point (t : ℝ) :
      weight (Set.Ico l u ∩ A) t ≤ (∑ y ∈ S, f y t) + f u t := by
    have hnn : ∀ y ∈ S, 0 ≤ f y t := fun y hy => nn y (pos y hy) t
    by_cases ht : t ∈ Set.Ico l u ∩ A
    · rw [weight, Set.indicator_of_mem ht]
      by_cases htu : q*t < u
      · obtain ⟨y,hy,hty,hyq⟩ := hcover t ht.1 htu
        have hwin : y ∈ Set.Ico l u := ⟨ht.1.1.trans hty.le, hyq.trans_lt htu⟩
        have hhit : y ∈ S := mem_filter.mpr ⟨hy,hwin,hp t ht y hwin hty.le hyq⟩
        have hmem : t ∈ Set.Ico (y / q) y :=
          ⟨(div_le_iff₀ hq0).mpr (by rwa [mul_comm]), hty⟩
        exact le_trans (le_of_eq (Set.indicator_of_mem hmem (fun x => 1 / x)).symm)
          ((single_le_sum hnn hhit).trans (le_add_of_nonneg_right (nn u hu t)))
      · have hmem : t ∈ Set.Ico (u / q) u :=
          ⟨(div_le_iff₀ hq0).mpr (by rw [mul_comm]; exact le_of_not_gt htu), ht.1.2⟩
        exact le_trans (le_of_eq (Set.indicator_of_mem hmem (fun x => 1 / x)).symm)
          (le_add_of_nonneg_left (sum_nonneg hnn))
    · rw [weight, Set.indicator_of_notMem ht]
      exact add_nonneg (sum_nonneg hnn) (nn u hu t)
  have hi := weight_integrable (u := u) hl (measurableSet_Ico.inter hA) Set.inter_subset_left
  calc
    logMass l u A = ∫ t, weight (Set.Ico l u ∩ A) t :=
      (integral_indicator (measurableSet_Ico.inter hA)).symm
    _ ≤ ∫ t, (∑ y ∈ S, f y t) + f u t :=
      integral_mono hi ((integrable_finsetSum S hint).add (int u hu)) point
    _ = (∑ _y ∈ S, Real.log q) + Real.log q := by
      rw [integral_add (integrable_finsetSum S hint) (int u hu), integral_finsetSum S hint,
        mass u hu, sum_congr rfl (fun y hy => mass y (pos y hy))]
    _ = _ := by simp [S, add_mul]

/-- A q-separated set of sample points gives a lower bound on mass. The
possibly truncated last cell is the only one that can be lost. -/
theorem hits_le_logMass (hl : 0 < l) (hq : 1 < q) (hB : MeasurableSet B)
    (hp : Persists q l u A B)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x < y → q * x ≤ y) :
    ((hits s l u A).card - 1 : ℝ) * Real.log q ≤ logMass l u B := by
  let H := hits s l u A
  let S := H.filter fun x => q * x ≤ u
  let T := H.filter fun x => ¬ q * x ≤ u
  have short (x) (hx : x ∈ T) : x ∈ s ∧ x < u ∧ u < q * x := by
    obtain ⟨hh,hu⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp hh).1, (mem_filter.mp hh).2.1.2, lt_of_not_ge hu⟩
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hsx,hxu,hux⟩ := short x hx
    obtain ⟨hsy,hyu,huy⟩ := short y hy
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hyu.not_ge (hux.le.trans (hsep x hsx y hsy h)))
    · exact h
    · exact False.elim (hxu.not_ge (huy.le.trans (hsep y hsy x hsx h)))
  have hc : (H.card : ℝ) - 1 ≤ S.card := by
    have he : S.card + T.card = H.card := card_filter_add_card_filter_not (s := H) (fun x => q * x ≤ u)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show H.card ≤ S.card + 1 by omega)
  have info (x) (hx : x ∈ S) : x ∈ s ∧ x ∈ Set.Ico l u ∩ A ∧ q * x ≤ u := by
    obtain ⟨hm,hu⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, hu⟩
  let f (x : ℝ) := weight (Set.Ico x (q * x))
  have pos (x) (hx : x ∈ S) : 0 < x := hl.trans_le (info x hx).2.1.1.1
  have hint : ∀ x ∈ S, Integrable (f x) := fun x hx =>
    weight_integrable (pos x hx) measurableSet_Ico (Set.Subset.refl _)
  have point (t : ℝ) : (∑ x ∈ S, f x t) ≤ weight (Set.Ico l u ∩ B) t := by
    by_cases h : ∃ x ∈ S, t ∈ Set.Ico x (q*x)
    · obtain ⟨x,hx,hxt,htx⟩ := h
      obtain ⟨hsx,ha,hu⟩ := info x hx
      have other (y) (hy : y ∈ S) (hne : y ≠ x) : f y t = 0 := by
        apply Set.indicator_of_notMem
        intro hm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hm.2.not_ge ((hsep y (info y hy).1 x hsx hlt).trans hxt)
        · exact htx.not_ge ((hsep x hsx y (info y hy).1 hgt).trans hm.1)
      have hwin : t ∈ Set.Ico l u := ⟨ha.1.1.trans hxt, htx.trans_le hu⟩
      have htB : t ∈ Set.Ico l u ∩ B := ⟨hwin,hp x ha t hwin hxt htx.le⟩
      have hcell : t ∈ Set.Ico x (q*x) := ⟨hxt,htx⟩
      rw [sum_eq_single_of_mem x hx other]
      simp only [f, weight, Set.indicator_of_mem hcell, Set.indicator_of_mem htB, le_refl]
    · have hz : (∑ x ∈ S, f x t) = 0 :=
        sum_eq_zero fun x hx => Set.indicator_of_notMem (fun hm => h ⟨x,hx,hm⟩) _
      rw [hz]
      exact weight_nonneg hl Set.inter_subset_left t
  have hi := weight_integrable (u := u) hl (measurableSet_Ico.inter hB) Set.inter_subset_left
  calc
    _ ≤ (S.card : ℝ) * Real.log q :=
      mul_le_mul_of_nonneg_right hc (Real.log_nonneg hq.le)
    _ = ∑ _x ∈ S, Real.log q := by simp
    _ = ∑ x ∈ S, ∫ t, f x t := sum_congr rfl fun x hx => (cell_mass hq (pos x hx)).symm
    _ = ∫ t, ∑ x ∈ S, f x t := (integral_finsetSum S hint).symm
    _ ≤ ∫ t, weight (Set.Ico l u ∩ B) t :=
      integral_mono (integrable_finsetSum S hint) hi point
    _ = logMass l u B := integral_indicator (measurableSet_Ico.inter hB)

/-- Distinct geometric samples are separated by at least a factor q. -/
theorem grid_separated (hb : 0 < b) (hq : 1 < q) :
    ∀ x ∈ grid b q n, ∀ y ∈ grid b q n, x < y → q * x ≤ y := by
  intro x hx y hy h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hij : i < j :=
    (pow_right_strictMono₀ hq).lt_iff_lt.mp ((mul_lt_mul_iff_right₀ hb).mp h)
  calc
    _ = b * q ^ (i+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hij) hb.le

/-- Round strictly upwards, including when x already lies on the grid.
The open upper endpoint allows the progression to omit b * q^n. -/
theorem grid_covers (hb : 0 < b) (hq : 1 < q) (hbl : b ≤ l) (hu : u ≤ b * q ^ n) :
    ∀ x ∈ Set.Ico l u, q * x < u → ∃ y ∈ grid b q n, x < y ∧ y ≤ q * x := by
  intro x hx hxu
  have he : ∃ j : ℕ, x < b * q ^ j := ⟨n, hx.2.trans_le hu⟩
  let k := Nat.find he
  have hgt : x < b * q ^ k := Nat.find_spec he
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, mul_one] at hgt
    exact hgt.not_ge (hbl.trans hx.1)
  have hprev : b * q ^ (k-1) ≤ x := le_of_not_gt (Nat.find_min he (by change k-1 < k; omega))
  have hle : b * q ^ k ≤ q * x := by
    calc
      _ = q * (b * q ^ (k-1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprev (zero_le_one.trans hq.le)
  have hkn : k < n :=
    (pow_right_strictMono₀ hq).lt_iff_lt.mp
      ((mul_lt_mul_iff_right₀ hb).mp ((hle.trans_lt hxu).trans_le hu))
  exact ⟨_, mem_image.mpr ⟨k,mem_range.mpr hkn,rfl⟩,hgt,hle⟩

/-- Compare logarithmic mass and counts in a clipped geometric progression.
The final sample need not line up with u. Each bound pays at most one cell. -/
theorem geometric_compare (hb : 0 < b) (hq : 1 < q) (hbl : b ≤ l) (hlu : l ≤ u)
    (hu : u ≤ b * q ^ n) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hp : Persists q l u A B) :
    logMass l u A ≤ ((hits (grid b q n) l u B).card + 1 : ℝ) * Real.log q ∧
    ((hits (grid b q n) l u A).card - 1 : ℝ) * Real.log q ≤ logMass l u B :=
  ⟨logMass_le_hits (hb.trans_le hbl) hlu hq hA hp (grid_covers hb hq hbl hu),
    hits_le_logMass (hb.trans_le hbl) hq hB hp (grid_separated hb hq)⟩

end GoldbachCircleToolkit.GeometricLogSampling
