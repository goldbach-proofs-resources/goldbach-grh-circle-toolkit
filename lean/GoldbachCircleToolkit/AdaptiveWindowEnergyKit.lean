/- Copyright (c) 2026 hongwei-2026. Released under Apache-2.0. -/
import Mathlib

/-!
# Adaptive interval energy from fixed-endpoint and point energies

Each output may choose its own two hard endpoints. A mesh of step m
costs 8 floor(X/m) times the fixed-endpoint energy plus 8 (m-1) times the point
energy. Optimizing m gives 16 sqrt(X E Z), with no output-count or
endpoint-menu factor. The estimates hold in any seminormed additive
commutative group. Fiber profiles pay the input point energy only once.

The coarse-grid strategy is related to PrimeRowCutoffKit; this module
develops the squared-energy and optimized estimates independently.
It supplies an energy transfer, not a cancellation input.
-/

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.AdaptiveWindowEnergy

variable {ι V : Type*} [SeminormedAddCommGroup V]

def partialSum (f : ℕ → V) (Y : ℕ) : V := ∑ k ∈ Ioc 0 Y, f k

noncomputable def prefixEnergy (I : Finset ι) (f : ι → ℕ → V) (Y : ℕ) : ℝ :=
  ∑ i ∈ I, ‖partialSum (f i) Y‖^2

noncomputable def pointEnergy (I : Finset ι) (f : ι → ℕ → V) (X : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ k ∈ Ioc 0 X, ‖f i k‖^2

noncomputable def intervalEnergy (I : Finset ι) (f : ι → ℕ → V)
    (lo hi : ι → ℕ) : ℝ := ∑ i ∈ I, ‖∑ k ∈ Ioc (lo i) (hi i), f i k‖^2

theorem prefix_zero (f : ℕ → V) : partialSum f 0 = 0 := by simp [partialSum]

theorem prefix_split (f : ℕ → V) (a b : ℕ) (hab : a ≤ b) :
    partialSum f b = partialSum f a+∑ k ∈ Ioc a b, f k := by
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
    rw [disjoint_left]
    intro k hk hk'
    have := (mem_Ioc.mp hk).2
    have := (mem_Ioc.mp hk').1
    omega
  unfold partialSum
  rw [←Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,sum_union hd]

theorem interval_eq_prefix_sub (f : ℕ → V) (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Ioc a b, f k) = partialSum f b-partialSum f a := by
  rw [prefix_split f a b hab]
  abel

theorem norm_add_sq_le (u v : V) : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
  nlinarith only [sq_nonneg (‖u‖-‖v‖)]

theorem norm_sub_sq_le (u v : V) : ‖u-v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_sq_le u (-v)

theorem finite_sum_sq_le {α : Type*} (S : Finset α) (f : α → V) :
    ‖∑ x ∈ S, f x‖^2 ≤ (S.card : ℝ)*∑ x ∈ S, ‖f x‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => ‖f x‖))

def rounded (m Y : ℕ) : ℕ := m*(Y/m)

theorem rounded_spec (m Y : ℕ) (hm : 0 < m) :
    rounded m Y ≤ Y ∧ Y-rounded m Y ≤ m-1 := by
  have he := Nat.mod_add_div Y m
  have hr := Nat.mod_lt Y hm
  unfold rounded
  omega

theorem rounded_prefix_energy (I : Finset ι) (f : ι → ℕ → V)
    (X m : ℕ) (cut : ι → ℕ) (E : ℝ) (hcut : ∀ i ∈ I, cut i ≤ X)
    (hgrid : ∀ j ∈ Icc 1 (X/m), prefixEnergy I f (m*j) ≤ E) :
    (∑ i ∈ I, ‖partialSum (f i) (rounded m (cut i))‖^2) ≤ ((X/m : ℕ) : ℝ)*E := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ Icc 1 (X/m), ‖partialSum (f i) (m*j)‖^2 := by
      apply sum_le_sum
      intro i hi
      by_cases hz : cut i/m = 0
      · simp only [rounded,hz,mul_zero,prefix_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact sum_nonneg fun j _hj => sq_nonneg _
      · have hj : cut i/m ∈ Icc 1 (X/m) :=
          mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz,Nat.div_le_div_right (hcut i hi)⟩
        exact single_le_sum (fun j _hj => sq_nonneg (‖partialSum (f i) (m*j)‖)) hj
    _ = ∑ j ∈ Icc 1 (X/m), prefixEnergy I f (m*j) := by rw [sum_comm]; rfl
    _ ≤ ∑ _j ∈ Icc 1 (X/m), E := sum_le_sum hgrid
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

theorem trailing_energy (I : Finset ι) (f : ι → ℕ → V)
    (X m : ℕ) (cut : ι → ℕ) (hm : 0 < m) (hcut : ∀ i ∈ I, cut i ≤ X) :
    (∑ i ∈ I, ‖∑ k ∈ Ioc (rounded m (cut i)) (cut i), f i k‖^2) ≤
      ((m-1 : ℕ) : ℝ)*pointEnergy I f X := by
  unfold pointEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hlo,hlen⟩ := rounded_spec m (cut i) hm
  have hc : ((Ioc (rounded m (cut i)) (cut i)).card : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast hlen
  have hs : (Ioc (rounded m (cut i)) (cut i) : Finset ℕ) ⊆ Ioc 0 X := by
    intro k hk
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1,
      (mem_Ioc.mp hk).2.trans (hcut i hi)⟩
  exact (finite_sum_sq_le _ (f i)).trans (mul_le_mul hc
    (sum_le_sum_of_subset_of_nonneg hs (fun k _hk _hn => sq_nonneg _))
    (sum_nonneg fun k _hk => sq_nonneg _) (by positivity))

/-- A coarse-grid estimate and point energy control all moving upper endpoints. -/
theorem adaptive_prefix_energy (I : Finset ι) (f : ι → ℕ → V)
    (X m : ℕ) (cut : ι → ℕ) (E Z : ℝ) (hm : 0 < m)
    (hcut : ∀ i ∈ I, cut i ≤ X)
    (hgrid : ∀ j ∈ Icc 1 (X/m), prefixEnergy I f (m*j) ≤ E)
    (hpoint : pointEnergy I f X ≤ Z) :
    (∑ i ∈ I, ‖partialSum (f i) (cut i)‖^2) ≤
      2*((X/m : ℕ) : ℝ)*E+2*((m-1 : ℕ) : ℝ)*Z := by
  have hg := rounded_prefix_energy I f X m cut E hcut hgrid
  have ht := (trailing_energy I f X m cut hm hcut).trans
    (mul_le_mul_of_nonneg_left hpoint (by positivity))
  calc
    _ ≤ ∑ i ∈ I, (2*‖partialSum (f i) (rounded m (cut i))‖^2+
        2*‖∑ k ∈ Ioc (rounded m (cut i)) (cut i), f i k‖^2) := by
      apply sum_le_sum
      intro i _hi
      rw [prefix_split (f i) _ _ (rounded_spec m (cut i) hm).1]
      exact norm_add_sq_le _ _
    _ = 2*(∑ i ∈ I, ‖partialSum (f i) (rounded m (cut i))‖^2)+
        2*(∑ i ∈ I, ‖∑ k ∈ Ioc (rounded m (cut i)) (cut i), f i k‖^2) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := by linarith only [hg,ht]

/-- Both endpoints may vary independently with the output; there is no menu restriction. -/
theorem adaptive_interval_energy (I : Finset ι) (f : ι → ℕ → V)
    (X m : ℕ) (lo hi : ι → ℕ) (E Z : ℝ) (hm : 0 < m)
    (horder : ∀ i ∈ I, lo i ≤ hi i) (hhi : ∀ i ∈ I, hi i ≤ X)
    (hgrid : ∀ j ∈ Icc 1 (X/m), prefixEnergy I f (m*j) ≤ E)
    (hpoint : pointEnergy I f X ≤ Z) :
    intervalEnergy I f lo hi ≤ 8*((X/m : ℕ) : ℝ)*E+8*((m-1 : ℕ) : ℝ)*Z := by
  have hl := adaptive_prefix_energy I f X m lo E Z hm
    (fun i hiI => (horder i hiI).trans (hhi i hiI)) hgrid hpoint
  have hu := adaptive_prefix_energy I f X m hi E Z hm hhi hgrid hpoint
  unfold intervalEnergy
  calc
    _ ≤ ∑ i ∈ I, (2*‖partialSum (f i) (hi i)‖^2+2*‖partialSum (f i) (lo i)‖^2) := by
      apply sum_le_sum
      intro i hiI
      rw [interval_eq_prefix_sub (f i) _ _ (horder i hiI)]
      exact norm_sub_sq_le _ _
    _ = 2*(∑ i ∈ I, ‖partialSum (f i) (hi i)‖^2)+2*(∑ i ∈ I, ‖partialSum (f i) (lo i)‖^2) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := by linarith only [hl,hu]

/-- Optimizing the integral mesh gives a bound with no endpoint or output cardinality loss. -/
theorem optimized_interval_energy (I : Finset ι) (f : ι → ℕ → V)
    (X : ℕ) (lo hi : ι → ℕ) (E Z : ℝ) (hX : 0 < X) (hE : 0 < E) (hZ : 0 < Z)
    (horder : ∀ i ∈ I, lo i ≤ hi i) (hhi : ∀ i ∈ I, hi i ≤ X)
    (hprefix : ∀ Y : ℕ, Y ≤ X → prefixEnergy I f Y ≤ E)
    (hpoint : pointEnergy I f X ≤ Z) :
    intervalEnergy I f lo hi ≤ 16*Real.sqrt ((X : ℝ)*E*Z) := by
  let r := Real.sqrt ((X : ℝ)*E/Z)
  let m := ⌈r⌉₊
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hm : 0 < m := (Nat.ceil_pos).mpr hr
  have hmr : r ≤ (m : ℝ) := Nat.le_ceil _
  have htail : ((m-1 : ℕ) : ℝ) ≤ r := by
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have hh := Nat.ceil_lt_add_one hr.le
    linarith only [hh]
  have hquot : ((X/m : ℕ) : ℝ) ≤ (X : ℝ)/r := by
    apply (le_div_iff₀ hr).mpr
    have hp : ((X/m : ℕ) : ℝ)*(m : ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X m
    exact (mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg _)).trans hp
  have hsquare : r^2 = (X : ℝ)*E/Z := Real.sq_sqrt (by positivity)
  have heq : (X : ℝ)*E/r = r*Z := by
    apply (div_eq_iff hr.ne').mpr
    have hh := (eq_div_iff hZ.ne').mp hsquare
    nlinarith only [hh]
  have hroot : Real.sqrt ((X : ℝ)*E*Z) = r*Z := by
    have he : ((X : ℝ)*E/Z)*Z^2 = (X : ℝ)*E*Z := by field_simp [hZ.ne']
    rw [←he,Real.sqrt_mul (by positivity),Real.sqrt_sq hZ.le]
  have hgrid (j : ℕ) (hj : j ∈ Icc 1 (X/m)) : prefixEnergy I f (m*j) ≤ E := by
    apply hprefix
    exact (Nat.mul_le_mul_left m (mem_Icc.mp hj).2).trans (Nat.mul_div_le X m)
  calc
    _ ≤ 8*((X/m : ℕ) : ℝ)*E+8*((m-1 : ℕ) : ℝ)*Z :=
      adaptive_interval_energy I f X m lo hi E Z hm horder hhi hgrid hpoint
    _ ≤ 8*((X : ℝ)/r)*E+8*r*Z := by gcongr
    _ = 8*((X : ℝ)*E/r)+8*r*Z := by ring
    _ = 16*(r*Z) := by rw [heq]; ring
    _ = _ := by rw [hroot]

def fiberProfile {β : Type*} [DecidableEq β] (key : ℕ → β) (f : ℕ → V)
    (b : β) (k : ℕ) : V := if key k = b then f k else 0

/-- Disjoint fibers pay the input point energy once, even with arbitrarily many outputs. -/
theorem fiber_point_energy {β : Type*} [DecidableEq β] (B : Finset β)
    (key : ℕ → β) (f : ℕ → V) (X : ℕ) :
    pointEnergy B (fiberProfile key f) X ≤ ∑ k ∈ Ioc 0 X, ‖f k‖^2 := by
  unfold pointEnergy
  rw [sum_comm]
  apply sum_le_sum
  intro k _hk
  simp only [fiberProfile,apply_ite,norm_zero]
  by_cases hb : key k ∈ B
  · simp [hb,eq_comm]
  · simp [hb,eq_comm]

/-- The coarse-grid transfer for disjoint fibers needs only the original input energy. -/
theorem fiber_adaptive_interval_energy {β : Type*} [DecidableEq β] (B : Finset β)
    (key : ℕ → β) (f : ℕ → V) (X m : ℕ) (lo hi : β → ℕ) (E Z : ℝ)
    (hm : 0 < m) (horder : ∀ b ∈ B, lo b ≤ hi b) (hhi : ∀ b ∈ B, hi b ≤ X)
    (hgrid : ∀ j ∈ Icc 1 (X/m), prefixEnergy B (fiberProfile key f) (m*j) ≤ E)
    (hpoint : (∑ k ∈ Ioc 0 X, ‖f k‖^2) ≤ Z) :
    intervalEnergy B (fiberProfile key f) lo hi ≤
      8*((X/m : ℕ) : ℝ)*E+8*((m-1 : ℕ) : ℝ)*Z :=
  adaptive_interval_energy B _ X m lo hi E Z hm horder hhi hgrid
    ((fiber_point_energy B key f X).trans hpoint)

theorem fiber_optimized_interval_energy {β : Type*} [DecidableEq β] (B : Finset β)
    (key : ℕ → β) (f : ℕ → V) (X : ℕ) (lo hi : β → ℕ) (E Z : ℝ)
    (hX : 0 < X) (hE : 0 < E) (hZ : 0 < Z)
    (horder : ∀ b ∈ B, lo b ≤ hi b) (hhi : ∀ b ∈ B, hi b ≤ X)
    (hprefix : ∀ Y : ℕ, Y ≤ X → prefixEnergy B (fiberProfile key f) Y ≤ E)
    (hpoint : (∑ k ∈ Ioc 0 X, ‖f k‖^2) ≤ Z) :
    intervalEnergy B (fiberProfile key f) lo hi ≤ 16*Real.sqrt ((X : ℝ)*E*Z) :=
  optimized_interval_energy B _ X lo hi E Z hX hE hZ horder hhi hprefix
    ((fiber_point_energy B key f X).trans hpoint)

end GoldbachCircleToolkit.AdaptiveWindowEnergy
