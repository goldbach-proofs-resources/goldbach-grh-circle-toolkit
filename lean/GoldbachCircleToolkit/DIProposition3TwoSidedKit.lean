import Mathlib
import GoldbachCircleToolkit.DIProposition3AssemblyKit

/-!
# Two-sided row sums and the shift reindexing for DI (1.27)

`DIProposition3AssemblyKit` exports four theorems.  The one used here is
`shifted_product_row_sum_le_of_weight_sum`, the form of
`shifted_product_row_sum_le_of_subset` (the instance with
`S r = {m ∈ s | m + r ∈ s}` and `T = s`) in which the weight sum is replaced by
any upper bound `W`: for `w ≥ 0` and `∑_{r ∈ R} w r ≤ W`,

`∑_{r ∈ R} w r · ∑_{m ∈ s, m + r ∈ s} ‖b m‖ · ‖b (m + r)‖ ≤ W · ∑_{n ∈ s} ‖b n‖²`.

For context, its general form `shifted_product_row_sum_le` is stated for an
arbitrary family `S : ℕ → Finset ℕ` and an ambient block `T` containing `S r` and
`S r + r`; it also assumes `w ≥ 0`, and has `(∑_{r ∈ R} w r) · ∑_{n ∈ T} ‖b n‖²`
on the right.

The row-sum intermediate recorded in the docstring of
`DIProposition3OscillatoryKit.diShiftedRowSum_le` is not stated in that form: that
docstring writes the intermediate with the concrete weight
`gcd(m₁ − m₂, c) / |m₁ − m₂|`, while the theorems above are stated for an
abstract nonnegative weight `w`.  This module supplies the conversion, and
`two_sided_gcd_row_sum_le` is the instance `w r = gcd(r, c) / r`.

## What this file contains

`sum_offDiag_eq_two_mul_lt` splits the off-diagonal double sum over a finite set
of natural numbers into its two orderings: for a symmetric `F`,

`∑_{x ∈ s} ∑_{y ∈ s.erase x} F x y = 2 · ∑_{x ∈ s} ∑_{y ∈ s, x < y} F x y`.

`sum_lt_eq_sum_shift` reindexes the one-sided sum by the difference:

`∑_{x ∈ s} ∑_{y ∈ s, x < y} F x y = ∑_{1 ≤ r ≤ D} ∑_{m ∈ s, m + r ∈ s} F m (m + r)`

provided every difference `y − x` of two elements of `s` with `x < y` is at most
`D`.  The map `(x, y) ↦ (y − x, x)` is a bijection between the two index sets, so
no term is dropped or duplicated.

`two_sided_row_sum_le` combines the two with
`DIProposition3Assembly.shifted_product_row_sum_le_of_weight_sum` and gives the
row-sum intermediate in the shape the DI argument consumes:

`∑_{m₁ ∈ s} ∑_{m₂ ∈ s.erase m₁} ‖b m₁‖ · ‖b m₂‖ · w ((m₁ − m₂) + (m₂ − m₁))
   ≤ 2 · W · ∑_{n ∈ s} ‖b n‖²`

for `w ≥ 0`, `∑_{1 ≤ r ≤ D} w r ≤ W`, and every difference `y − x` of two
elements of `s` with `x < y` at most `D`.  `two_sided_gcd_row_sum_le` is the
instance `w r = gcd(r, c) / r`; the bound on the weight sum is supplied by the
caller.  Upstream `DIProposition3OscillatoryKit.gcd_harmonic_row_sum_le` supplies
it with `W = c.divisors.card · (1 + log D)`.

## What this file does not contain

Nothing here proves `proposition3Estimate127`, nothing here bounds `∑_r w r`, and
nothing here uses the arithmetic of `gcd`.  With
`s = DIHybridLargeSieve.dyadicIndices N` the right-hand energy
`∑_{n ∈ s} ‖b n‖²` is `DIProposition3.proposition3CoefficientEnergy N b`, but this
module imports neither of those modules, so that identification is not made here.
-/

public section

open scoped BigOperators

open Classical

namespace GoldbachCircleToolkit

namespace DIProposition3TwoSided

/-! ## 1. Off-diagonal sums split into the two orderings -/

/-- Removing the diagonal turns a double sum into a sum of an indicator
function: for `x ∈ s`,

`∑_{y ∈ s.erase x} F x y = ∑_{y ∈ s} (if y = x then 0 else F x y)`. -/
theorem sum_erase_eq_sum_ite (s : Finset ℕ) (F : ℕ → ℕ → ℝ) {x : ℕ} (hx : x ∈ s) :
    ∑ y ∈ s.erase x, F x y = ∑ y ∈ s, (if y = x then (0 : ℝ) else F x y) := by
  have h1 : ∑ y ∈ s.erase x, (if y = x then (0 : ℝ) else F x y) =
      ∑ y ∈ s.erase x, F x y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [(Finset.mem_erase.mp hy).1]
  have h2 := Finset.sum_erase_add s (fun y : ℕ => if y = x then (0 : ℝ) else F x y) hx
  have h3 : (if x = x then (0 : ℝ) else F x x) = 0 := by simp
  rw [h3] at h2
  linarith

/-- For a symmetric `F`, the off-diagonal double sum over a finite set of natural
numbers is twice the sum over the pairs in increasing order:

`∑_{x ∈ s} ∑_{y ∈ s.erase x} F x y = 2 · ∑_{x ∈ s} ∑_{y ∈ s, x < y} F x y`. -/
theorem sum_offDiag_eq_two_mul_lt (s : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ x y, F x y = F y x) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, F x y =
      2 * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y := by
  have hB : ∀ x, ∑ y ∈ s, (if y = x then (0 : ℝ) else F x y) =
      (∑ y ∈ s.filter (fun y => x < y), F x y) +
        (∑ y ∈ s.filter (fun y => y < x), F x y) := by
    intro x
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun y : ℕ => x < y)
      (fun y : ℕ => if y = x then (0 : ℝ) else F x y)
    have hU : ∑ y ∈ s.filter (fun y => x < y), (if y = x then (0 : ℝ) else F x y) =
        ∑ y ∈ s.filter (fun y => x < y), F x y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [ne_of_gt (Finset.mem_filter.mp hy).2]
    have hL : ∑ y ∈ s.filter (fun y : ℕ => ¬ x < y), (if y = x then (0 : ℝ) else F x y) =
        ∑ y ∈ s.filter (fun y => y < x), F x y := by
      have hsplit2 := Finset.sum_filter_add_sum_filter_not
        (s.filter (fun y : ℕ => ¬ x < y)) (fun y : ℕ => y < x)
        (fun y : ℕ => if y = x then (0 : ℝ) else F x y)
      have hL1 : ∑ y ∈ (s.filter (fun y : ℕ => ¬ x < y)).filter (fun y => y < x),
          (if y = x then (0 : ℝ) else F x y) = ∑ y ∈ s.filter (fun y => y < x), F x y := by
        have hset : (s.filter (fun y : ℕ => ¬ x < y)).filter (fun y => y < x) =
            s.filter (fun y => y < x) := by
          ext y
          constructor
          · intro hy
            have hy' := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy'.1).1, hy'.2⟩
          · intro hy
            have hy' := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hy'.1, by omega⟩, hy'.2⟩
        rw [hset]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp [ne_of_lt (Finset.mem_filter.mp hy).2]
      have hL2 : ∑ y ∈ (s.filter (fun y : ℕ => ¬ x < y)).filter (fun y => ¬ y < x),
          (if y = x then (0 : ℝ) else F x y) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy' := Finset.mem_filter.mp hy
        have hnotlt : ¬ y < x := hy'.2
        have hnotgt : ¬ x < y := (Finset.mem_filter.mp hy'.1).2
        simp [show y = x by omega]
      rw [hL1, hL2] at hsplit2
      linarith
    rw [hU, hL] at hsplit
    exact hsplit.symm
  have hC : ∑ x ∈ s, ∑ y ∈ s.filter (fun y => y < x), F x y =
      ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y := by
    calc ∑ x ∈ s, ∑ y ∈ s.filter (fun y => y < x), F x y
        = ∑ x ∈ s, ∑ y ∈ s, (if y < x then F x y else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact Finset.sum_filter (fun y : ℕ => y < x) (F x)
      _ = ∑ y ∈ s, ∑ x ∈ s, (if y < x then F x y else 0) := Finset.sum_comm
      _ = ∑ y ∈ s, ∑ x ∈ s.filter (fun x => y < x), F x y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            exact (Finset.sum_filter (fun x : ℕ => y < x) (fun x => F x y)).symm
      _ = ∑ y ∈ s, ∑ x ∈ s.filter (fun x => y < x), F y x := by
            refine Finset.sum_congr rfl fun y _ => ?_
            refine Finset.sum_congr rfl fun x _ => hF x y
      _ = ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y := rfl
  calc ∑ x ∈ s, ∑ y ∈ s.erase x, F x y
      = ∑ x ∈ s, ((∑ y ∈ s.filter (fun y => x < y), F x y) +
          (∑ y ∈ s.filter (fun y => y < x), F x y)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [sum_erase_eq_sum_ite s F hx, hB x]
    _ = (∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y) +
          (∑ x ∈ s, ∑ y ∈ s.filter (fun y => y < x), F x y) := Finset.sum_add_distrib
    _ = (∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y) +
          (∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y) := by rw [hC]
    _ = 2 * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y := by ring

/-! ## 2. Reindexing by the difference -/

/-- Reindexing the increasing pairs of `s` by their difference: if every
difference `y − x` of two elements of `s` with `x < y` is at most `D`, then

`∑_{x ∈ s} ∑_{y ∈ s, x < y} F x y = ∑_{1 ≤ r ≤ D} ∑_{m ∈ s, m + r ∈ s} F m (m + r)`. -/
theorem sum_lt_eq_sum_shift (s : Finset ℕ) (F : ℕ → ℕ → ℝ) {D : ℕ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D) :
    ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y =
      ∑ r ∈ Finset.Icc 1 D, ∑ m ∈ s.filter (fun m => m + r ∈ s), F m (m + r) := by
  have hinner : ∀ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y =
      ∑ r ∈ (Finset.Icc 1 D).filter (fun r => x + r ∈ s), F x (x + r) := by
    intro x hx
    refine Finset.sum_nbij (fun y : ℕ => y - x) ?_ ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hlt : x < y := hy'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hD x hx y hy'.1 hlt⟩, ?_⟩
      rw [show x + (y - x) = y by omega]
      exact hy'.1
    · intro y₁ hy₁ y₂ hy₂ h
      have h1 : x < y₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
      have h2 : x < y₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
      change y₁ - x = y₂ - x at h
      omega
    · intro r hr
      have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
      have hrIcc := Finset.mem_Icc.mp hr'.1
      refine ⟨x + r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr'.2, by omega⟩), ?_⟩
      change x + r - x = r
      omega
    · intro y hy
      have hlt : x < y := (Finset.mem_filter.mp hy).2
      rw [show x + (y - x) = y by omega]
  calc ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y
      = ∑ x ∈ s, ∑ r ∈ (Finset.Icc 1 D).filter (fun r => x + r ∈ s), F x (x + r) :=
          Finset.sum_congr rfl fun x hx => hinner x hx
    _ = ∑ x ∈ s, ∑ r ∈ Finset.Icc 1 D, (if x + r ∈ s then F x (x + r) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_filter (fun r : ℕ => x + r ∈ s) (fun r => F x (x + r))
    _ = ∑ r ∈ Finset.Icc 1 D, ∑ x ∈ s, (if x + r ∈ s then F x (x + r) else 0) :=
          Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 D, ∑ m ∈ s.filter (fun m => m + r ∈ s), F m (m + r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (Finset.sum_filter (fun m : ℕ => m + r ∈ s)
            (fun m => F m (m + r))).symm

/-! ## 3. The row-sum intermediate -/

/-- The off-diagonal row sum in the shape the DI argument consumes.  For
`w ≥ 0`, `∑_{1 ≤ r ≤ D} w r ≤ W`, and every difference `y − x` of two elements
of `s` with `x < y` at most `D`,

`∑_{m₁ ∈ s} ∑_{m₂ ∈ s.erase m₁} ‖b m₁‖ · ‖b m₂‖ · w ((m₁ − m₂) + (m₂ − m₁))
   ≤ 2 · W · ∑_{n ∈ s} ‖b n‖²`. -/
theorem two_sided_row_sum_le (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {D : ℕ} {W : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D)
    (hW : ∑ r ∈ Finset.Icc 1 D, w r ≤ W) :
    ∑ m₁ ∈ s, ∑ m₂ ∈ s.erase m₁, ‖b m₁‖ * ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      2 * W * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  let F : ℕ → ℕ → ℝ := fun x y => ‖b x‖ * ‖b y‖ * w ((x - y) + (y - x))
  have hF : ∀ x y, F x y = F y x := by
    intro x y
    dsimp only [F]
    rw [show (y - x) + (x - y) = (x - y) + (y - x) by omega]
    ring
  have h1 := sum_offDiag_eq_two_mul_lt s F hF
  have h2 := sum_lt_eq_sum_shift s F hD
  have h3 : ∑ r ∈ Finset.Icc 1 D, ∑ m ∈ s.filter (fun m => m + r ∈ s), F m (m + r) =
      ∑ r ∈ Finset.Icc 1 D, w r * ∑ m ∈ s.filter (fun m => m + r ∈ s), ‖b m‖ * ‖b (m + r)‖ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∑ m ∈ s.filter (fun m => m + r ∈ s), F m (m + r) =
        ∑ m ∈ s.filter (fun m => m + r ∈ s), ‖b m‖ * ‖b (m + r)‖ * w r := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [F]
      rw [show (m - (m + r)) + ((m + r) - m) = r by omega]
    rw [hcongr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have h4 := DIProposition3Assembly.shifted_product_row_sum_le_of_weight_sum
    s (Finset.Icc 1 D) b w hw hW
  calc ∑ m₁ ∈ s, ∑ m₂ ∈ s.erase m₁, F m₁ m₂
      = 2 * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), F x y := h1
    _ = 2 * ∑ r ∈ Finset.Icc 1 D, ∑ m ∈ s.filter (fun m => m + r ∈ s), F m (m + r) := by
          rw [h2]
    _ = 2 * ∑ r ∈ Finset.Icc 1 D, w r * ∑ m ∈ s.filter (fun m => m + r ∈ s),
          ‖b m‖ * ‖b (m + r)‖ := by rw [h3]
    _ ≤ 2 * (W * ∑ n ∈ s, ‖b n‖ ^ 2) := by linarith [h4]
    _ = 2 * W * ∑ n ∈ s, ‖b n‖ ^ 2 := by ring

/-- `two_sided_row_sum_le` with the weight `w r = gcd(r, c) / r` of the DI
row-sum intermediate.  The bound on the weight sum is a hypothesis; upstream
`DIProposition3OscillatoryKit.gcd_harmonic_row_sum_le` supplies it with
`W = c.divisors.card · (1 + log D)`. -/
theorem two_sided_gcd_row_sum_le (s : Finset ℕ) (b : ℕ → ℂ) {c D : ℕ} {W : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, x < y → y - x ≤ D)
    (hW : ∑ r ∈ Finset.Icc 1 D, (Nat.gcd r c : ℝ) / (r : ℝ) ≤ W) :
    ∑ m₁ ∈ s, ∑ m₂ ∈ s.erase m₁, ‖b m₁‖ * ‖b m₂‖ *
        ((Nat.gcd ((m₁ - m₂) + (m₂ - m₁)) c : ℝ) /
          (((m₁ - m₂) + (m₂ - m₁) : ℕ) : ℝ)) ≤
      2 * W * ∑ n ∈ s, ‖b n‖ ^ 2 :=
  two_sided_row_sum_le s b (fun r : ℕ => (Nat.gcd r c : ℝ) / (r : ℝ))
    (fun r => by positivity) hD hW

end DIProposition3TwoSided

end GoldbachCircleToolkit
