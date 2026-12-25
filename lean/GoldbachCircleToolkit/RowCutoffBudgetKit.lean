/- Copyright (c) 2026 hongwei-2026. Released under Apache-2.0. -/
import Mathlib

/-!
# Row-dependent integer cutoffs with explicit loss budgets

The cutoff is the natural floor of N / (R * lambda * H^loss).
This module proves its exact integer budget criterion, lower bounds from
an independently proved ratio estimate, finite critical-power coverage,
and transport of an input mass estimate to a normalized target budget.
Arbitrary nonnegative row weights may be applied after the row estimates.

All scale and loss factors remain explicit. In particular, the critical-power
theorem retains H^loss in the permitted row range; it does not discard a
logarithmic cost at an equality of power exponents. The mass estimate and
ratio estimate are hypotheses: this module supplies no cancellation estimate.

Only Mathlib is imported. No conjecture-specific research modules are used.
-/

open Finset

namespace GoldbachCircleToolkit.RowCutoffBudget

noncomputable def cutoff (N R lambda H : ℝ) (loss : ℕ) : ℕ :=
  ⌊N / (R * lambda * H ^ loss)⌋₊

/-- The rounded cutoff never exceeds the original product budget. -/
theorem cutoff_budget (N R lambda H : ℝ) (loss : ℕ) (hN : 0 ≤ N)
    (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) :
    (cutoff N R lambda H loss : ℝ) * R * lambda * H ^ loss ≤ N := by
  have hd : 0 < R * lambda * H ^ loss := by positivity
  have hf : (cutoff N R lambda H loss : ℝ) ≤ N / (R * lambda * H ^ loss) :=
    Nat.floor_le (div_nonneg hN hd.le)
  simpa only [mul_assoc] using (le_div_iff₀ hd).mp hf

/-- Exact criterion for an integer to fit inside the rounded budget. -/
theorem nat_le_cutoff_iff (N R lambda H : ℝ) (loss m : ℕ) (hN : 0 ≤ N)
    (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) :
    m ≤ cutoff N R lambda H loss ↔ (m : ℝ) * R * lambda * H ^ loss ≤ N := by
  have hd : 0 < R * lambda * H ^ loss := by positivity
  unfold cutoff
  rw [Nat.le_floor_iff (div_nonneg hN hd.le),le_div_iff₀ hd]
  simp only [mul_assoc]

/-- A real target fits after flooring whenever its unrounded budget fits. -/
theorem floor_le_cutoff_of_budget (N R lambda H target : ℝ) (loss : ℕ)
    (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H)
    (htarget : target * R * lambda * H ^ loss ≤ N) :
    ⌊target⌋₊ ≤ cutoff N R lambda H loss := by
  apply Nat.floor_mono
  apply (le_div_iff₀ (by positivity : 0 < R * lambda * H ^ loss)).mpr
  simpa only [mul_assoc] using htarget

/-- A proved ratio comparison yields a lower bound on the available cutoff. -/
theorem cutoff_lower_of_ratio (N R lambda H S c : ℝ) (loss : ℕ)
    (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) (hc : 0 < c)
    (hratio : S * lambda ≤ c * N) :
    ⌊S / (c * R * H ^ loss)⌋₊ ≤ cutoff N R lambda H loss := by
  apply Nat.floor_mono
  apply (div_le_div_iff₀ (by positivity : 0 < c * R * H ^ loss)
    (by positivity : 0 < R * lambda * H ^ loss)).mpr
  have hh := mul_le_mul_of_nonneg_right hratio (mul_nonneg hR.le (pow_nonneg hH.le loss))
  nlinarith only [hh]

/-- Separate a target-size calculation from a proved ratio estimate. -/
theorem floor_le_cutoff_of_lower_budget (N R lambda H S c target : ℝ) (loss : ℕ)
    (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) (hc : 0 < c)
    (hratio : S * lambda ≤ c * N) (htarget : target * (c * R * H ^ loss) ≤ S) :
    ⌊target⌋₊ ≤ cutoff N R lambda H loss := by
  exact (Nat.floor_mono ((le_div_iff₀ (by positivity : 0 < c * R * H ^ loss)).mpr htarget)).trans
    (cutoff_lower_of_ratio N R lambda H S c loss hR hlambda hH hc hratio)

/-- Finite critical-exponent coverage, with the complete loss factor retained. -/
theorem critical_power_coverage (N R lambda H A c sigma delta : ℝ) (loss : ℕ)
    (hN : 0 < N) (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) (hc : 0 < c)
    (hratio : (A * N ^ sigma) * lambda ≤ c * N)
    (hrow : R ≤ A * N ^ (sigma - delta) / (c * H ^ loss)) :
    ⌊N ^ delta⌋₊ ≤ cutoff N R lambda H loss := by
  apply floor_le_cutoff_of_lower_budget N R lambda H (A * N ^ sigma) c (N ^ delta)
    loss hR hlambda hH hc hratio
  have hr := (le_div_iff₀ (by positivity : 0 < c * H ^ loss)).mp hrow
  have hh := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hN.le delta)
  have hp : N ^ delta * N ^ (sigma - delta) = N ^ sigma := by
    rw [←Real.rpow_add hN]
    congr 1
    ring
  calc
    _ = N ^ delta * (R * (c * H ^ loss)) := by ring
    _ ≤ N ^ delta * (A * N ^ (sigma - delta)) := hh
    _ = A * (N ^ delta * N ^ (sigma - delta)) := by ring
    _ = _ := by rw [hp]

/-- Normalize an input mass estimate after allocating both logarithmic losses. -/
theorem mass_scaled_le (N R lambda H C mass : ℝ) (p q : ℕ)
    (hN : 0 ≤ N) (hR : 0 < R) (hlambda : 0 < lambda) (hH : 0 < H) (hC : 0 ≤ C)
    (hmass : mass ≤ C * (cutoff N R lambda H (p + q) : ℝ) * N * lambda * H ^ p) :
    mass * R * H ^ q ≤ C * N ^ 2 := by
  have hb := cutoff_budget N R lambda H (p + q) hN hR hlambda hH
  calc
    _ ≤ (C * (cutoff N R lambda H (p + q) : ℝ) * N * lambda * H ^ p) * R * H ^ q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hR.le) (pow_nonneg hH.le q)
    _ = (C * N) * ((cutoff N R lambda H (p + q) : ℝ) * R * lambda * H ^ (p + q)) := by
      rw [pow_add]
      ring
    _ ≤ (C * N) * N := mul_le_mul_of_nonneg_left hb (mul_nonneg hC hN)
    _ = _ := by ring

/-- Row-dependent cutoffs and nonnegative weights need no separation of variables. -/
theorem sum_weighted_mass_scaled_le {ι : Type*} (S : Finset ι) (N H : ℝ)
    (R lambda C mass w : ι → ℝ) (p q : ℕ)
    (hN : 0 ≤ N) (hH : 0 < H)
    (hR : ∀ i ∈ S, 0 < R i) (hlambda : ∀ i ∈ S, 0 < lambda i)
    (hC : ∀ i ∈ S, 0 ≤ C i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hmass : ∀ i ∈ S, mass i ≤ C i * (cutoff N (R i) (lambda i) H (p + q) : ℝ) *
      N * lambda i * H ^ p) :
    (∑ i ∈ S, w i * mass i * R i * H ^ q) ≤ (∑ i ∈ S, w i * C i) * N ^ 2 := by
  calc
    _ ≤ ∑ i ∈ S, (w i * C i) * N ^ 2 := by
      apply sum_le_sum
      intro i hi
      have hb := mul_le_mul_of_nonneg_left
        (mass_scaled_le N (R i) (lambda i) H (C i) (mass i) p q hN (hR i hi)
          (hlambda i hi) hH (hC i hi) (hmass i hi)) (hw i hi)
      nlinarith only [hb]
    _ = _ := (sum_mul _ _ _).symm

end GoldbachCircleToolkit.RowCutoffBudget
