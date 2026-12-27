import GoldbachCircleToolkit.SignedFoldedLagsKit
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite multiscale complex energy transfer with row-dependent supports.
The exact cost is the sum of label cardinalities times positive scale
weights. Weighted sample energies and arbitrary complex right signals
are retained. Dyadic costs truncate above the integer label budget.

Uses the existing SignedFoldedLagsKit.SparseRows square-sum bound
and finite Cauchy-Schwarz inequalities in Mathlib.
Prepared for hongwei-2026 with OpenAI gpt-6.1-sol, Warp/Oz. Apache-2.0.
No third-party proof file is adapted and no analytic cancellation is asserted.
-/

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.FiniteScaleEnergyTransfer

variable {ι σ β : Type*}

private theorem complex_sum_sq_of_bounds (I : Finset ι) (z : ι → ℂ) (A B : ι → ℝ)
    (hA : ∀ i ∈ I, 0 ≤ A i) (hB : ∀ i ∈ I, 0 ≤ B i)
    (hz : ∀ i ∈ I, ‖z i‖^2 ≤ A i*B i) :
    ‖∑ i ∈ I, z i‖^2 ≤ (∑ i ∈ I, A i)*(∑ i ∈ I, B i) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul I hA hB hz)

noncomputable def blockEnergy (B : Finset β) (F : β → ℂ) (v : β → ℝ) : ℝ :=
  ∑ b ∈ B, v b*‖F b‖^2

/-- Nonnegative sample weights give a nonnegative block energy. -/
theorem blockEnergy_nonneg (B : Finset β) (F : β → ℂ) (v : β → ℝ)
    (hv : ∀ b ∈ B, 0 ≤ v b) : 0 ≤ blockEnergy B F v :=
  sum_nonneg fun b hb => mul_nonneg (hv b hb) (sq_nonneg _)

private theorem block_norm_sq_le (B : Finset β) (F : β → ℂ) (v : β → ℝ)
    (hv : ∀ b ∈ B, 1 ≤ v b) : ‖∑ b ∈ B, F b‖^2 ≤ (B.card : ℝ)*blockEnergy B F v := by
  apply (GoldbachCircleToolkit.SignedFoldedLagsKit.SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm B F).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B.card)
  exact sum_le_sum fun b hb => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv b hb) (sq_nonneg ‖F b‖)

noncomputable def rowValue (S : Finset σ) (B : σ → Finset β) (F : σ → β → ℂ) : ℂ :=
  ∑ s ∈ S, ∑ b ∈ B s, F s b

noncomputable def labelCost (S : Finset σ) (B : σ → Finset β) (w : σ → ℝ) : ℝ :=
  ∑ s ∈ S, ((B s).card : ℝ)*w s

noncomputable def rowEnergy (S : Finset σ) (B : σ → Finset β) (F : σ → β → ℂ)
    (w : σ → ℝ) (v : σ → β → ℝ) : ℝ :=
  ∑ s ∈ S, blockEnergy (B s) (F s) (v s)/w s

/-- Nonnegative scale weights give a nonnegative exact label cost. -/
theorem labelCost_nonneg (S : Finset σ) (B : σ → Finset β) (w : σ → ℝ)
    (hw : ∀ s ∈ S, 0 ≤ w s) : 0 ≤ labelCost S B w :=
  sum_nonneg fun s hs => mul_nonneg (Nat.cast_nonneg _) (hw s hs)

/-- Positive scale weights and sample weights at least one give nonnegative row energy. -/
theorem rowEnergy_nonneg (S : Finset σ) (B : σ → Finset β) (F : σ → β → ℂ)
    (w : σ → ℝ) (v : σ → β → ℝ) (hw : ∀ s ∈ S, 0 < w s)
    (hv : ∀ s ∈ S, ∀ b ∈ B s, 1 ≤ v s b) : 0 ≤ rowEnergy S B F w v :=
  sum_nonneg fun s hs => div_nonneg
    (blockEnergy_nonneg _ _ _ (fun b hb => zero_le_one.trans (hv s hs b hb))) (hw s hs).le

/-- Transfer a row sum to its normalized energy with the exact weighted label cost. -/
theorem row_norm_sq_le (S : Finset σ) (B : σ → Finset β) (F : σ → β → ℂ)
    (w : σ → ℝ) (v : σ → β → ℝ) (hw : ∀ s ∈ S, 0 < w s)
    (hv : ∀ s ∈ S, ∀ b ∈ B s, 1 ≤ v s b) :
    ‖rowValue S B F‖^2 ≤ labelCost S B w*rowEnergy S B F w v := by
  apply complex_sum_sq_of_bounds S (fun s => ∑ b ∈ B s, F s b)
    (fun s => ((B s).card : ℝ)*w s) (fun s => blockEnergy (B s) (F s) (v s)/w s)
  · exact fun s hs => mul_nonneg (Nat.cast_nonneg _) (hw s hs).le
  · exact fun s hs => div_nonneg
      (blockEnergy_nonneg _ _ _ (fun b hb => zero_le_one.trans (hv s hs b hb))) (hw s hs).le
  · intro s hs
    exact (block_norm_sq_le (B s) (F s) (v s) (hv s hs)).trans_eq (by field_simp [(hw s hs).ne'])

noncomputable def familyEnergy (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (F : ι → σ → β → ℂ)
    (w : ι → σ → ℝ) (v : ι → σ → β → ℝ) : ℝ :=
  ∑ i ∈ I, rowEnergy (S i) (B i) (F i) (w i) (v i)

noncomputable def dualEnergy (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (w : ι → σ → ℝ) (g : ι → ℂ) : ℝ :=
  ∑ i ∈ I, labelCost (S i) (B i) (w i)*‖g i‖^2

noncomputable def pairing (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (F : ι → σ → β → ℂ) (g : ι → ℂ) : ℂ :=
  ∑ i ∈ I, rowValue (S i) (B i) (F i)*star (g i)

/-- Sum the nonnegative normalized energies over a row-dependent scale family. -/
theorem familyEnergy_nonneg (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (F : ι → σ → β → ℂ)
    (w : ι → σ → ℝ) (v : ι → σ → β → ℝ)
    (hw : ∀ i ∈ I, ∀ s ∈ S i, 0 < w i s)
    (hv : ∀ i ∈ I, ∀ s ∈ S i, ∀ b ∈ B i s, 1 ≤ v i s b) :
    0 ≤ familyEnergy I S B F w v := sum_nonneg fun i hi =>
  rowEnergy_nonneg _ _ _ _ _ (hw i hi) (hv i hi)

/-- Bound a complex pairing by the family energy and the individual-cost dual energy. -/
theorem pairing_sq_le (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (F : ι → σ → β → ℂ)
    (w : ι → σ → ℝ) (v : ι → σ → β → ℝ) (g : ι → ℂ)
    (hw : ∀ i ∈ I, ∀ s ∈ S i, 0 < w i s)
    (hv : ∀ i ∈ I, ∀ s ∈ S i, ∀ b ∈ B i s, 1 ≤ v i s b) :
    ‖pairing I S B F g‖^2 ≤ familyEnergy I S B F w v*dualEnergy I S B w g := by
  apply complex_sum_sq_of_bounds I (fun i => rowValue (S i) (B i) (F i)*star (g i))
    (fun i => rowEnergy (S i) (B i) (F i) (w i) (v i))
    (fun i => labelCost (S i) (B i) (w i)*‖g i‖^2)
  · exact fun i hi => rowEnergy_nonneg _ _ _ _ _ (hw i hi) (hv i hi)
  · exact fun i hi => mul_nonneg (labelCost_nonneg _ _ _ (fun s hs => (hw i hi s hs).le)) (sq_nonneg _)
  · intro i hi
    rw [norm_mul,norm_star,mul_pow]
    exact (mul_le_mul_of_nonneg_right (row_norm_sq_le _ _ _ _ _ (hw i hi) (hv i hi))
      (sq_nonneg _)).trans_eq (by ring)

/-- A common upper bound for all row costs factors out of the dual energy. -/
theorem pairing_sq_le_uniformCost (I : Finset ι) (S : ι → Finset σ)
    (B : ι → σ → Finset β) (F : ι → σ → β → ℂ)
    (w : ι → σ → ℝ) (v : ι → σ → β → ℝ) (g : ι → ℂ) (C : ℝ)
    (hw : ∀ i ∈ I, ∀ s ∈ S i, 0 < w i s)
    (hv : ∀ i ∈ I, ∀ s ∈ S i, ∀ b ∈ B i s, 1 ≤ v i s b)
    (hcost : ∀ i ∈ I, labelCost (S i) (B i) (w i) ≤ C) :
    ‖pairing I S B F g‖^2 ≤ C*familyEnergy I S B F w v*(∑ i ∈ I, ‖g i‖^2) := by
  apply (pairing_sq_le I S B F w v g hw hv).trans
  calc
    _ ≤ familyEnergy I S B F w v*(∑ i ∈ I, C*‖g i‖^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hcost i hi) (sq_nonneg _))
        (familyEnergy_nonneg I S B F w v hw hv)
    _ = _ := by rw [←mul_sum]; ring

/-- Exact dyadic label cost through scale index n, including empty blocks. -/
noncomputable def dyadicCost (Q n : ℕ) : ℝ :=
  ∑ s ∈ range (n+1), ((Q/2^s : ℕ) : ℝ)*((2^s : ℕ) : ℝ)

/-- The integer dyadic label cost is nonnegative. -/
theorem dyadicCost_nonneg (Q n : ℕ) : 0 ≤ dyadicCost Q n :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Delete all empty dyadic label blocks above the last active scale. -/
theorem dyadicCost_truncate (Q n : ℕ) :
    dyadicCost Q n = ∑ s ∈ range (min (n+1) (Nat.log 2 Q+1)),
      ((Q/2^s : ℕ) : ℝ)*((2^s : ℕ) : ℝ) := by
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro s hs hn
  have hsn := mem_range.mp hs
  have hnot := not_lt.mp (fun hh => hn (mem_range.mpr hh))
  have hlog : Nat.log 2 Q+1 ≤ s := by omega
  have hpow : Q < 2^s := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) Q).trans_le
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hlog)
  simp only [Nat.div_eq_of_lt hpow,Nat.cast_zero,zero_mul]

/-- Pay at most Q for each active scale, including the zero-budget case. -/
theorem dyadicCost_le_active_count (Q n : ℕ) :
    dyadicCost Q n ≤ ((min (n+1) (Nat.log 2 Q+1) : ℕ) : ℝ)*(Q : ℝ) := by
  rw [dyadicCost_truncate]
  calc
    _ ≤ ∑ _s ∈ range (min (n+1) (Nat.log 2 Q+1)), (Q : ℝ) :=
      sum_le_sum fun s _hs => by exact_mod_cast Nat.div_mul_le_self Q (2^s)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

/-- The active-scale cost also implies the coarser supplied-scale bound. -/
theorem dyadicCost_le_full_count (Q n : ℕ) :
    dyadicCost Q n ≤ ((n+1 : ℕ) : ℝ)*(Q : ℝ) :=
  (dyadicCost_le_active_count Q n).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (min_le_left (n+1) (Nat.log 2 Q+1))) (Nat.cast_nonneg _))

/-- A zero label budget has zero dyadic cost at every supplied depth. -/
theorem dyadicCost_zero (n : ℕ) : dyadicCost 0 n = 0 := by simp [dyadicCost]

end GoldbachCircleToolkit.FiniteScaleEnergyTransfer
