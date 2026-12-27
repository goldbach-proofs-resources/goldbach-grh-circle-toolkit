/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.MatchingSamplingKit

/-! Bounding the proportion of affine graphs that miss a prescribed set. -/

namespace GoldbachCircleToolkit.MatchingSampling

open Finset

/-- If every graph in B misses all cells of I, its sampling probability
times the size of I is at most q²/(q-1). This also covers the empty set. -/
theorem missedCellsDemo {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I B : Finset (K × K)) (hb : B ⊆ parameters K)
    (hmiss : ∀ p ∈ B, ∀ i ∈ I, p.1 * i.1 + p.2 ≠ i.2) :
    (B.card : ℝ) * mass K * I.card ≤ fieldSize K ^ 2 / (fieldSize K - 1) := by
  have hq : 1 < fieldSize K := by
    unfold fieldSize
    exact_mod_cast Fintype.one_lt_card (α := K)
  have hm : 0 ≤ mass K :=
    inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))
  by_cases hi : I = ∅
  · rw [hi, card_empty, Nat.cast_zero, mul_zero]
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.le)
  have hpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hi))
  have hv := estimate_variance_le I (fun _ => (1 : ℝ))
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one] at hv
  apply le_of_mul_le_mul_right _ hpos
  refine le_trans ?_ hv
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb
    (fun p _ _ => mul_nonneg hm (sq_nonneg (estimate I (fun _ => 1) p - (I.card : ℝ)))))
  have hzero (p) (hp : p ∈ B) : estimate I (fun _ => 1) p = 0 := by
    exact sum_eq_zero fun i hi' => by simp [hit, hmiss p hp i hi']
  have he : (∑ p ∈ B, mass K * (estimate I (fun _ => 1) p - (I.card : ℝ)) ^ 2) =
      ∑ _p ∈ B, mass K * (I.card : ℝ) ^ 2 := by
    exact sum_congr rfl fun p hp => by rw [hzero p hp, zero_sub, neg_sq]
  rw [he, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end GoldbachCircleToolkit.MatchingSampling
