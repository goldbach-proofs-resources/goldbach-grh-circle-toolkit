/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

Application to the translated-grid step of toolkit issue #524, §1.
-/
import GoldbachCircleToolkit.DyadicGridTailKit
import GoldbachCircleToolkit.DyadicExpSumOrbitCountingKit

open Finset GoldbachCircleToolkit.ContinuousParseval GoldbachCircleToolkit.DyadicGridTail
open GoldbachCircleToolkit.DyadicExpSumOrbitCounting (dyadicExpSum)

namespace GoldbachCircleToolkitExamples

/-- For 2^N ≤ X ≤ q^3 the required four-block grid size is automatic once N ≥ 18. -/
private lemma grid_size {q N X : ℕ} (hN : 18 ≤ N) (hn : 2 ^ N ≤ X) (hx : X ≤ q ^ 3) :
    2 ^ ((N + 3) / 4 + 1) ≤ q := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega : ((N + 3) / 4 + 1) * 3 ≤ N)).trans
    (hn.trans hx)

private lemma block_one (N : ℕ) (x : ℝ) :
    block (fun _ => 1) 1 N x = dyadicExpSum N x := by
  unfold block dyadicExpSum
  apply sum_congr rfl
  intro i _
  rw [one_mul, pow_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc]

/-- The uniform estimate of §1 with an explicit constant for every moment order k. -/
theorem dyadicGridInversePowerDemo {q N X : ℕ} [NeZero q] (hq : Squarefree q)
    (hN : 18 ≤ N) (hn : 2 ^ N ≤ X) (hx : X ≤ q ^ 3) {r : ℝ} (hr : 0 < r) (β : ℝ) (k : ℕ) :
    ((univ.filter fun u : ZMod q =>
      r * N ≤ ‖dyadicExpSum N ((u.val : ℝ) / q + β)‖).card : ℝ) / q ≤
      4 * k.factorial * (16 / r ^ 2) ^ k / (N : ℝ) ^ k := by
  have h := card_ratio_le_inv_pow (fun _ => 1) 1 β (fun _ _ => by simp)
    (by omega : 0 < N) (by omega : N ≤ 4 * ((N + 3) / 4)) hq (grid_size hN hn hx) hr k
  simpa only [block_one] using h

/-- Energy of the translates of the sharp kernel B_X on any subset of the
large-value set. The right hand side has no further measure factor. -/
theorem dyadicGridDirichletKernelDemo {q N X : ℕ} [NeZero q] (hq : Squarefree q)
    (hN : 18 ≤ N) (hn : 2 ^ N ≤ X) (hx : X ≤ q ^ 3) {r : ℝ} (hr : 0 ≤ r)
    {V : Set ℝ} (hV : ∀ x ∈ V, r * N ≤ ‖dyadicExpSum N x‖) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V,
      ∑ u : ZMod q, ‖∑ n ∈ Icc 1 X, eChar (n * (x - (u.val : ℝ) / q))‖ ^ 2) ≤
      4 * q * Real.exp (-(r ^ 2 * N / 16)) * X := by
  let K := fun x : ℝ => ∑ n ∈ Icc 1 X, eChar (n * x)
  have hc : Continuous K :=
    continuous_finsetSum _ fun _ _ => continuous_eChar.comp (continuous_const.mul continuous_id)
  have hp : Function.Periodic K 1 := by
    intro x
    apply sum_congr rfl
    intro n _
    have hz : eChar (n : ℝ) = 1 := by simpa using eChar_int (n : ℤ)
    rw [mul_add, mul_one, eChar_add, hz, mul_one]
  have he : (∫ t in (0 : ℝ)..1, ‖K t‖ ^ 2) = (X : ℝ) := by
    simpa [K, Nat.card_Icc] using continuous_parseval_nat (Icc 1 X) (fun _ => 1)
  have ht := integral_grid_energy_le (fun _ => 1) 1 (fun _ _ => by simp)
    (by omega : 0 < N) (by omega : N ≤ 4 * ((N + 3) / 4)) hq
    (grid_size hN hn hx) hr (V := V) (by simpa only [block_one] using hV) K hc hp
  rw [he] at ht
  exact ht

end GoldbachCircleToolkitExamples
