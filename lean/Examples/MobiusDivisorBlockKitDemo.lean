import GoldbachCircleToolkit.MobiusDivisorBlockKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.MobiusDivisorBlock

namespace GoldbachCircleToolkit.MobiusDivisorBlockDemo

private theorem lambda_six : ArithmeticFunction.vonMangoldt 6 = 0 := by
  apply vonMangoldt_zero_of_squarefree_nonprime 6 _ (by decide)
  change Squarefree (2*3 : ℕ)
  rw [Nat.squarefree_mul_iff]
  exact ⟨by decide, Nat.prime_two.squarefree, (by norm_num : Nat.Prime 3).squarefree⟩

/-- A nonzero partial block can be represented using its one omitted divisor. -/
theorem nonzero_partial_block : partialBlock 3 6 5 1 = -Real.log 5 := by
  rw [partialBlock_complement 3 6 5 1 (by norm_num) (by norm_num)
    (by decide) (by norm_num) lambda_six]
  have hfilter : (6 : ℕ).divisors.filter (fun u => 3 < u*1) = {6} := by decide
  have hmu : ArithmeticFunction.moebius 6 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 3)
    norm_num [ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2),
      ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)] at h
    exact h
  rw [hfilter]
  norm_num [hmu]

/-- The crude block has four divisors, whereas the smaller side contains one. -/
theorem smaller_side_example :
    smallerSide 3 6 1 = 1 ∧ (6 : ℕ).divisors.card = 4 := by decide

theorem nonzero_block_bound : |partialBlock 3 6 5 1| ≤ Real.log 30 := by
  have h := partialBlock_abs_le_smallerSide 3 6 5 1 (by norm_num) (by norm_num)
    (by decide) (by norm_num) lambda_six
  simpa [show smallerSide 3 6 1 = 1 from smaller_side_example.1] using h

/-- A gap between divisor blocks gives exact cancellation at an arbitrary cutoff. -/
theorem gap_cancellation_example : truncatedLog 66 462 = 0 := by
  apply truncatedLog_zero_of_block_gap 66 6 77 (by norm_num) (by norm_num)
    (by decide) lambda_six
  intro b hb hbZ
  have hd : (77 : ℕ).divisors = {1, 7, 11, 77} := by decide
  rw [hd] at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> norm_num at *

end GoldbachCircleToolkit.MobiusDivisorBlockDemo
