import GoldbachCircleToolkit.DivisorIntervalKit

/-! Count integers avoiding a prescribed finite set of prime divisors. -/

namespace GoldbachCircleToolkit.DivisorIntervalDemo
open Finset GoldbachCircleToolkit.DivisorInterval
open scoped Classical

theorem avoidPrimesDemo (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |(((Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun m => ∀ p ∈ s, ¬ p ∣ m)).card:ℝ) -
      (y-x) * ∏ p ∈ s, (1 - 1/(p:ℝ))| ≤ 2^s.card := by
  have hw (m : ℕ) : weight (fun _ => -1) s m =
      if ∀ p ∈ s, ¬ p ∣ m then (1:ℝ) else 0 := by
    unfold weight
    split
    · rename_i h
      exact prod_eq_one (fun p hp => by simp [h p hp])
    · rename_i h
      push Not at h
      obtain ⟨p,hp,hd⟩ := h
      exact prod_eq_zero hp (by simp [hd])
  have h := estimate (fun _ => -1) hs hx hy
  unfold total at h
  simp_rw [hw] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  simpa [mean,error,neg_div,sub_eq_add_neg,show (1:ℝ)+1=2 by norm_num] using h

end GoldbachCircleToolkit.DivisorIntervalDemo
