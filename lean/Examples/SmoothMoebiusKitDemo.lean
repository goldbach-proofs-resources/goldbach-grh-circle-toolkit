import GoldbachCircleToolkit.SmoothMoebiusKit

namespace GoldbachCircleToolkitExamples

open Finset ArithmeticFunction GoldbachCircleToolkit.SmoothMoebius

/-- Up to the square of the smoothness bound, the only nonunit rough numbers
are primes. Thus each nonsmooth number is counted at exactly one prime. -/
theorem smoothSquareDemo (s Y : ℕ) (hY : 1 ≤ Y) (hsq : Y ≤ s ^ 2) :
    (((Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ s)).card : ℤ) =
      (Y : ℤ) - ∑ p ∈ (Ioc s Y).filter Nat.Prime, (↑(Y / p) : ℤ) := by
  have hR : (Icc 1 Y).filter (fun d => d = 1 ∨ s < d.minFac) =
      insert 1 ((Ioc s Y).filter Nat.Prime) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ioc]
    constructor
    · rintro ⟨⟨hd, hdY⟩, rfl | hmin⟩
      · exact Or.inl rfl
      have hp : d.Prime := by
        by_contra h
        exact (Nat.pow_lt_pow_left hmin (by decide : 2 ≠ 0)).not_ge
          ((Nat.minFac_sq_le_self hd h).trans (hdY.trans hsq))
      rw [hp.minFac_eq] at hmin
      exact Or.inr ⟨⟨hmin, hdY⟩, hp⟩
    · rintro (rfl | ⟨⟨hs, hdY⟩, hp⟩)
      · exact ⟨⟨le_rfl, hY⟩, Or.inl rfl⟩
      exact ⟨⟨hp.pos, hdY⟩, Or.inr (hp.minFac_eq.symm ▸ hs)⟩
  rw [← smooth_count s Y, hR, sum_insert (fun h => Nat.not_prime_one (mem_filter.mp h).2),
    moebius_apply_one, one_mul,
    Nat.div_one, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [moebius_apply_prime (mem_filter.mp hp).2, neg_one_mul]

end GoldbachCircleToolkitExamples
