/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CrtKloostermanPhaseKit

/-!
# Examples for CrtKloostermanPhaseKit

Concrete instantiation of the CRT-to-Kloosterman phase factorization on coprime primes
`(p, q) = (5, 7)` and short-interval hit uniqueness.
-/

open GoldbachCircleToolkit.NormalisedExp (e)
open GoldbachCircleToolkit.CrtKloostermanPhase

namespace GoldbachCircleToolkit.CrtKloostermanPhaseDemo

/-- At `(p, q) = (5, 7)`, `(s, s') = (2, 3)`, `N = 1`, `b₀ = 33` satisfies `2 * 33 ≡ 1 [MOD 5]`
and `3 * 33 ≡ 1 [MOD 7]`, with `v_p = 4` (`4 * 14 ≡ 1 [MOD 5]`) and `v_q = 1`
(`1 * 15 ≡ 1 [MOD 7]`), giving `e(h * 33 / 35) = e(h * 4 / 5) * e(h / 7)`. -/
theorem kloostermanPhaseConcreteDemo (h : ℤ) :
    e ((h : ℝ) * (33 : ℝ) / ((5 : ℝ) * (7 : ℝ))) =
      e ((h : ℝ) * (1 : ℝ) * (4 : ℝ) / (5 : ℝ)) *
        e ((h : ℝ) * (1 : ℝ) * (1 : ℝ) / (7 : ℝ)) :=
  e_crt_kloosterman_phase_split 5 7 2 3 1 33 4 1 h
    (by omega) (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Short-interval uniqueness on `[1, 34]` modulo `5 * 7 = 35`. -/
theorem shortIntervalUniquenessDemo (N : ℕ) :
    ((Finset.Icc 1 34).filter fun b => 2 * b ≡ N [MOD 5] ∧ 3 * b ≡ N [MOD 7]).card ≤ 1 :=
  crt_unique_hit_in_short_interval 5 7 2 3 N 34 (by decide) (by decide) (by decide) (by omega)

end GoldbachCircleToolkit.CrtKloostermanPhaseDemo
