/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.PolynomialRankLocusKit

/-! Exactness from rank witnesses at two unrelated parameters. -/

namespace GoldbachCircleToolkitExamples.PolynomialRankLocusKit

open GoldbachCircleToolkit.PolynomialRankLocus Polynomial Filter

/-- For a polynomial complex, the incoming and outgoing ranks may be certified
at different parameters. If they cover the middle dimension, an exact
specialization exists outside any prescribed finite set. -/
theorem mixedWitnessExactnessDemo {K l m n : Type*} [Field K] [Infinite K]
    [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix m l K[X]) (B : Matrix n m K[X]) (h : B * A = 0)
    (a b : K) (hr : Fintype.card m ≤ (A.map (eval a)).rank + (B.map (eval b)).rank)
    (avoid : Finset K) :
    ∃ t : K, t ∉ avoid ∧ LinearMap.range (A.map (eval t)).mulVecLin =
      LinearMap.ker (B.map (eval t)).mulVecLin := by
  have hev := ((eventually_rank_dominates A).and (eventually_rank_dominates B)).and
    avoid.eventually_cofinite_notMem
  obtain ⟨t, ⟨ha, hb⟩, ht⟩ := hev.exists
  refine ⟨t, ht, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · have hm : A.map (eval t) = A.map (evalRingHom t) := rfl
    have hn : B.map (eval t) = B.map (evalRingHom t) := rfl
    rw [hm, hn, LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, h,
      Matrix.map_zero _ (map_zero (evalRingHom t)), Matrix.mulVecLin_zero]
  · have hs : Fintype.card m ≤ (A.map (eval t)).rank + (B.map (eval t)).rank :=
      hr.trans (Nat.add_le_add (ha K (evalRingHom a)) (hb K (evalRingHom b)))
    have hd := LinearMap.finrank_range_add_finrank_ker (B.map (eval t)).mulVecLin
    rw [Module.finrank_pi] at hd
    rw [Matrix.rank, Matrix.rank] at hs
    omega

end GoldbachCircleToolkitExamples.PolynomialRankLocusKit
