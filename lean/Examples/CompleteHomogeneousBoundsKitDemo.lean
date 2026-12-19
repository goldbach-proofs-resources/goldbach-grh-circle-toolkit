import GoldbachCircleToolkit.CompleteHomogeneousBoundsKit

/-!
# Bounding entries using a single coefficient

The first example exhibits the numerical factor for length four.
The second rules out large entries in a sublevel set without
extracting roots or assuming a field.
-/

namespace GoldbachCircleToolkit.CompleteHomogeneousBoundsDemo

open CompleteHomogeneousBounds

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {L : List R} {n : ℕ} {M x : R}

theorem four_lower (en : Even n) (a b c d : R) :
    |d|^n ≤ 8*hom [a,b,c,d] n := by
  simpa [show (2:R)^3 = 8 by norm_num] using even_bound en (show d ∈ [a,b,c,d] by simp)

theorem range_test (en : Even n) (mp : 0 ≤ M)
    (small : (2:R)^(L.length-1)*hom L n < M^n) (hx : x ∈ L) :
    |x| < M := by
  by_contra! h
  exact small.not_ge ((pow_le_pow_left₀ mp h n).trans (even_bound en hx))

end GoldbachCircleToolkit.CompleteHomogeneousBoundsDemo
