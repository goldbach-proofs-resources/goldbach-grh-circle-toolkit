/-
Copyright (c) 2026 wuyichao71. Released under the Apache 2.0 license.
-/
import GoldbachCircleToolkit.KloostermanDilationCorrelationKit

open GoldbachCircleToolkit GoldbachCircleToolkit.KloostermanDilationCorrelation

namespace GoldbachCircleToolkitExamples

/-- Modulo a prime `p`, `S(·, 1)` and its dilation by `-1` are almost orthogonal:
`Σ_m S(m,1) · conj S(-m,1) = -p` as soon as `-1 ≠ 1`. -/
theorem kloostermanDilationCorrelationDemo {p : ℕ} [Fact p.Prime] (hp : (-1 : (ZMod p)ˣ) ≠ 1) :
    ∑ m : ZMod p, kloostermanSum m (1 : ZMod p) *
      star (kloostermanSum (((-1 : (ZMod p)ˣ) : ZMod p) * m) 1) = -(p : ℂ) :=
  sum_kloostermanSum_mul_conj_dilate_prime 1 one_ne_zero (-1) hp

end GoldbachCircleToolkitExamples
