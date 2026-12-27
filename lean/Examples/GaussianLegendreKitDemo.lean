/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.GaussianLegendreKit

namespace GoldbachCircleToolkit.GaussianLegendreDemo

open GaussianLegendre

/-- Pass from the primitive congruences to an affine point over ℚ(i). -/
theorem fractionPointDemo {A B : GaussianInt} (ha : A ≠ 0) (hb : B ≠ 0)
    (hl : Local A B) (hns : ¬ IsSquare A) :
    let K := FractionRing GaussianInt
    let ι := algebraMap GaussianInt K
    ∃ u v : K, u^2 - ι A * v^2 = ι B := by
  let K := FractionRing GaussianInt
  let ι := algebraMap GaussianInt K
  obtain ⟨x,y,z,hz,he⟩ := legendre_nonsquare ha hb hl hns
  have hz' : ι z ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective GaussianInt K)).mpr hz
  have hm : ι x ^ 2 - ι A * ι y ^ 2 = ι B * ι z ^ 2 := by
    simpa only [map_pow,map_sub,map_mul] using congrArg ι he
  refine ⟨ι x / ι z,ι y / ι z,?_⟩
  change (ι x / ι z)^2 - ι A * (ι y / ι z)^2 = ι B
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,hm]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hz')

end GoldbachCircleToolkit.GaussianLegendreDemo
