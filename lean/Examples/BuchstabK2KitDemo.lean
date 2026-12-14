/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BuchstabK2Kit

open GoldbachCircleToolkit.BuchstabK2

namespace GoldbachCircleToolkitExamples

/-- The conditional `kappa = 2` enclosure, instantiated at the decimal value `beta_2 = 4.26645`. -/
theorem buchstabK2Demo :
    (0.539 : ℝ) < (2 / 25) * (∫ s in ((4.26645 : ℝ) - 1)..4, integrand s) ∧
      (2 / 25) * (∫ s in ((4.26645 : ℝ) - 1)..4, integrand s) < (0.631 : ℝ) :=
  f2_five_bounds 4.26645 (by norm_num) (by norm_num)

/-- The slab-3 conditional enclosure for `f_2(6)`, instantiated at `beta_2 = 4.26645`. -/
theorem buchstabK2SixDemo :
    (0.874 : ℝ) < (1 / 18) * (∫ s in ((4.26645 : ℝ) - 1)..5, integrand6 s) ∧
      (1 / 18) * (∫ s in ((4.26645 : ℝ) - 1)..5, integrand6 s) < (0.897 : ℝ) :=
  f2_six_bounds 4.26645 (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
