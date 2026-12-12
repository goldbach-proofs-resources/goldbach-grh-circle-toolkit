import Mathlib
import GoldbachCircleToolkit.ReciprocityKit

/-!
End-to-end demos for `ReciprocityKit`: the supplementary law at `-3` is instantiated at the
concrete primes `7` and `5`, the Legendre symbol at `3` is evaluated at `13`, and the Φ₃
application `q ∣ p² + p + 1 ⟹ q ≡ 1 (mod 3)` is run at `p = 13, q = 61`.  (The equivalent
order-of-`3` route to the same Φ₃ conclusion lives in
`GoldbachCircleToolkit.SigmaCycleKit.edge_target_mod_three` and is intentionally not re-proved
or imported here.)
-/

namespace GoldbachCircleToolkitExamples.ReciprocityKit

open GoldbachCircleToolkit.ReciprocityKit

instance : Fact (5 : ℕ).Prime := ⟨by norm_num⟩
instance : Fact (7 : ℕ).Prime := ⟨by norm_num⟩
instance : Fact (13 : ℕ).Prime := ⟨by norm_num⟩

/-- `-3` is a square modulo `7` because `7 % 3 = 1` (the supplementary law at `-3`). -/
theorem demo_neg_three_7 : legendreSym 7 (-3) = 1 := by
  exact (legendreSym_neg_three_eq_one_iff (q := 7) (by norm_num : 7 ≠ 2) (by norm_num : 7 ≠ 3)).2
    (by norm_num : 7 % 3 = 1)

/-- `-3` is a nonsquare modulo `5` because `5 % 3 = 2`; the Legendre symbol is `-1`. -/
theorem demo_neg_three_5 : legendreSym 5 (-3) = -1 := by
  norm_num

/-- `3` is a square modulo `13` (`13 % 12 = 1`). -/
theorem demo_three_13 : legendreSym 13 3 = 1 := by
  norm_num

/-- The Φ₃ application: `61 ∣ 13² + 13 + 1` forces `61 ≡ 1 (mod 3)`. -/
theorem demo_phi3 : (61 : ℕ) ∣ 13 ^ 2 + 13 + 1 → 61 % 3 = 1 := by
  intro h
  exact dvd_phi3_imp_mod_three_one_of_QR (p := 13) (q := 61) (by norm_num : (61 : ℕ).Prime)
    (by norm_num : 61 ≠ 3) h

end GoldbachCircleToolkitExamples.ReciprocityKit
