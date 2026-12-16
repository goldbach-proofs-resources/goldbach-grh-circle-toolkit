import GoldbachCircleToolkit.ScaleEnvelopeKit

/-! A finite count example by yjzxkxdn, from Discussion #11438. -/
set_option autoImplicit false
namespace ScaleTools

/-- Example for an exceptional-set count with a supplied normalized recursion.
No estimate on representations by primes is assumed implicitly. -/
theorem finiteCountDemo {x : ℕ → ℝ} {m : ℕ}
    (init : x 0 ≤ 1 / 8) (pos : ∀ n < 8, 0 ≤ x n)
    (step : ∀ n < 8, x (n+1) ≤ 2^n * x n ^ 2 + (1/32) * (1/4)^n)
    (cover : (m : ℝ) ≤ 1000 * x 8) : m = 0 := by
  have h := envelope (x := x) (stop := 8) (p := 1) (A := 1) (B := 1/32)
    (K := 1/8) (q := 1/2) (r := 2) (s := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) init pos
    (by simpa using step)
  apply count_zero (K := 1000 * (1/8)) (q := 1/2) (n := 8) _ (by norm_num)
  linarith

end ScaleTools
