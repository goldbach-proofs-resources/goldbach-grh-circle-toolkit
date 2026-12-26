import GoldbachCircleToolkit.CenteredIntegralDecayKit

/-! Bound an integral with a Cauchy weight from centered mass estimates. -/

namespace GoldbachCircleToolkit.CenteredIntegralDemo
open GoldbachCircleToolkit.CenteredIntegral

theorem cauchyWeightDemo {g : ℝ → ℝ} {H P B : ℝ}
    (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (hp : 1 ≤ P) (hh : 0 < H) (hb : 0 ≤ B)
    (hs : ∀ d : ℝ, 1 ≤ d → d ≤ P → band g (d/H) ≤ B*d) :
    (∫ x in (-(P/H))..(P/H), g x / (1+(H*x)^2)) ≤ B*(2-1/P) := by
  let f (x : ℝ) := g x / (1+(H*x)^2)
  have hf : Continuous f := hg.div (by fun_prop) (fun x => by positivity)
  have inner (x : ℝ) (_ : |x| ≤ P/H) : f x ≤ 1*g x := by
    rw [one_mul]
    exact div_le_self (hn _) (le_add_of_nonneg_right (sq_nonneg _))
  have outer (d x : ℝ) (hd : 1 ≤ d) (_ : d ≤ P) (hx : d/H ≤ |x|) (_ : |x| ≤ P/H) :
      f x ≤ 1/d^2*g x := by
    have ht : d ≤ |H*x| := by
      rw [abs_mul,abs_of_pos hh,mul_comm]
      exact (div_le_iff₀ hh).mp hx
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ d) ht 2
    rw [sq_abs] at he
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (hn _) (by positivity) (by linarith)
  simpa only [f, band, one_mul] using
    inverse_square_bound hf hg hp hh zero_le_one hb hs inner outer

end GoldbachCircleToolkit.CenteredIntegralDemo
