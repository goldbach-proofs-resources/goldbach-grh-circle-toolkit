import GoldbachCircleToolkit.OrderRegularKit

/-!
Order-regular matrix examples by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.OrderRegularKit

/-- One explicit choice, giving 100 bits per block in a budget of 129 columns. -/
theorem finiteFamilyDemo : Attains ((2^100)^(2^36)) (129 * 2^36) := by
  apply construct (b := 128) (r := 409)
  · positivity
  · positivity
  · norm_num
  · rw [← pow_add, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (by decide)
  · norm_num

/-- A constant multiplier cannot make a smaller exponential base an upper bound. -/
theorem unboundedRatioDemo (c C : ℝ) (hc : 1 < c) (ht : c < 2) (N : ℕ) :
    ∃ n ≥ N, ∃ m : ℕ, Attains m n ∧ C * c^n < m := by
  let a := (c + 2) / 2
  have h : c < a := by unfold a; linarith
  have hp : 0 < c := by linarith
  obtain ⟨B,hB⟩ := eventual a (hc.trans h) (by unfold a; linarith)
  have hq : 1 < a/c := (one_lt_div hp).mpr h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hq
  let n := max (max N B) k
  obtain ⟨m,hm,hh⟩ := hB n (by unfold n; omega)
  refine ⟨n,by unfold n; omega,m,hh,lt_trans ?_ hm⟩
  have v := hk.trans_le (pow_le_pow_right₀ hq.le (show k ≤ n from le_max_right _ _))
  rw [div_pow,lt_div_iff₀ (by positivity)] at v
  exact v

end GoldbachCircleToolkit.OrderRegularKit
