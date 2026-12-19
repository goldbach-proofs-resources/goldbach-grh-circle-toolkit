import GoldbachCircleToolkit.SuccessConditioningKit

/-! Connect the one-step identities to both logarithmic budgets. -/

namespace GoldbachCircleToolkit.SuccessConditioningKit.Examples

open SuccessMoment

variable {ι : Type*} (X : Finset ι) (g : ι → ℝ)

/-- Select a low relative variance step after any starting number of successes. -/
theorem withReplacementDemo (w : ι → ℝ) (s N : ℕ)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hg : ∀ x ∈ X, 0 ≤ g x)
    (hg1 : ∀ x ∈ X, g x ≤ 1) (hz : ∀ k, 0 < z X w g k) (hN : 0 < N) :
    ∃ j < N, Real.log (1 +
        (∑ x ∈ X, w x * g x ^ (s+j) * (g x / p X w g (s+j) - 1) ^ 2) /
          z X w g (s+j)) ≤ -Real.log (p X w g s) / N := by
  have hp (k : ℕ) : 0 < p X w g k := div_pos (hz _) (hz _)
  refine SuccessDecrement.exists_small
    (c := fun k => (∑ x ∈ X, w x * g x ^ k * (g x / p X w g k - 1) ^ 2) /
      z X w g k) s hp (fun k => p_le_one X w g k hw hg hg1) ?_ hN
  intro k
  rw [relative_variance X w g k (hz k) (hp k)]
  ring

/-- Select a low distortion step when the update discounts previously used mass. -/
theorem withoutReplacementDemo (w : ℕ → ι → ℝ) (b t : ℕ → ℝ) (N : ℕ)
    (hb : ∀ k, 0 < b k) (ht : ∀ k < N, 2 * t k ≤ b k)
    (hp : ∀ k < N, ∀ x ∈ X, 0 ≤ w k x)
    (hw : ∀ k < N, ∑ x ∈ X, w k x = 1)
    (hm : ∀ k ≤ N, ∑ x ∈ X, w k x * g x = b k)
    (hu : ∀ k < N, ∀ x ∈ X, w (k+1) x = w k x * ((g x - t k) / (b k - t k)))
    (hcap : b N ≤ 1) (hN : 0 < N) :
    ∃ k < N, Real.log (1 +
        ∑ x ∈ X, w k x * ((g x - t k) / (b k - t k) - 1) ^ 2) ≤
        -2 * Real.log (b 0) / N := by
  refine DistinctDecrement.exists_small (c := fun k =>
    ∑ x ∈ X, w k x * ((g x - t k) / (b k - t k) - 1) ^ 2)
    hb ht ?_ ?_ hcap hN
  · intro k hk
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hp k hk x hx) (sq_nonneg _)
  · intro k hk
    calc
      b (k+1) = ∑ x ∈ X, w (k+1) x * g x := (hm (k+1) hk).symm
      _ = ∑ x ∈ X, w k x * ((g x - t k) / (b k - t k)) * g x := by
        exact Finset.sum_congr rfl fun x hx => by rw [hu k hk x hx]
      _ = _ := DistinctMoment.mean_reweight X (w k) g (b k) (t k)
        (hw k hk) (hm k hk.le) (by linarith [hb k, ht k hk])

end GoldbachCircleToolkit.SuccessConditioningKit.Examples
