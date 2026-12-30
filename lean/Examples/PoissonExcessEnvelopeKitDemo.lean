import GoldbachCircleToolkit.PoissonExcessEnvelopeKit

/-!
# Worked examples for PoissonExcessEnvelopeKit

SPDX-License-Identifier: Apache-2.0
-/

open Finset GoldbachCircleToolkit.PoissonExcessEnvelope

namespace GoldbachCircleToolkit.Examples.PoissonExcessEnvelopeDemo

/-- Uniform Bernoulli reference of total mean at most `3.8` has expected excess over `4` bounded by `0.68`. -/
theorem uniform_ref_cap_demo (K : ℕ) (hK : 4 ≤ K) :
    refVal (fun _ => (38 / 10 : ℝ) / K) K 0 0 ≤ 68 / 100 := by
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hp : ∀ i < K, 0 ≤ (38 / 10 : ℝ) / K ∧ (38 / 10 : ℝ) / K ≤ 1 := fun _ _ =>
    ⟨div_nonneg (by norm_num) hK0.le, div_le_one_of_le₀ (by linarith) hK0.le⟩
  have hsum : (∑ _i ∈ range K, (38 / 10 : ℝ) / K) ≤ 38 / 10 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hK0.ne']
  exact ref_cap_wide _ K hp hsum

/-- Paired monotone path Abel bound with uniform Bernoulli reference. -/
theorem gate_path_demo (K : ℕ) (hK : 4 ≤ K) (a c : ℕ → ℕ) (d : ℕ → ℝ) (B : ℝ)
    (ha : Monotone a) (hc : Monotone c) (hB : 0 ≤ B)
    (hd : ∀ k ≤ K, |∑ i ∈ range k, d i| ≤ B) :
    |∑ i ∈ range K, d i * (slope (fun _ => (38 / 10 : ℝ) / K) K i (a i) -
      slope (fun _ => (38 / 10 : ℝ) / K) K i (c i))| ≤ 8 * B := by
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hp : ∀ i < K, 0 ≤ (38 / 10 : ℝ) / K ∧ (38 / 10 : ℝ) / K ≤ 1 := fun _ _ =>
    ⟨div_nonneg (by norm_num) hK0.le, div_le_one_of_le₀ (by linarith) hK0.le⟩
  exact gate_path_eight _ K a c d B hp ha hc hB hd

end GoldbachCircleToolkit.Examples.PoissonExcessEnvelopeDemo
