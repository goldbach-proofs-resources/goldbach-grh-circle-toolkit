import GoldbachCircleToolkit.ApPsiProductBoxCertKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ApPsiProductBoxCert

/-- Kernel-certified `1.745 * √n` AP Chebyshev `ψ(n; 7, a)` error bound for all coprime `a < 7` and `1 ≤ n ≤ 64`. -/
theorem apPsiProductBoxGridMod7Demo {a n : ℕ}
    (ha : a < 7) (hcop : a.Coprime 7) (hn : 1 ≤ n) (hlimit : n ≤ 64) :
    |(∑ k ∈ Finset.range (n + 1) with k % 7 = a % 7, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / ((7 : ℕ).totient : ℝ)| ≤ 1.745 * Real.sqrt (n : ℝ) := by
  have hc : checkGridModulus 17450000000 factor 64 7 = true := by decide +kernel
  have hb := checkGridModulus_sound (fun _ => rfl) (by decide : 1 < 7) hc ha hcop hn hlimit
  exact sqrtBoundAt_le_const (by norm_num [scale]) hb

/-- End-to-end demo plugging the verified segmented prime-power sieve into `checkGridClass_sound`. -/
theorem apPsiProductBoxSievedClassDemo {n : ℕ} (hn : 1 ≤ n) (hlimit : n ≤ 32) :
    |(∑ k ∈ Finset.range (n + 1) with k % 9 = 2 % 9, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / ((9 : ℕ).totient : ℝ)| ≤ 1.745 * Real.sqrt (n : ℝ) := by
  let w := weightFromBlock 0 (sieveWeights 0 33)
  have hc : checkGridClass 17450000000 w 9 2 32 = true := by decide +kernel
  have hb := checkGridClass_sound (weightFromBlock_eq 0 33) (by decide : 2 < 9)
    (by decide : 0 < 2) hn hlimit hc
  exact sqrtBoundAt_le_const (by norm_num [scale]) hb

end GoldbachCircleToolkitExamples
