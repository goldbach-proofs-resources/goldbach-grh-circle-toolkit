import GoldbachCircleToolkit.EnergyCorrelationKit

/-!
# Examples for EnergyCorrelationKit

Concrete instances on `Fin 2` and on the interval `Icc 1 2`, each calling one theorem of the
kit and then evaluating both sides numerically. The complex data are real numbers embedded in
`ℂ`, so that every norm and conjugate reduces to real arithmetic:

* `energyCorrelationKitDemo`, `energyCorrelationKitDemoValue`: `correlation_norm_symm` for the
  two columns of the kernel `![![1, 2], ![3, 4]]`; the correlation of the two columns is `14`
  either way round.
* `energyLeCorrelationsDemo`, `energyLeCorrelationsFin2Demo`: `energy_le_correlations` on the
  same data; the absolute correlations are `10`, `14`, `14` and `20`, so both sides are `146`.
* `normBilinearSqLeDemo`, `normBilinearSqLeFin2Demo`: `norm_bilinear_sq_le` on the same data
  with `a = 1, 1`; the pairing is `16`, so the left side is `256`, and the right side is
  `2 · 146 = 292`.
* `symmetricWeightedSumDemo`, `symmetricWeightedSumFin2Demo`: `symmetric_weighted_sum_le`
  with the kernel `![![1, 2], ![2, 3]]` and `f = ![1, -1]`; the left side is `0` and the
  right side `8`.
* `vanDerCorputIntervalDemo`: `van_der_corput_interval` with `N = 2`, `H = 1` and the indicator
  of `Icc 1 2`; the correlation hypothesis is void, and the bound reads `4 ≤ 8`.
-/

open scoped BigOperators ComplexConjugate

namespace GoldbachCircleToolkit.EnergyCorrelationDemo

/-- The weights `1, 2` as complex numbers. -/
def weights : Fin 2 → ℂ := fun n => Complex.ofReal (![1, 2] n)

/-- The kernel `![![1, 2], ![3, 4]]` as complex numbers. -/
def kernel : Fin 2 → Fin 2 → ℂ := fun m n => Complex.ofReal (![![1, 2], ![3, 4]] m n)

/-- The outer weights `1, 1` as complex numbers. -/
def outer : Fin 2 → ℂ := fun _ => Complex.ofReal 1

/-- `correlation_norm_symm` on `Fin 2 × Fin 2`: the correlation of the two columns has the same
norm in both orders. -/
theorem energyCorrelationKitDemo :
    ‖∑ m : Fin 2, kernel m 0 * conj (kernel m 1)‖ = ‖∑ m : Fin 2, kernel m 1 * conj (kernel m 0)‖ :=
  GoldbachCircleToolkit.EnergyCorrelation.correlation_norm_symm Finset.univ kernel 0 1

/-- Both sides of `energyCorrelationKitDemo` evaluate to `14`. -/
theorem energyCorrelationKitDemoValue :
    ‖∑ m : Fin 2, kernel m 0 * conj (kernel m 1)‖ = 14 ∧
      ‖∑ m : Fin 2, kernel m 1 * conj (kernel m 0)‖ = 14 := by
  simp only [kernel, Fin.sum_univ_two, Complex.conj_ofReal]
  norm_num

/-- `energy_le_correlations` on the same data. -/
theorem energyLeCorrelationsDemo :
    (∑ m : Fin 2, ‖∑ n : Fin 2, weights n * kernel m n‖ ^ 2) ≤
      ∑ n : Fin 2, ∑ k : Fin 2, ‖weights n‖ * ‖weights k‖ *
        ‖∑ m : Fin 2, kernel m n * conj (kernel m k)‖ :=
  GoldbachCircleToolkit.EnergyCorrelation.energy_le_correlations Finset.univ Finset.univ weights kernel

/-- The two sides of `energyLeCorrelationsDemo` evaluate to `146` each. -/
theorem energyLeCorrelationsFin2Demo :
    (∑ m : Fin 2, ‖∑ n : Fin 2, weights n * kernel m n‖ ^ 2) = 146 ∧
      (∑ n : Fin 2, ∑ k : Fin 2, ‖weights n‖ * ‖weights k‖ *
        ‖∑ m : Fin 2, kernel m n * conj (kernel m k)‖) = 146 := by
  simp only [weights, kernel, Fin.sum_univ_two, Complex.conj_ofReal]
  norm_num

/-- `norm_bilinear_sq_le` with `a = 1, 1`: the pairing is `5 + 11 = 16`, so the left side
is `256`, and the right side is `2 · 146 = 292`. -/
theorem normBilinearSqLeDemo :
    ‖∑ m : Fin 2, outer m * ∑ n : Fin 2, weights n * kernel m n‖ ^ 2 ≤
      (∑ m : Fin 2, ‖outer m‖ ^ 2) *
        ∑ n : Fin 2, ∑ k : Fin 2, ‖weights n‖ * ‖weights k‖ *
          ‖∑ m : Fin 2, kernel m n * conj (kernel m k)‖ :=
  GoldbachCircleToolkit.EnergyCorrelation.norm_bilinear_sq_le Finset.univ Finset.univ outer weights kernel

/-- The two sides of `normBilinearSqLeDemo` evaluate to `256` and `292`. -/
theorem normBilinearSqLeFin2Demo :
    ‖∑ m : Fin 2, outer m * ∑ n : Fin 2, weights n * kernel m n‖ ^ 2 = (256 : ℝ) ∧
      (∑ m : Fin 2, ‖outer m‖ ^ 2) *
        ∑ n : Fin 2, ∑ k : Fin 2, ‖weights n‖ * ‖weights k‖ *
          ‖∑ m : Fin 2, kernel m n * conj (kernel m k)‖ = 292 := by
  simp only [weights, kernel, outer, Fin.sum_univ_two, Complex.conj_ofReal]
  norm_num

/-- `symmetric_weighted_sum_le` with the kernel `![![1, 2], ![2, 3]]` and `f = ![1, -1]`: the
left side is `0` and the right side `8`. -/
theorem symmetricWeightedSumDemo :
    (∑ n : Fin 2, ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) n * (![1, -1] : Fin 2 → ℝ) k *
      (![![1, 2], ![2, 3]] : Fin 2 → Fin 2 → ℝ) n k) ≤
      ∑ n : Fin 2, (![1, -1] : Fin 2 → ℝ) n ^ 2 * ∑ k : Fin 2, (![![1, 2], ![2, 3]] : Fin 2 → Fin 2 → ℝ) n k := by
  have h := GoldbachCircleToolkit.EnergyCorrelation.symmetric_weighted_sum_le
    (Finset.univ : Finset (Fin 2)) (![1, -1] : Fin 2 → ℝ) (![![1, 2], ![2, 3]] : Fin 2 → Fin 2 → ℝ)
    (by intro n _ k _; fin_cases n <;> fin_cases k <;> norm_num)
    (by intro n _ k _; fin_cases n <;> fin_cases k <;> norm_num)
  norm_num [Fin.sum_univ_two] at h ⊢

/-- The two sides of `symmetricWeightedSumDemo` evaluate to `0` and `8`. -/
theorem symmetricWeightedSumFin2Demo :
    (∑ n : Fin 2, ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) n * (![1, -1] : Fin 2 → ℝ) k *
      (![![1, 2], ![2, 3]] : Fin 2 → Fin 2 → ℝ) n k) = 0 ∧
      (∑ n : Fin 2, (![1, -1] : Fin 2 → ℝ) n ^ 2 *
        ∑ k : Fin 2, (![![1, 2], ![2, 3]] : Fin 2 → Fin 2 → ℝ) n k) = 8 := by
  norm_num [Fin.sum_univ_two]

/-- The indicator of `Icc 1 2` as a complex-valued sequence. -/
def indicator : ℤ → ℂ := fun n => if (1 : ℤ) ≤ n ∧ n ≤ 2 then Complex.ofReal 1 else 0

/-- `van_der_corput_interval` with `N = 2`, `H = 1` and the indicator of `Icc 1 2`: the
correlation hypothesis is void, the sum is `2`, and the bound reads `4 ≤ 8`. -/
theorem vanDerCorputIntervalDemo :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ), indicator n‖ ^ 2 ≤ 2 * (2 : ℝ) ^ 2 / 1 + 2 * (2 : ℝ) * 0 := by
  have hIcc : (Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ)) = {1, 2} := by decide
  have hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ) → indicator n = 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    norm_cast at hn
    rw [indicator, ite_eq_right hn]
  have hnorm : ∀ n : ℤ, ‖indicator n‖ ≤ 1 := by
    intro n
    rw [indicator]
    split_ifs <;> norm_num
  have hcorr : ∀ h : ℤ, 0 < h → h < 1 →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ), indicator (n + h) * conj (indicator n)‖ ≤ 0 := by
    intro h h0 h1
    exfalso
    omega
  have h := GoldbachCircleToolkit.EnergyCorrelation.van_der_corput_interval indicator 2 1
    (by norm_num) (by norm_num) 0 (by norm_num) hsupport hnorm hcorr
  rw [hIcc] at h ⊢
  have h1 : indicator 1 = Complex.ofReal 1 := by rw [indicator]; norm_num
  have h2 : indicator 2 = Complex.ofReal 1 := by rw [indicator]; norm_num
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h ⊢
  rw [h1, h2] at h ⊢
  norm_num at h ⊢

end GoldbachCircleToolkit.EnergyCorrelationDemo
