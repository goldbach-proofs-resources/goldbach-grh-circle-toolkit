/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import GoldbachCircleToolkit.CosineTransferKit

namespace GoldbachCircleToolkit
/-! A direct, nonzero example with a constant witness. No numerical search is used. -/

open MeasureTheory Set

namespace CosineTransfer

/-- The two inverse branches give opposite cosine values, so the linear
Taylor polynomial has zero transfer residual. The sole charge is 4t². -/
theorem dyadic_cosine_linear {t : ℝ} (ht : |t| ≤ 1/2) (L : ℕ) :
    (1 - 4*t^2)^L ≤
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        t * Real.cos (2 * Real.pi * ((2 : ℝ)^i * x)))) ∧
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        t * Real.cos (2 * Real.pi * ((2 : ℝ)^i * x)))) ≤ (1 + 4*t^2)^L := by
  let V (x : ℝ) := t * Real.cos (2 * Real.pi * x)
  have hp : Function.Periodic V 1 := by
    intro x
    simp only [V, mul_add, mul_one, Real.cos_add_two_pi]
  have hVb (x : ℝ) : |V x| ≤ |t| := by
    unfold V
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_cos_le_one _)
  have hflip (y : ℝ) : V ((y + 1) / 2) = -V (y / 2) := by
    unfold V
    rw [show 2 * Real.pi * ((y+1)/2) = 2 * Real.pi * (y/2) + Real.pi by ring,
      Real.cos_add_pi, mul_neg]
  have hd (y : ℝ) : |avg 2 (fun x =>
      (∑ j ∈ Finset.range (1+1), (V x)^j / (j.factorial : ℝ)) * 1) y - 1 * 1| ≤ 0 := by
    norm_num [avg, Finset.sum_range_succ, hflip]
    ring_nf
  have hc : 0 ≤ 1 - 4*t^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    nlinarith
  have h := moment_bounds_of_taylor
    (b := 2) (V := V) (W := fun _ => 1) (m := 1) (M := 1)
    (c := 1) (r := 4*t^2) (R := |t|) (D := 0) (p := 1)
    le_rfl (by unfold V; fun_prop) hp continuous_const (by simp)
    zero_lt_one (fun _ => le_rfl) (fun _ => le_rfl)
    (by positivity) hc (by linarith) hVb hd
    (by norm_num [Nat.factorial, sq_abs]; exact le_of_eq (by ring)) L
  simpa only [div_one, Nat.cast_ofNat, V] using h

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! All surviving frequencies lie outside the support of the witness.
The residual keeps both ±2 even though the weight is constant. -/

noncomputable section
namespace CosineTransfer.HighMode

open AddMonoidAlgebra

def pair (k : ℤ) : Spectrum := single k (1/8) + single (-k) (1/8)

theorem pair_eval (k : ℤ) (x : ℝ) : evalS (pair k) x = wave k x / 4 := by
  simp [pair]
  ring

theorem pair_symm (k j : ℤ) : (pair k).coeff (-j) = (pair k).coeff j := by
  simp [pair, Finsupp.single_apply, neg_eq_iff_eq_neg, add_comm]

theorem pair_mass (k : ℤ) (hk : 0 < k) : massS (pair k) = 1/4 := by
  have hne : k ≠ -k := by omega
  have hs : (pair k).coeff.support ⊆ ({k, -k} : Finset ℤ) := by
    intro j hj
    contrapose hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [pair, Ne.symm hj.1, Ne.symm hj.2]
  rw [massS, Finset.sum_subset hs]
  · rw [Finset.sum_pair hne]
    norm_num [pair, Finsupp.single_apply, hne, Ne.symm hne]
  · intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj, abs_zero]

theorem high_residual : residualS 2 1 1 (pair 4) 1 = pair 2 := by
  have ht : taylorProduct 1 (pair 4) 1 = 1 + pair 4 := by
    simp [taylorProduct, Finset.sum_range_succ, ← AddMonoidAlgebra.one_def]
  ext j
  rw [residualS_coeff (by decide : 0 < 2), ht]
  have ho (u : ℤ) : (1 : Spectrum).coeff u = if 0 = u then 1 else 0 := by
    rw [one_def, coeff_single, Finsupp.single_apply]
  norm_num [pair, ho, Finsupp.single_apply,
    show (0 : ℤ) = 2 * j ↔ 0 = j by omega,
    show (4 : ℤ) = 2 * j ↔ 2 = j by omega,
    show (-4 : ℤ) = 2 * j ↔ -2 = j by omega]

theorem high_cost : checkCost 2 1 1 (pair 4) 1 = 1/2 := by
  rw [checkCost, residualCost, high_residual, pair_mass 2 (by decide), pair_mass 4 (by decide)]
  norm_num [fluct, ← AddMonoidAlgebra.one_def, massS, Nat.factorial]

theorem high_moment (L : ℕ) :
    (1/2 : ℝ)^L ≤ (∫ x in Set.Ioc (0 : ℝ) 1,
      Real.exp (∑ i ∈ Finset.range L, wave 4 ((2 : ℝ)^i * x) / 4)) ∧
    (∫ x in Set.Ioc (0 : ℝ) 1,
      Real.exp (∑ i ∈ Finset.range L, wave 4 ((2 : ℝ)^i * x) / 4)) ≤ (3/2 : ℝ)^L := by
  have hf : fluct 1 = 0 := by simp [fluct, ← AddMonoidAlgebra.one_def, massS]
  have h := moment_bounds_of_spectrum (b := 2) (p := 1) (c := 1) (r := 1/2) (W := 1)
    (by decide) (pair_symm 4) (by simp [AddMonoidAlgebra.one_def]) (by rw [hf]; norm_num)
    (by norm_num) (by norm_num) (by rw [pair_mass 4 (by decide)]; norm_num)
    (by rw [high_cost, hf]; norm_num) L
  norm_num [hf, pair_eval] at h
  exact h

end CosineTransfer.HighMode
end
end GoldbachCircleToolkit
