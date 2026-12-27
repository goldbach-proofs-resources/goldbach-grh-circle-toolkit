/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Finite changes of basis between divisibility indicators and Ramanujan coefficients. -/
namespace GoldbachCircleToolkit.WeightedDivisor

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Collect weights by divisor. The output set may strictly contain the divisors needed. -/
theorem weighted (D R : Finset ℕ) (w c e : ℕ → ℂ)
    (hp : ∀ d ∈ D, 0 < d) (cover : ∀ d ∈ D, d.divisors ⊆ R)
    (hc : ∀ d ∈ D, (∑ r ∈ d.divisors, c r) = (d : ℂ) * e d) :
    (∑ d ∈ D, w d * e d) =
      ∑ r ∈ R, (∑ d ∈ D with r ∣ d, w d / (d : ℂ)) * c r := by
  simp only [sum_mul, sum_filter]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun d hd => ?_
  have h : (R.filter fun r => r ∣ d) = d.divisors := by
    ext r
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, (hp d hd).ne'⟩, fun h => ⟨cover d hd (Nat.mem_divisors.mpr h), h.1⟩⟩
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp d hd).ne'
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, h, ← mul_sum, hc d hd, ← mul_assoc, div_mul_cancel₀ _ hn]

private theorem invert_at (c e : ℕ → ℂ) {d : ℕ} (hd : 0 < d)
    (hc : ∀ r ∈ d.divisors, c r =
      ∑ a ∈ r.divisors, (μ (r / a) : ℂ) * (a : ℂ) * e a) :
    (∑ r ∈ d.divisors, c r) = (d : ℂ) * e d := by
  have h := sum_eq_iff_sum_mul_moebius_eq_on (f := c) (g := fun a => (a : ℂ) * e a)
    {r | r ∣ d} (fun _ _ h₁ h₂ => dvd_trans h₁ h₂)
  refine h.mpr ?_ d hd (dvd_refl d)
  intro r _ hr
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℂ) * ((j : ℂ) * e j)),
    hc r (Nat.mem_divisors.mpr ⟨hr, hd.ne'⟩)]
  simp only [mul_assoc]

/-- Use local inversion data on the covering set, without extending it to all moduli. -/
theorem weighted_moebius (D R : Finset ℕ) (w c e : ℕ → ℂ)
    (hp : ∀ d ∈ D, 0 < d) (cover : ∀ d ∈ D, d.divisors ⊆ R)
    (hc : ∀ r ∈ R, c r = ∑ a ∈ r.divisors, (μ (r / a) : ℂ) * (a : ℂ) * e a) :
    (∑ d ∈ D, w d * e d) =
      ∑ r ∈ R, (∑ d ∈ D with r ∣ d, w d / (d : ℂ)) * c r :=
  weighted D R w c e hp cover fun d hd =>
    invert_at c e (hp d hd) fun r hr => hc r (cover d hd hr)

/-- Expand a weighted divisibility test in the divisor formula for Ramanujan sums. -/
theorem ramanujan (D R : Finset ℕ) (w : ℕ → ℂ) (k : ℕ)
    (hp : ∀ d ∈ D, 0 < d) (cover : ∀ d ∈ D, d.divisors ⊆ R) :
    (∑ d ∈ D with d ∣ k, w d) =
      ∑ r ∈ R, (∑ d ∈ D with r ∣ d, w d / (d : ℂ)) *
        ∑ a ∈ r.divisors with a ∣ k, (μ (r / a) : ℂ) * (a : ℂ) := by
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using
    weighted_moebius D R w
      (fun r => ∑ a ∈ r.divisors, (μ (r / a) : ℂ) * (a : ℂ) * (if a ∣ k then 1 else 0))
      (fun a => if a ∣ k then 1 else 0) hp cover (fun _ _ => rfl)

/-- Reverse the transform for arbitrary complex row weights. Only the divisor cover
needs to contain the smaller moduli. -/
theorem complete_rows (Q R : Finset ℕ) (w : ℕ → ℂ) (k : ℕ)
    (hp : ∀ q ∈ Q, 0 < q) (down : ∀ q ∈ Q, q.divisors ⊆ R) :
    (∑ q ∈ Q, w q * ∑ d ∈ q.divisors with d ∣ k, (μ (q / d) : ℂ) * d) =
      ∑ d ∈ R with d ∣ k, ∑ q ∈ Q with d ∣ q,
        w q * ((μ (q / d) : ℂ) * d) := by
  calc
    _ = ∑ q ∈ Q, ∑ d ∈ R, if d ∣ k then
        (if d ∣ q then w q * ((μ (q / d) : ℂ) * d) else 0) else 0 := by
      refine sum_congr rfl fun q hq => ?_
      have hf : R.filter (fun d => d ∣ q) = q.divisors := by
        ext d
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, (hp q hq).ne'⟩,
          fun h => ⟨down q hq (Nat.mem_divisors.mpr h), h.1⟩⟩
      rw [← hf, mul_sum]
      simp only [sum_filter]
      exact sum_congr rfl fun d _ => by
        by_cases hd : d ∣ k <;> by_cases he : d ∣ q <;> simp [hd, he]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_filter]
      exact sum_congr rfl fun d _ => by by_cases hd : d ∣ k <;> simp [hd]

namespace Block

variable {b d : ℕ} (hb : 1 < b) (hd : d.Coprime b)

include hb hd

/-- A coprime prefactor preserves cancellation over the divisors of a nonunit. -/
theorem sum_zero : ∑ a ∈ b.divisors, μ (d * a) = 0 := by
  calc
    _ = μ d * ∑ a ∈ b.divisors, μ a := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      exact isMultiplicative_moebius.map_mul_of_coprime
        (hd.of_dvd_right (Nat.dvd_of_mem_divisors ha))
    _ = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hb.ne', mul_zero]

/-- Subtract any common value before estimating a weighted divisor block. -/
theorem center (F : ℕ → ℂ) (C : ℂ) :
    ∑ a ∈ b.divisors, (μ (d * a) : ℂ) * F a =
      ∑ a ∈ b.divisors, (μ (d * a) : ℂ) * (F a - C) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Int.cast_sum, sum_zero hb hd,
    Int.cast_zero, zero_mul, sub_zero]

/-- Bound the block by its total deviation from any proposed center. -/
theorem norm_le_sum (F : ℕ → ℂ) (C : ℂ) :
    ‖∑ a ∈ b.divisors, (μ (d * a) : ℂ) * F a‖ ≤
      ∑ a ∈ b.divisors, ‖F a - C‖ := by
  rw [center hb hd F C]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rcases moebius_eq_or (d * a) with h | h | h <;> simp [h]

/-- Use a uniform bound on the deviations over the divisors. -/
theorem uniform_bound (F : ℕ → ℂ) (C : ℂ) {ε : ℝ}
    (h : ∀ a, a ∣ b → ‖F a - C‖ ≤ ε) :
    ‖∑ a ∈ b.divisors, (μ (d * a) : ℂ) * F a‖ ≤ (b.divisors.card : ℝ) * ε := by
  refine (norm_le_sum hb hd F C).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => h a (Nat.dvd_of_mem_divisors ha)

end Block

end GoldbachCircleToolkit.WeightedDivisor
