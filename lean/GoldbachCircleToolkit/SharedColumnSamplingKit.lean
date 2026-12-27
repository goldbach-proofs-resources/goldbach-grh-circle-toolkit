/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Two successive Bessel estimates with a shared column coefficient. -/
namespace GoldbachCircleToolkit.SharedColumnSampling
open Finset

/-- Column energy suffices, so a coefficient shared by many rows is charged only
the sum of the squared moduli of its multipliers. -/
theorem pair_sampling {V P K Y Z : Type*} [Fintype V] [Fintype P] [Fintype K]
    [Fintype Y] [Fintype Z] (U : Y → P → ℂ) (T : Z → K → ℂ)
    (A : V → P → K → ℂ) (b : V → K → ℂ) {C D W : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ f : P → ℂ, ∑ y, ‖∑ p, U y p * f p‖ ^ 2 ≤ C * ∑ p, ‖f p‖ ^ 2)
    (hT : ∀ f : K → ℂ, ∑ z, ‖∑ k, T z k * f k‖ ^ 2 ≤ D * ∑ k, ‖f k‖ ^ 2)
    (hA : ∀ v k, ∑ p, ‖A v p k‖ ^ 2 ≤ W) :
    (∑ v, ∑ y, ∑ z, ‖∑ p, ∑ k, U y p * T z k * A v p k * b v k‖ ^ 2) ≤
      C * D * W * ∑ v, ∑ k, ‖b v k‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm, mul_assoc, mul_assoc]
  calc
    _ ≤ C * ∑ z, ∑ p, ‖∑ k, T z k * (A v p k * b v k)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      simpa only [mul_sum, mul_assoc] using hU (fun p => ∑ k, T z k * (A v p k * b v k))
    _ ≤ C * (D * ∑ p, ∑ k, ‖A v p k * b v k‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun p _ => hT (fun k => A v p k * b v k)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD) hC
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun k _ => ?_
      simp only [norm_mul, mul_pow, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (hA v k) (sq_nonneg _)


/-- Independent choices at each input coordinate with at most M contractive terms. -/
theorem block_selection {X I : Type*} [Fintype X] [Fintype I]
    (z u : X → I → ℂ) (selected : X → Finset I) {M : ℕ} {E : ℝ}
    (hE : ∑ i, ∑ x, ‖z x i‖ ^ 2 ≤ E)
    (hM : ∀ x, (selected x).card ≤ M)
    (hu : ∀ x, ∀ i ∈ selected x, ‖u x i‖ ≤ 1) :
    ∑ x, ‖∑ i ∈ selected x, u x i * z x i‖ ^ 2 ≤ (M : ℝ) * E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
  rw [sum_comm (s := univ) (t := (univ : Finset X)), mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc
    _ ≤ (∑ i ∈ selected x, ‖z x i‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu x i hi)
    _ ≤ ((selected x).card : ℝ) * ∑ i ∈ selected x, ‖z x i‖ ^ 2 :=
      by simpa using sum_mul_sq_le_sq_mul_sq (selected x) (fun _ => (1 : ℝ)) (fun i => ‖z x i‖)
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr (hM x))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

open scoped ComplexConjugate

/-- Diagonal centered second moments suffice for a complex input. The identity
allows signed averaging weights and does not require independent colours. -/
theorem colour_variance {I Ω : Type*} [DecidableEq I] (s : Finset I) (t : Finset Ω)
    (w : Ω → ℝ) (m : Ω → I → ℝ) (D : ℝ) (z : I → ℂ)
    (hc : ∀ i ∈ s, ∀ j ∈ s,
      (∑ ω ∈ t, w ω * (m ω i - 1) * (m ω j - 1)) = if i = j then D else 0) :
    (∑ ω ∈ t, w ω * ‖∑ i ∈ s, (↑(m ω i - 1) : ℂ) * z i‖ ^ 2) =
      D * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, (↑(if i = j then D else 0) : ℂ) * z j * conj (z i) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← hc i hi j hj]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
      exact sum_congr rfl fun ω _ => by ring
    _ = _ := by simp [apply_ite Complex.ofReal, ite_mul, hi, mul_assoc]

/-- Select whole blocks on each input column before testing the two variables. -/
theorem masked_readout {V P K Y Z I : Type*} [Fintype V] [Fintype P] [Fintype K]
    [Fintype Y] [Fintype Z] [Fintype I] (U : Y → P → ℂ) (T : Z → K → ℂ)
    (A : V → P → K → ℂ) (z u : V × K → I → ℂ) (s : V × K → Finset I)
    {C D W E : ℝ} {M : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hU : ∀ f : P → ℂ, ∑ y, ‖∑ p, U y p * f p‖ ^ 2 ≤ C * ∑ p, ‖f p‖ ^ 2)
    (hT : ∀ f : K → ℂ, ∑ z', ‖∑ k, T z' k * f k‖ ^ 2 ≤ D * ∑ k, ‖f k‖ ^ 2)
    (hA : ∀ v k, ∑ p, ‖A v p k‖ ^ 2 ≤ W)
    (hE : ∑ i, ∑ x, ‖z x i‖ ^ 2 ≤ E) (hs : ∀ x, (s x).card ≤ M)
    (hu : ∀ x, ∀ i ∈ s x, ‖u x i‖ ≤ 1) :
    (∑ v, ∑ y, ∑ z', ‖∑ p, ∑ k, U y p * T z' k * A v p k *
      (∑ i ∈ s (v,k), u (v,k) i * z (v,k) i)‖ ^ 2) ≤ C * D * W * ((M : ℝ) * E) := by
  let b (v : V) (k : K) := ∑ i ∈ s (v,k), u (v,k) i * z (v,k) i
  refine (pair_sampling U T A b hC hD hU hT hA).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hC hD) hW)
  simpa only [Fintype.sum_prod_type, b] using
    block_selection z u s hE hs hu

end GoldbachCircleToolkit.SharedColumnSampling
