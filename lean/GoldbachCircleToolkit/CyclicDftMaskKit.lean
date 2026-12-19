/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Cyclic DFT Convolution, Parseval Identities, and Frequency-Mask Energy Bounds

Finite harmonic-analysis identities and energy estimates for the unnormalized
discrete Fourier transform (`ZMod.dft`) on `ZMod m`:

1. `dft_conv`: convolution theorem `dft (conv f g) = dft f * dft g`.
2. `parseval_pair` and `parseval`: unnormalized Plancherel / Parseval identities
   with scale factor `m`.
3. `dft_mask_witness`: constructs a frequency-masked test vector `f` supported
   on a spectral subset `H : Finset (ZMod m)` with exact `ℓ²` energy and inner
   product against `g`.
4. `exceptional_energy`: Chebyshev / Parseval upper bound on the cardinality of
   the exceptional set where `‖conv f g x‖ ≥ δ` from a uniform spectral bound
   `∀ k, ‖dft f k‖ ≤ U`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset ZMod
open scoped ComplexConjugate

noncomputable section

namespace GoldbachCircleToolkit.CyclicDftMask

variable {m : ℕ} [NeZero m]

/-- Cyclic convolution on `ZMod m`. -/
def conv (f g : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  ∑ y, f (x - y) * g y

/-- Convolution theorem for the unnormalized discrete Fourier transform on `ZMod m`. -/
theorem dft_conv (f g : ZMod m → ℂ) (k : ZMod m) :
    dft (conv f g) k = dft f k * dft g k := by
  simp only [dft_apply, conv, smul_eq_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  change stdAddChar (-(x * k)) * (f (x - y) * g y) =
    stdAddChar (-((x - y) * k)) * f (x - y) * (stdAddChar (-(y * k)) * g y)
  rw [show -(x * k) = -((x - y) * k) + -(y * k) by ring, AddChar.map_add_eq_mul]
  ring

private theorem symmetric_sum (f g : ZMod m → ℂ) :
    ∑ k, dft f k * g k = ∑ x, f x * dft g x := by
  simp only [dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by rw [mul_comm x k]; ring

/-- Unnormalized Plancherel pairing identity on `ZMod m`. -/
theorem parseval_pair (f g : ZMod m → ℂ) :
    (∑ k, dft f k * conj (dft g k)) = (m : ℂ) * ∑ x, f x * conj (g x) := by
  have hc : (fun k => conj (dft g k)) = dft (fun x => conj (g (-x))) := by
    funext k
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    simp only [Equiv.neg_apply, neg_neg, neg_mul, AddChar.map_neg_eq_conj, starRingEnd_self_apply]
  have hz := symmetric_sum f (fun k => conj (dft g k))
  rw [hc, dft_dft] at hz
  simpa only [smul_eq_mul, neg_neg, mul_left_comm _ (m : ℂ), ← mul_sum] using hz

/-- Unnormalized Parseval energy identity on `ZMod m`. -/
theorem parseval (f : ZMod m → ℂ) :
    ∑ k, ‖dft f k‖ ^ 2 = (m : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    using parseval_pair f f

/-- Spectral frequency-mask witness: restricting `dft g` to `H` with scalar `c ≥ 0`
yields a function `f` retaining exact `ℓ²` energy `c^2 ∑_{k ∈ H} ‖dft g k‖^2 / m`
and exact pairing `c ∑_{k ∈ H} ‖dft g k‖^2 / m` with `g`. -/
theorem dft_mask_witness (g : ZMod m → ℂ) (H : Finset (ZMod m)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ f : ZMod m → ℂ,
      (∀ k, dft f k = if k ∈ H then (c : ℂ) * dft g k else 0) ∧
      ((m : ℝ) * ∑ x, ‖f x‖ ^ 2) = c ^ 2 * ∑ k ∈ H, ‖dft g k‖ ^ 2 ∧
      ((m : ℂ) * ∑ x, f x * conj (g x)) =
        ↑(c * ∑ k ∈ H, ‖dft g k‖ ^ 2) := by
  let b (k : ZMod m) : ℂ := if k ∈ H then (c : ℂ) * dft g k else 0
  let f := dft.symm b
  have hf (k : ZMod m) : dft f k = b k := congr_fun (dft.apply_symm_apply b) k
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← parseval, mul_sum, ← sum_subset (subset_univ H)
        (f := fun k => ‖dft f k‖ ^ 2) (by intro k _ hk; simp [hf, b, hk])]
    refine sum_congr rfl fun k hk => ?_
    simp [hf, b, hk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
  · rw [← parseval_pair]
    push_cast
    rw [mul_sum, ← sum_subset (subset_univ H)
        (f := fun k => dft f k * conj (dft g k)) (by intro k _ hk; simp [hf, b, hk])]
    refine sum_congr rfl fun k hk => ?_
    simp [hf, b, hk, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exceptional-set cardinality bound for cyclic convolution via Parseval:
if `‖dft f k‖ ≤ U` for all `k` and `‖conv f g x‖ ≥ δ ≥ 0` on `bad`, then
`bad.card * δ^2 ≤ U^2 * ∑ y, ‖g y‖^2`. -/
theorem exceptional_energy (f g : ZMod m → ℂ) (bad : Finset (ZMod m))
    {U δ : ℝ} (hU : ∀ k, ‖dft f k‖ ≤ U) (hδ : 0 ≤ δ)
    (hbad : ∀ x ∈ bad, δ ≤ ‖conv f g x‖) :
    bad.card * δ ^ 2 ≤ U ^ 2 * ∑ y, ‖g y‖ ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc
    _ = ∑ _x ∈ bad, δ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, ‖conv f g x‖ ^ 2 := by
      exact sum_le_sum fun x hx => pow_le_pow_left₀ hδ (hbad x hx) 2
    _ ≤ ∑ x, ‖conv f g x‖ ^ 2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ hm
      rw [← parseval, mul_left_comm (m : ℝ), ← parseval, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [dft_conv, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hU k) 2) (sq_nonneg _)

end GoldbachCircleToolkit.CyclicDftMask
