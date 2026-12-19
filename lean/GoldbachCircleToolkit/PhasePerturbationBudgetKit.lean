/-
Phase-perturbation budgets for complex exponential sums with the unit-speed phase
`phase x = exp(i x)`.

Adapted from the in-repository research handoff
`research_handoff/chebyshev-certificates/lean/PhaseAlgebra.lean` (project contributors,
Apache-2.0 as part of this repository): the local definition `phase` (line 18), the three
private helpers (lines 20-33) and the eight public theorems (lines 35-175) are ported with
only namespace, import and documentation changes.  The source file carries no separate
per-file copyright notice.  The excluded `packed_convolution_error` (lines 177-207) is not
part of this module.  Full attribution is in
`docs/attribution.d/PhasePerturbationBudgetKit.md`.

`phase` here is `exp(ix)`; it is deliberately distinct from the toolkit global
`GoldbachCircleToolkit.phase = exp(2πix)`, so this module imports only `Mathlib` and keeps
its phase algebra self-contained.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.PhasePerturbation

/-! ### The unit-speed phase and its private helpers -/

/-- The unit-speed phase `phase x = exp(ix)`.  This is a module-local function and is not
the toolkit global `GoldbachCircleToolkit.phase = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

/-- Additivity of `phase`: `phase (x + y) = phase x * phase y`. -/
private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  push_cast
  rw [mul_add, Complex.exp_add]

/-- Unit modulus of `phase`. -/
private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

/-- Global Lipschitz bound `‖phase x - phase y‖ ≤ |x - y|` for the phase with constant `1`. -/
private theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ |x - y| := by
  have h : phase x = phase y * phase (x - y) := by
    rw [← phase_add]
    ring_nf
  rw [h, ← mul_sub_one, Complex.norm_mul, norm_phase, one_mul]
  simpa [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-! ### Public phase identities -/

/-- Chirp convolution identity: the product of the three chirp phases with denominators
`n` collapses to the single phase of `2πjm/n`. -/
theorem chirp_convolution (n : ℝ) (hn : n ≠ 0) (j m : ℝ) :
    phase (Real.pi * j^2 / n) * (phase (Real.pi*m^2/n) * phase (-Real.pi*(j-m)^2/n)) =
      phase (2*Real.pi*j*m/n) := by
  rw [← phase_add, ← phase_add]
  congr 1
  field_simp [hn]
  ring

/-- Even-period identity for the quadratic chirp: when `n` is even, shifting `k` by `n`
adds an integer multiple of `2π` to the phase argument. -/
theorem chirp_even_period (k : ℤ) (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) :
    phase (Real.pi * ((k+n : ℤ) : ℝ)^2 / (n : ℝ)) =
      phase (Real.pi * (k : ℝ)^2 / (n : ℝ)) := by
  obtain ⟨m, hm⟩ := he
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn' : (n : ℝ) = 2 * m := by exact_mod_cast hm
  have h : Real.pi * ((k+n : ℤ) : ℝ)^2 / (n : ℝ) =
      Real.pi * (k : ℝ)^2 / (n : ℝ) + ((k+m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hnR]
    rw [hn']
    ring
  rw [h, phase_add]
  have hf : phase (((k+m : ℤ) : ℝ) * (2 * Real.pi)) = 1 := by
    unfold phase
    have hx : Complex.I * (((k+m : ℤ) : ℝ) * (2*Real.pi) : ℝ) =
        ((k+m : ℤ) : ℂ) * (2*Real.pi*Complex.I) := by
      push_cast
      ring
    rw [hx, Complex.exp_int_mul_two_pi_mul_I]
  rw [hf, mul_one]

/-- Splitting one binned phase into the carrier, window and residual factors. -/
theorem binned_phase_split (γ center u ω : ℝ) :
    phase (γ * (center + u)) =
      phase (γ*center) * (phase (ω*u) * phase ((γ-ω)*u)) := by
  rw [← phase_add, ← phase_add]
  congr 1
  ring

/-- Per-term coefficient and phase perturbation budget for a finite exponential sum. -/
theorem sum_phase_error {α : Type*} (s : Finset α) (a b : α → ℂ) (θ η : α → ℝ) :
    ‖(∑ i ∈ s, a i * phase (θ i)) - (∑ i ∈ s, b i * phase (η i))‖ ≤
      ∑ i ∈ s, (‖a i - b i‖ + ‖b i‖ * |θ i - η i|) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [show a i * phase (θ i) - b i * phase (η i) =
    (a i - b i) * phase (θ i) + b i * (phase (θ i) - phase (η i)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_phase, mul_one]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (phase_lipschitz (θ i) (η i)) (norm_nonneg (b i)))

/-- Sharp Taylor tail bound with the `1/n!` factor:
`‖exp x - ∑_{m<n} x^m/m!‖ ≤ (‖x‖^n/n!) * exp ‖x‖`. -/
theorem exp_tail_factorial (x : ℂ) (n : ℕ) :
    ‖Complex.exp x - ∑ m ∈ range n, x^m/(m.factorial : ℂ)‖ ≤
      (‖x‖^n/(n.factorial : ℝ)) * Real.exp ‖x‖ := by
  rw [← CauSeq.lim_const (abv := norm) (∑ m ∈ range n, _),
    Complex.exp, sub_eq_add_neg, ← CauSeq.lim_neg, CauSeq.lim_add, ← Complex.lim_norm]
  refine CauSeq.lim_le (CauSeq.le_of_exists ⟨n, fun j hj => ?_⟩)
  change ‖(∑ m ∈ range j, x ^ m / m.factorial) - ∑ m ∈ range n, x ^ m / m.factorial‖ ≤ _
  rw [← sum_Ico_eq_sub _ hj]
  let A := ‖x‖^n / (n.factorial : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    ‖∑ m ∈ Ico n j, x^m/(m.factorial : ℂ)‖ ≤
      ∑ m ∈ Ico n j, ‖x^m/(m.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ico n j, A * (‖x‖^(m-n)/((m-n).factorial : ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hmn := (mem_Ico.1 hm).1
      have hfacZ : n.factorial * (m-n).factorial ≤ m.factorial := by
        have hdiv := Nat.factorial_mul_factorial_dvd_factorial_add n (m-n)
        rw [Nat.add_sub_of_le hmn] at hdiv
        exact Nat.le_of_dvd (Nat.factorial_pos _) hdiv
      have hfac : (n.factorial : ℝ) * ((m-n).factorial : ℝ) ≤ (m.factorial : ℝ) := by
        exact_mod_cast hfacZ
      rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast,
        show ‖x‖^m = ‖x‖^n * ‖x‖^(m-n) by rw [← pow_add, Nat.add_sub_of_le hmn]]
      dsimp [A]
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = A * ∑ m ∈ range (j-n), ‖x‖^m/(m.factorial : ℝ) := by
      rw [← mul_sum, sum_Ico_eq_sum_range]
      simp
    _ ≤ A * Real.exp ‖x‖ := by
      gcongr
      exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _

/-- Tenth-degree Taylor truncation of `phase` on `|x| ≤ 1.21`: the error is at most
`8e-6`. -/
theorem tenth_degree_phase_budget {x : ℝ} (hx : |x| ≤ 1.21) :
    ‖phase x - ∑ m ∈ range 10, (Complex.I * (x : ℂ))^m/(m.factorial : ℂ)‖ ≤ 8e-6 := by
  have hxnorm : ‖Complex.I * (x : ℂ)‖ ≤ 1.21 := by
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hlog4 : (1.21 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hexp : Real.exp ‖Complex.I * (x : ℂ)‖ ≤ 4 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_le_exp.2 (hxnorm.trans hlog4)
  unfold phase
  refine (exp_tail_factorial (Complex.I * (x : ℂ)) 10).trans ?_
  calc
    (‖Complex.I * (x : ℂ)‖^10 / ((10 : ℕ).factorial : ℝ)) * Real.exp ‖Complex.I * (x : ℂ)‖
      ≤ ((1.21 : ℝ)^10 / ((10 : ℕ).factorial : ℝ)) * 4 := by
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxnorm 10)
        (by positivity)) hexp (by positivity) (by positivity)
    _ ≤ 8e-6 := by norm_num [Nat.factorial]

/-- Weighted phase-shift budget: moving every phase by at most `ε`, with total coefficient
mass at most `M`, changes the sum by at most `M * ε`. -/
theorem weighted_phase_shift {α : Type*} (s : Finset α) (a : α → ℂ)
    (θ η : α → ℝ) (ε M : ℝ)
    (hε : 0 ≤ ε) (hθ : ∀ i ∈ s, |θ i - η i| ≤ ε) (hM : ∑ i ∈ s, ‖a i‖ ≤ M) :
    ‖(∑ i ∈ s, a i * phase (θ i)) - (∑ i ∈ s, a i * phase (η i))‖ ≤ M * ε := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ s, ‖a i * phase (θ i) - a i * phase (η i)‖
      ≤ ∑ i ∈ s, ‖a i‖ * ε := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, Complex.norm_mul]
      exact mul_le_mul_of_nonneg_left ((phase_lipschitz _ _).trans (hθ i hi)) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖a i‖) * ε := by rw [sum_mul]
    _ ≤ M * ε := mul_le_mul_of_nonneg_right hM hε

/-- Weighted tenth-degree Taylor budget: replacing every phase by its degree-`10` Taylor
polynomial on `|θ i| ≤ 1.21` changes the sum by at most `M * 8e-6`. -/
theorem weighted_phase_taylor {α : Type*} (s : Finset α) (a : α → ℂ)
    (θ : α → ℝ) (M : ℝ) (hAngle : ∀ i ∈ s, |θ i| ≤ 1.21)
    (hMass : ∑ i ∈ s, ‖a i‖ ≤ M) :
    ‖(∑ i ∈ s, a i * phase (θ i)) -
      (∑ i ∈ s, a i * (∑ m ∈ range 10,
        (Complex.I * (θ i : ℂ))^m/(m.factorial : ℂ)))‖ ≤ M * 8e-6 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ‖a i‖ * (8e-6 : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, Complex.norm_mul]
      exact mul_le_mul_of_nonneg_left (tenth_degree_phase_budget (hAngle i hi)) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖a i‖) * 8e-6 := by rw [sum_mul]
    _ ≤ M * 8e-6 := mul_le_mul_of_nonneg_right hMass (by norm_num)

end GoldbachCircleToolkit.PhasePerturbation
