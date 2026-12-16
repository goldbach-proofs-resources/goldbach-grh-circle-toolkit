/-
Elementary Mertens-type estimates for the logarithm and the von Mangoldt function.
No input from the prime number theorem is used anywhere: the only Chebyshev input is the
elementary bound `ψ x ≤ (log 4 + 4) * x` from the standard library.

Contents:
  - `integral_log_le`: the integral of the logarithm over `a..b` is at most `log b * (b - a)`.
  - `sum_log_eq_sum_mangoldt`: `∑ n ≤ x, log n = ∑ d ≤ x, Λ d * ⌊x / d⌋`.
  - `sum_mangoldt_div_ge`, `sum_mangoldt_div_le`, `sum_mangoldt_div_eq_log`: the initial
    segment sum of `Λ d / d` lies in `[log x - 2, log x + log 4 + 4]`.
  - `E₁`, `E₁_summable`, `E₁_le`: the prime series `∑ log p / (p (p - 1))` converges and is
    at most `(5 log 2 + 3) / 4`.
  - `sum_log_prime_div_ge`, `sum_log_prime_div_le`, `sum_log_prime_div_eq_log`: Mertens'
    second theorem for `∑ log p / p`, with the constant `log 4 + 4`.
  - `deriv_log_log`, `integral_one_div_mul_log`, `sum_div_log_eq`, `integrable_const_div_mul_log_sq`,
    `integ_div_mul_log_sq`: partial summation against `1 / log n` and the tail integral of
    `c / (t * log t ^ 2)`.

Attribution: the statements and the proofs are adapted from
`PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean` of `AlexKontorovich/PrimeNumberTheoremAnd`
(Apache License 2.0), as carried by `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e` (file `lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean`).
The identifier `E₁` is kept from that source; the error terms `E₁Λ` and `E₁p` are inlined.
-/
import Mathlib

open scoped BigOperators
open Real Filter Finset Topology
open ArithmeticFunction hiding log

namespace GoldbachCircleToolkit.MertensElementary

/-! ### The integral of the logarithm -/

/-- For `1 ≤ a ≤ b` the integral of `log` over `a..b` is at most `log b * (b - a)`. -/
theorem integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Real.log t ≤ Real.log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖Real.log t‖ ≤ Real.log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [Real.norm_of_nonneg <| Real.log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← Real.norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-! ### The logarithm as a von Mangoldt average -/

/-- The initial segment sum of `log n` is the von Mangoldt average
`∑ d ≤ x, Λ d * ⌊x / d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, Real.log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-! ### The initial segment sum of `Λ d / d` -/

/-- Lower bound: `∑_{d ≤ x} Λ d / d ≥ log x - 2`. -/
theorem sum_mangoldt_div_ge {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 2 ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h : x * (Real.log x - 2) ≤ x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d := by
    calc x * (Real.log x - 2) = x * Real.log x - 2 * x := by ring
      _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ :=
        sum_log_eq_sum_mangoldt ▸ Real.le_sum_log' hx
      _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
        gcongr
        exact Nat.floor_le (div_nonneg hx0.le (Nat.cast_nonneg d))
      _ = x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
  exact le_of_mul_le_mul_left h hx0

/-- Upper bound: `∑_{d ≤ x} Λ d / d ≤ log x + log 4 + 4`, through the elementary Chebyshev
bound `ψ x ≤ (log 4 + 4) * x`. -/
theorem sum_mangoldt_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ Real.log x + Real.log 4 + 4 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h : x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (Real.log x + Real.log 4 + 4) := by
    calc x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
          gcongr
          exact (Nat.lt_floor_add_one (x / d)).le
      _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, Real.log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
          simp_rw [mul_add, mul_one]
          rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
      _ ≤ x * Real.log x + (Real.log 4 + 4) * x := by
          gcongr
          · exact Real.sum_log_le' hx
          · exact Chebyshev.psi_le_const_mul_self hx0.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h hx0

/-- Elementary Mertens bound: `|∑_{d ≤ x} Λ d / d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d - Real.log x| ≤ Real.log 4 + 4 := by
  rw [abs_le']
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  constructor
  · linarith [sum_mangoldt_div_le hx]
  · linarith [sum_mangoldt_div_ge hx, h4]

/-! ### The prime series `∑ log p / (p (p - 1))` -/

/-- The prime series `E₁ = ∑' p, log p / (p (p - 1))`, the total weight of the higher prime
powers in `∑ Λ d / d`. -/
noncomputable def E₁ : ℝ :=
  ∑' p : ℕ, if p.Prime then Real.log p / (p * (p - 1)) else 0

/-- Every term of the prime series `E₁` is nonnegative. -/
theorem E₁_summand_nonneg (p : ℕ) :
    0 ≤ if p.Prime then Real.log p / (p * (p - 1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

/-- The prime series `E₁` converges.  The comparison series is `4 / n ^ (3 / 2)`, so the only
input is the elementary bound `log n ≤ n ^ (1 / 2) / (1 / 2)`. -/
theorem E₁_summable : Summable (fun p : ℕ => if p.Prime then Real.log p / (p * (p - 1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 : ℝ) / 2)).const_div
    4 |>.of_nonneg_of_le E₁_summand_nonneg fun n => ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2 / 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

/-- The prime series `E₁` is nonnegative. -/
theorem E₁_nonneg : 0 ≤ E₁ := tsum_nonneg E₁_summand_nonneg

private theorem antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ Real.log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
      deriv_comp_add_const, Real.deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← Real.log_rpow (by linarith), ← Real.log_exp 1, Real.rpow_ofNat]
    gcongr
    nlinarith [Real.exp_one_lt_three]

private theorem log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ Real.log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦ div_nonneg (Real.log_nonneg (by simp_all; linarith)) (by positivity)

private theorem log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-Real.log (t + 2) - 1) / (t + 2)) (Real.log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-Real.log t - 1) / t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _ _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (Real.hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private theorem tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-Real.log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-Real.log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -Real.log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    ext; ring

private theorem integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ Real.log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg
    tendsto_antideriv_log_div_sq

private theorem integral_log_div_sq :
    ∫ t in Set.Ioi 0, Real.log (t + 2) / (t + 2) ^ 2 = (Real.log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg
    tendsto_antideriv_log_div_sq]
  ring_nf

private theorem summable_log_div_sq :
    Summable (fun (n : ℕ) ↦ Real.log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ Real.log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n) by
    convert! summable_nat_add_iff 1 |>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq
    log_div_sq_nonneg

private theorem sum_log_div_sq_le :
    ∑' (n : ℕ), Real.log (n + 3) / (n + 3) ^ 2 ≤ (Real.log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ Real.log (n + 2) / (n + 2) ^ 2)
  calc
    _ = ∑' (n : ℕ), g (n + 1 : ℕ) := by
      unfold g
      congr
      push_cast
      ring_nf
    _ ≤ ∫ x in Set.Ioi 0, g x := by
      exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq
        log_div_sq_nonneg
    _ = _ := by
      exact integral_log_div_sq

/-- An explicit upper bound for the prime series: `E₁ ≤ (5 log 2 + 3) / 4`. -/
theorem E₁_le : E₁ ≤ (5 * Real.log 2 + 3) / 4 := by
  unfold E₁
  calc
    _ = Real.log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then
        Real.log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
      rw [← E₁_summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
      simp [Nat.prime_two]
      ring_nf
  _ ≤ Real.log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (Real.log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3 |>.mpr E₁_summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact Real.log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by grind)) (by positivity))
  _ = Real.log 2 / 2 + (3 / 2) * ∑' (n : ℕ), Real.log (n + 3) / (n + 3) ^ 2 := by
      rw [tsum_mul_left]
  _ ≤ _ := by
      grw [sum_log_div_sq_le]
      ring_nf
      rfl

/-! ### Mertens' second theorem for primes -/

/-- The von Mangoldt sum `∑ Λ d / d` is at most the prime sum `∑ log p / p` plus the
prime series `E₁`: the higher prime powers are bounded by `E₁`. -/
theorem sum_mangoldt_div_le_sum_log_prime_div_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤
      (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p) + E₁ := by
  unfold E₁
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter,
    Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
    _ = ∑ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with p.Prime, Real.log p / (p ^ k : ℕ) := by
      refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
      rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
    _ ≤ ∑ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / (p ^ k : ℕ) := by
      gcongr with k hk
      apply rpow_le_self_of_one_le hx
      simp only [mem_Icc] at hk
      exact div_le_one₀ (by norm_cast; linarith) |>.mpr (mod_cast hk.1)
    _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊Real.log x / Real.log 2⌋₊),
        ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / (p ^ k : ℕ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · gcongr
        exact le_max_right ..
      · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
    _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (Real.log p / p) +
        ∑ k ∈ Ioc 1 (max 1 ⌊Real.log x / Real.log 2⌋₊),
          ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / (p ^ k : ℕ) := by
      rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
      simp
    _ ≤ _ := by
      gcongr
      rw [sum_comm]
      conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
      simp_rw [← mul_sum]
      calc
        _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / (p * (p - 1)) := by
          gcongr with p hp
          simp only [mem_filter, mem_Ioc] at hp
          conv => rhs; rw [← mul_one_div]
          gcongr
          rw [(by rfl : Ioc 1 (max 1 ⌊Real.log x / Real.log 2⌋₊) =
            Ico 2 (max 1 ⌊Real.log x / Real.log 2⌋₊ + 1))]
          grw [geom_sum_Ico_le_of_lt_one (by simp)]
          · apply le_of_eq
            have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
            field
          · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
        _ ≤ _ := by
          rw [sum_filter]
          exact E₁_summable.sum_le_tsum _ fun p _ ↦ E₁_summand_nonneg p

/-- The prime sum `∑_{p ≤ x} log p / p` is at most the von Mangoldt sum `∑ Λ d / d`. -/
theorem sum_log_prime_div_le_vonMangoldt {x : ℝ} :
    (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p) ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d := by
  rw [sum_filter]
  gcongr with p _
  split_ifs with hp
  · simp [vonMangoldt_apply_prime hp]
  · have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

/-- Upper bound: `∑_{p ≤ x} log p / p ≤ log x + log 4 + 4`. -/
theorem sum_log_prime_div_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p) ≤ Real.log x + Real.log 4 + 4 := by
  linarith [sum_log_prime_div_le_vonMangoldt (x := x), sum_mangoldt_div_le hx]

/-- Lower bound: `∑_{p ≤ x} log p / p ≥ log x - 2 - E₁`. -/
theorem sum_log_prime_div_ge {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 2 - E₁ ≤ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p) := by
  linarith [sum_mangoldt_div_le_sum_log_prime_div_add_E₁ hx, sum_mangoldt_div_ge hx]

/-- Mertens' second theorem, elementary form: `|∑_{p ≤ x} log p / p - log x| ≤ log 4 + 4`. -/
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p) - Real.log x| ≤ Real.log 4 + 4 := by
  rw [abs_le']
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow (by norm_num)]; norm_num
  have hE := E₁_le
  have hge := sum_log_prime_div_ge hx
  have hle := sum_log_prime_div_le hx
  rw [h4]
  constructor
  · linarith
  · linarith

/-! ### Partial summation against the logarithm -/

/-- The derivative of `log ∘ log` is `1 / (x * log x)`. -/
theorem deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ Real.log (Real.log t)) x = 1 / (x * Real.log x) := by
  rw [deriv.log (Real.differentiableAt_log (by linarith)) (by simp; grind), Real.deriv_log]
  field

/-- The integral of `1 / (t * log t)` over `2..x` is `log (log x) - log (log 2)`. -/
theorem integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * Real.log t) = Real.log (Real.log x) - Real.log (Real.log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ Real.log (Real.log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * Real.log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : Real.log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

private theorem sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x)
    (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simp [hf]

private theorem sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x)
    (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith : (0 : ℕ) ≤ x)]
  simp [hf0]

/-- Partial summation of `f n / log n` against the initial segment sums of `f`: the
     logarithm-weighted sum splits into a boundary term and the integral of `∑_{n ≤ t} f n`
     over `t * log t ^ 2`. -/
theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / Real.log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / Real.log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * Real.log t ^ 2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (Real.log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (Real.log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [Real.deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [Real.deriv_inv_log]
    have : Real.log t ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

/-- `c / (t * log t ^ 2)` is integrable on the tail `t > x` when `x ≥ 2`. -/
theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * Real.log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_
    (Real.tendsto_log_atTop.inv_tendsto_atTop.neg)
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : Real.log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(Real.log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [Real.deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

/-- The tail integral of `c / (t * log t ^ 2)` is `c / log x` when `x ≥ 2`. -/
theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * Real.log t ^ 2) = c / Real.log x := by
  convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ -c / Real.log x) ?_
    (integrable_const_div_mul_log_sq c hx) ?_ using 1
  · grind
  · intro t ht; simp at ht
    convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (Real.hasDerivAt_log (by linarith)) ?_ using 1
    · grind
    simp; grind
  convert! Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
  simp

end GoldbachCircleToolkit.MertensElementary
