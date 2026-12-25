import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered Möbius moments

The centered divisor sum of degree `k` uses the weight
`μ(d) * (log (n/d) - log d)^k`. Multiplication of arithmetic functions
in this file means Dirichlet convolution.

* `moment_succ` gives a recurrence with only even logarithmic powers.
* `pow_vonMangoldt_le_moment` bounds a convolution power from above.
* `moment_four_sub_coprime` computes the fourth-order correction on
  products of two coprime integers greater than one.

The proofs use finite sums. For the classical uncentered recurrence see
E. Bombieri, On twin almost primes (1975), §1. For convolution powers see
Y. Ihara, On M-functions closely related to the distribution of L'/L-values
(2008), §3.8. Implementation by ll3me with OpenAI Codex assistance.
Released under the Apache 2.0 license.
-/

namespace GoldbachCircleToolkit.CenteredMobiusMoment

noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The centered Möbius moment. The two factors in each ordered pair
are the divisor and its complementary divisor. -/
def moment (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => ∑ t ∈ n.divisorsAntidiagonal,
      (μ t.1 : ℝ) * (Real.log t.2 - Real.log t.1) ^ k, by simp⟩

/-- Pointwise product of the von Mangoldt function with a logarithmic power. -/
def logMangoldt (j : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => Λ n * Real.log n ^ j, by simp⟩

theorem logMangoldt_apply (j n : ℕ) :
    logMangoldt j n = Λ n * Real.log n ^ j := rfl

theorem logMangoldt_zero : logMangoldt 0 = Λ := by
  ext n
  simp [logMangoldt_apply]

private theorem moment_pairs (k n : ℕ) :
    moment k n = ∑ t ∈ n.divisorsAntidiagonal,
      (μ t.1 : ℝ) * (Real.log t.2 - Real.log t.1) ^ k := rfl

/-- Usual single-divisor formula, including the empty sum at zero. -/
theorem moment_apply (k n : ℕ) :
    moment k n = ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log n - 2 * Real.log d) ^ k := by
  rw [moment_pairs, Nat.sum_divisorsAntidiagonal
    (fun d m => (μ d : ℝ) * (Real.log m - Real.log d) ^ k)]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
  rw [Nat.cast_div hdn (Nat.cast_ne_zero.mpr hd0),
    Real.log_div (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hd0)]
  ring

theorem moment_zero : moment 0 = 1 := by
  ext n
  have h := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R := ℝ)) n
  simpa only [moment_apply, pow_zero, mul_one, coe_mul_zeta_apply, intCoe_apply] using h

private theorem mu_mul_mangoldt (n : ℕ) :
    ((μ : ArithmeticFunction ℝ) * Λ) n = -((μ n : ℝ) * Real.log n) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => (μ d : ℝ) * Real.log d, by simp⟩
  have h : f * ζ = -Λ := by
    ext m
    rw [coe_mul_zeta_apply]
    exact sum_moebius_mul_log_eq
  have g : (μ : ArithmeticFunction ℝ) * Λ = -f := by
    calc
      _ = (μ : ArithmeticFunction ℝ) * -(f * ζ) := by rw [h, neg_neg]
      _ = -f := by
        rw [mul_neg, mul_comm _ (f * ζ), mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  rw [g]
  rfl

private theorem flip_sum (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ n.divisorsAntidiagonal, F t.1 t.2) =
      ∑ t ∈ n.divisorsAntidiagonal, F t.2 t.1 := by
  conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal, sum_map]
  rfl

/-- Regroup an ordered triple by moving the second factor to the outside. -/
private theorem regroup_left (n : ℕ) (f g : ArithmeticFunction ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ n.divisorsAntidiagonal, (f * g) t.1 * F t.1 t.2) =
      ∑ t ∈ n.divisorsAntidiagonal, ∑ s ∈ t.1.divisorsAntidiagonal,
        f s.1 * g t.2 * F (s.1 * t.2) s.2 := by
  simp only [ArithmeticFunction.mul_apply, sum_mul, sum_sigma']
  let S := n.divisorsAntidiagonal.sigma (fun t => t.1.divisorsAntidiagonal)
  let flip : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    fun t => ⟨(t.2.1 * t.1.2, t.2.2), (t.2.1, t.1.2)⟩
  have mem : ∀ t ∈ S, flip t ∈ S := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [S, mem_sigma, Nat.mem_divisorsAntidiagonal] at ht
    rcases ht with ⟨⟨h, hn⟩, he, _⟩
    change c * d = a at he
    subst a
    have eq : c * b * d = n := by rw [mul_right_comm, h]
    have hcb : c * b ≠ 0 := fun h0 => hn (by rw [← eq, h0, zero_mul])
    exact mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨eq, hn⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hcb⟩⟩
  have inv : ∀ t ∈ S, flip (flip t) = t := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    have he : c * d = a := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ht).2).1
    subst a
    rfl
  refine sum_nbij' flip flip mem mem inv inv ?_
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
  have he : c * d = a := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ht).2).1
  subst a
  rfl

private theorem regroup_right (n : ℕ) (f g : ArithmeticFunction ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ n.divisorsAntidiagonal, (f * g) t.2 * F t.1 t.2) =
      ∑ t ∈ n.divisorsAntidiagonal, ∑ s ∈ t.1.divisorsAntidiagonal,
        f s.2 * g t.2 * F s.1 (s.2 * t.2) := by
  rw [flip_sum n (fun a b => (f * g) b * F a b),
    regroup_left n f g (fun a b => F b a)]
  exact sum_congr rfl fun t _ =>
    flip_sum t.1 (fun a b => f a * g t.2 * F b (a * t.2))

private theorem even_binomial (k : ℕ) (a b : ℝ) :
    (a + b) ^ k + (a - b) ^ k =
      2 * ∑ j ∈ range (k + 1) with Even j, (k.choose j : ℝ) * a ^ (k - j) * b ^ j := by
  rw [add_comm a b, show a - b = -b + a by ring, add_pow, add_pow,
    ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  by_cases hj : Even j
  · rw [ite_eq_left hj, hj.neg_one_pow]
    ring
  · rw [ite_eq_right hj, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
    ring

private theorem split_moment (k n : ℕ) :
    moment (k + 1) n =
      (∑ t ∈ n.divisorsAntidiagonal,
        ((μ : ArithmeticFunction ℝ) * Λ) t.1 *
          (Real.log t.2 - Real.log t.1) ^ k) +
      ∑ t ∈ n.divisorsAntidiagonal,
        ((ζ : ArithmeticFunction ℝ) * Λ) t.2 *
          ((μ t.1 : ℝ) * (Real.log t.2 - Real.log t.1) ^ k) := by
  rw [moment_pairs, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [mu_mul_mangoldt, zeta_mul_vonMangoldt, log_apply, pow_succ]
  ring

private theorem pair_nonzero {n : ℕ} {s : ℕ × ℕ} (hs : s ∈ n.divisorsAntidiagonal) :
    s.1 ≠ 0 ∧ s.2 ≠ 0 := by
  obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hs
  exact mul_ne_zero_iff.mp (h ▸ hn : s.1 * s.2 ≠ 0)

/-- Splitting off a factor on opposite sides shifts the centered logarithm
by opposite amounts. Both expansions use the same ordered triple. -/
private theorem regroup_moment (k n : ℕ) :
    moment (k + 1) n =
      ∑ t ∈ n.divisorsAntidiagonal, ∑ s ∈ t.1.divisorsAntidiagonal,
        (μ s.1 : ℝ) * Λ t.2 *
          (((Real.log s.2 - Real.log s.1) + Real.log t.2) ^ k +
           ((Real.log s.2 - Real.log s.1) - Real.log t.2) ^ k) := by
  rw [split_moment, regroup_left n μ Λ (fun d m => (Real.log m - Real.log d) ^ k),
    regroup_right n ζ Λ (fun d m => (μ d : ℝ) * (Real.log m - Real.log d) ^ k),
    ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hd, hm⟩ := pair_nonzero hs
  have hb := (pair_nonzero ht).2
  rw [intCoe_apply, natCoe_apply, zeta_apply, ite_eq_right hm, Nat.cast_one,
    Nat.cast_mul, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hb),
    Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hb)]
  rw [show Real.log s.2 - (Real.log s.1 + Real.log t.2) =
        Real.log s.2 - Real.log s.1 - Real.log t.2 by ring,
      show Real.log s.2 + Real.log t.2 - Real.log s.1 =
        Real.log s.2 - Real.log s.1 + Real.log t.2 by ring]
  ring

/-- A recurrence for all centered moments. The even indices arise from
the two possible signs of the logarithm of the extracted factor. -/
theorem moment_succ (k n : ℕ) :
    moment (k + 1) n =
      2 * ∑ j ∈ range (k + 1) with Even j,
        (k.choose j : ℝ) * (moment (k - j) * logMangoldt j) n := by
  rw [regroup_moment]
  simp only [even_binomial, ArithmeticFunction.mul_apply, moment_pairs,
    logMangoldt_apply, sum_mul, mul_sum]
  conv_rhs =>
    rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs =>
    rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem lambda_pow_nonneg (k n : ℕ) : 0 ≤ (Λ ^ k) n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    exact sum_nonneg fun t _ => mul_nonneg (ih _) vonMangoldt_nonneg

private theorem logMangoldt_nonneg (j n : ℕ) : 0 ≤ logMangoldt j n := by
  rw [logMangoldt_apply]
  rcases n with _ | n
  · simp
  · exact mul_nonneg vonMangoldt_nonneg (pow_nonneg (Real.log_nonneg (by simp)) j)

/-- Keeping only the index zero in the recurrence gives a pointwise
lower bound by a Dirichlet convolution power in every degree. -/
theorem pow_vonMangoldt_le_moment (k n : ℕ) :
    (2 : ℝ) ^ k * (Λ ^ k) n ≤ moment k n := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    cases k with
    | zero => simp [moment_zero]
    | succ k =>
      rw [moment_succ]
      have hterm : ∀ j ∈ (range (k + 1)).filter Even,
          0 ≤ (k.choose j : ℝ) * (moment (k - j) * logMangoldt j) n := by
        intro j _
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        rw [ArithmeticFunction.mul_apply]
        refine sum_nonneg fun t _ => mul_nonneg ?_ (logMangoldt_nonneg _ _)
        exact le_trans (mul_nonneg (by positivity) (lambda_pow_nonneg _ _))
          (ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j)) t.1)
      have hzero : 0 ∈ (range (k + 1)).filter Even := by simp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum hterm hzero)
        (by norm_num : (0 : ℝ) ≤ 2))
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, logMangoldt_zero,
        pow_succ, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih k k.lt_succ_self t.1) vonMangoldt_nonneg

private theorem scale_eval (c : ℝ) (a : ArithmeticFunction ℝ) (n : ℕ) :
    (c • a) n = c * a n := rfl

private theorem scale_mul (c : ℝ) (a b : ArithmeticFunction ℝ) :
    (c • a) * b = c • (a * b) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, scale_eval, mul_sum, mul_assoc]

private theorem moment_one : moment 1 = (2 : ℝ) • Λ := by
  ext n
  have h : (range (0 + 1)).filter Even = {0} := by decide
  rw [moment_succ 0, h, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, moment_zero, one_mul, logMangoldt_zero, scale_eval]

private theorem moment_two : moment 2 = (4 : ℝ) • (Λ ^ 2) := by
  ext n
  have h : (range (1 + 1)).filter Even = {0} := by decide
  rw [moment_succ 1, h, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, moment_one, logMangoldt_zero, scale_mul, pow_two,
    scale_eval, scale_eval]
  ring

private theorem moment_three : moment 3 = (8 : ℝ) • (Λ ^ 3) + (2 : ℝ) • logMangoldt 2 := by
  ext n
  have h : (range (2 + 1)).filter Even = {0, 2} := by decide
  rw [moment_succ 2, h, sum_insert (by decide : 0 ∉ ({2} : Finset ℕ)), sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, logMangoldt_zero, moment_two,
    scale_mul, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, moment_zero, one_mul,
    show Λ ^ 3 = Λ ^ 2 * Λ from pow_succ _ 2]
  simp only [scale_eval, add_apply]
  ring

/-- At order four only one logarithmically weighted convolution survives
in addition to the ordinary fourth convolution power. -/
theorem moment_four (n : ℕ) :
    moment 4 n = 16 * ((Λ ^ 4) n + (Λ * logMangoldt 2) n) := by
  have h : (range (3 + 1)).filter Even = {0, 2} := by decide
  rw [moment_succ 3, h, sum_insert (by decide : 0 ∉ ({2} : Finset ℕ)), sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, logMangoldt_zero,
    moment_three, add_mul, scale_mul, scale_mul, mul_comm (logMangoldt 2) Λ,
    show Nat.choose 3 2 = 3 by decide, show 3 - 2 = (1 : ℕ) by decide, moment_one,
    scale_mul, show Λ ^ 4 = Λ ^ 3 * Λ from pow_succ _ 3]
  simp only [scale_eval, add_apply]
  push_cast
  ring

private theorem pair_of_prime_powers {x y a b : ℕ}
    (hx : 1 < x) (hy : 1 < y) (hxy : x.Coprime y)
    (ha : IsPrimePow a) (hb : IsPrimePow b) (hab : a * b = x * y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have choose_side : ∀ x y : ℕ, 1 < y → x.Coprime y → a ∣ x → a * b = x * y →
      a = x ∧ b = y := by
    intro u v hv huv hau heq
    have hva := Nat.Coprime.of_dvd_right hau huv.symm
    have hvb : v ∣ b := hva.dvd_of_dvd_mul_left (by rw [heq]; exact dvd_mul_left v u)
    have hbv : b ∣ v := by
      rcases (huv.isPrimePow_dvd_mul hb).mp
          (show b ∣ u * v by rw [← heq]; exact dvd_mul_left b a) with h | h
      · exact False.elim (hv.ne' (Nat.eq_one_of_dvd_coprimes huv (hvb.trans h) (dvd_refl v)))
      · exact h
    have he := Nat.dvd_antisymm hbv hvb
    rw [he] at heq
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) heq, he⟩
  rcases (hxy.isPrimePow_dvd_mul ha).mp
      (show a ∣ x * y by rw [← hab]; exact dvd_mul_right a b) with had | had
  · exact Or.inl (choose_side x y hy hxy had hab)
  · exact Or.inr (choose_side y x hx hxy.symm had (hab.trans (mul_comm x y)))

/-- For a coprime product of two nonunits, the only possible contributing
ordered factorizations of two prime powers are the two given orientations. -/
theorem logMangoldt_convolution_coprime (j x y : ℕ) (hx : 1 < x) (hy : 1 < y)
    (hxy : x.Coprime y) :
    (Λ * logMangoldt j) (x * y) =
      Λ x * Λ y * (Real.log x ^ j + Real.log y ^ j) := by
  have hne : x ≠ y := by
    rintro rfl
    exact hx.ne' (Nat.eq_one_of_dvd_coprimes hxy (dvd_refl x) (dvd_refl x))
  have hp : x * y ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hs : ({(x, y), (y, x)} : Finset (ℕ × ℕ)) ⊆ (x * y).divisorsAntidiagonal := by
    simp [Finset.insert_subset_iff, Nat.mem_divisorsAntidiagonal, hp, mul_comm y x]
  rw [ArithmeticFunction.mul_apply, ← sum_subset hs]
  · rw [sum_insert (by simp [hne]), sum_singleton]
    simp only [logMangoldt_apply]
    ring
  · rintro ⟨a, b⟩ h hnot
    change Λ a * logMangoldt j b = 0
    rw [logMangoldt_apply]
    by_cases ha : IsPrimePow a
    · by_cases hb : IsPrimePow b
      · have he := pair_of_prime_powers hx hy hxy ha hb (Nat.mem_divisorsAntidiagonal.mp h).1
        exact False.elim (hnot (by simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using he))
      · rw [vonMangoldt_eq_zero_iff.mpr hb, zero_mul, mul_zero]
    · rw [vonMangoldt_eq_zero_iff.mpr ha, zero_mul]

/-- Exact fourth-order correction at the product of two coprime nonunits. -/
theorem moment_four_sub_coprime (x y : ℕ) (hx : 1 < x) (hy : 1 < y) (hxy : x.Coprime y) :
    moment 4 (x * y) - 16 * (Λ ^ 4) (x * y) =
      16 * Λ x * Λ y * (Real.log x ^ 2 + Real.log y ^ 2) := by
  rw [moment_four, logMangoldt_convolution_coprime 2 x y hx hy hxy]
  ring

/-- Strictness of the fourth-order bound detects a pair of prime powers.
No squarefreeness assumption is involved. -/
theorem moment_four_strict_iff (x y : ℕ) (hx : 1 < x) (hy : 1 < y) (hxy : x.Coprime y) :
    16 * (Λ ^ 4) (x * y) < moment 4 (x * y) ↔ IsPrimePow x ∧ IsPrimePow y := by
  rw [← sub_pos, moment_four_sub_coprime x y hx hy hxy]
  constructor
  · intro h
    constructor
    · by_contra hnx
      rw [vonMangoldt_eq_zero_iff.mpr hnx] at h
      simp at h
    · by_contra hny
      rw [vonMangoldt_eq_zero_iff.mpr hny] at h
      simp at h
  · rintro ⟨hpx, hpy⟩
    have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
    have hsum := add_pos_of_pos_of_nonneg (pow_pos hlog 2) (sq_nonneg (Real.log y))
    exact mul_pos (mul_pos (mul_pos (by norm_num) (vonMangoldt_pos_iff.mpr hpx))
      (vonMangoldt_pos_iff.mpr hpy)) hsum

end

end GoldbachCircleToolkit.CenteredMobiusMoment
