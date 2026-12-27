/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Extract the coefficient of degree N in a product of two sparse polynomials
by sampling at M roots of unity. The padding bound is on pair sums, so the
two supports may have different sizes. Each frequency block uses divisor M.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

open Finset
namespace GoldbachCircleToolkit.PaddedPairFourierKit

/-- The root with argument 2π/M for positive M. -/
noncomputable def root (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

/-- Evaluate the polynomial with coefficients f on X at the k-th root sample. -/
noncomputable def transform (M : ℕ) (X : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ X, f i * (root M ^ i) ^ k

/-- The contribution of K to the coefficient of degree N. -/
noncomputable def block (M N : ℕ) (X Y : Finset ℕ) (f g : ℕ → ℂ) (K : Finset ℕ) : ℂ :=
  (∑ k ∈ K, transform M X f k * transform M Y g k / (root M ^ N) ^ k) / M

/-- Ordered pairs from X and Y with sum N. -/
def pairs (N : ℕ) (X Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun p => p.1 + p.2 = N

variable {M N n : ℕ} {X Y K : Finset ℕ}

theorem root_pow_eq_one_iff (hM : 0 < M) (n : ℕ) : root M ^ n = 1 ↔ M ∣ n := by
  rw [root, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (n : ℂ)]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hM.ne'

/-- A complete period distinguishes any two exponents in the padded range. -/
theorem orthogonality (hN : N < M) (hn : n < M) :
    ∑ k ∈ range M, (root M ^ n / root M ^ N) ^ k = if n = N then (M : ℂ) else 0 := by
  have pos : 0 < M := Nat.zero_lt_of_lt hN
  have nz : root M ≠ 0 := Complex.exp_ne_zero _
  have distinct {i j : ℕ} (lt : i < j) (hj : j < M) : root M ^ i ≠ root M ^ j := by
    intro eq
    have one : root M ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i nz)
      rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, eq]
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((root_pow_eq_one_iff pos _).mp one)
    exact (not_lt_of_ge le) (lt_of_le_of_lt (Nat.sub_le j i) hj)
  by_cases he : n = N
  · simp [he, div_self (pow_ne_zero N nz)]
  · have diff : root M ^ n / root M ^ N ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (pow_ne_zero N nz)]
      exact (lt_or_gt_of_ne he).elim (fun h => distinct h hN) (fun h => (distinct h hn).symm)
    have period := (root_pow_eq_one_iff pos M).mpr (dvd_refl M)
    rw [geom_sum_eq diff, div_pow, pow_right_comm (root M) n M, pow_right_comm (root M) N M,
      period, one_pow, one_pow, div_one, sub_self, zero_div, ite_eq_right he]

/-- The full frequency block extracts the sum of the products of the two weights. -/
theorem weighted_pairs (hN : N < M) (pad : ∀ i ∈ X, ∀ j ∈ Y, i + j < M)
    (f g : ℕ → ℂ) :
    block M N X Y f g (range M) = ∑ p ∈ pairs N X Y, f p.1 * g p.2 := by
  have expand (k : ℕ) :
      transform M X f k * transform M Y g k / (root M ^ N) ^ k =
        ∑ p ∈ X ×ˢ Y, f p.1 * g p.2 * (root M ^ (p.1 + p.2) / root M ^ N) ^ k := by
    unfold transform
    rw [sum_product, div_eq_mul_inv, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [pow_add, div_pow, mul_pow]
    ring
  have nz : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hN))
  unfold block pairs
  rw [div_eq_iff nz, sum_filter, sum_mul]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi, hj⟩ := mem_product.mp hp
  rw [← mul_sum, orthogonality hN (pad _ hi _ hj)]
  split <;> simp

/-- A frequency subset and its complement recover the same coefficient together. -/
theorem split_pairs (hN : N < M) (pad : ∀ i ∈ X, ∀ j ∈ Y, i + j < M)
    (f g : ℕ → ℂ) (hK : K ⊆ range M) :
    block M N X Y f g K + block M N X Y f g (range M \ K) =
      ∑ p ∈ pairs N X Y, f p.1 * g p.2 := by
  rw [← weighted_pairs hN pad]
  unfold block
  rw [← add_div, add_comm, sum_sdiff hK]

/-- Unit weights count ordered representations, including diagonal pairs once. -/
theorem pair_count (hN : N < M) (pad : ∀ i ∈ X, ∀ j ∈ Y, i + j < M) :
    block M N X Y (fun _ => 1) (fun _ => 1) (range M) = ((pairs N X Y).card : ℂ) := by
  rw [weighted_pairs hN pad]
  simp

end GoldbachCircleToolkit.PaddedPairFourierKit
