/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear DNN Spectral Dual, Gershgorin Bounds, and Main-Lobe Collisions

Pure-Mathlib formalization of:
1. `dnn_dual_quadratic_le`: spectral / doubly-nonnegative (`DNN`) dual quadratic form bound
   with nonnegative slack `S` and nonnegative vector `a`.
2. `gershgorin_sym_quadratic_le` & `gershgorin_diag_dominant_le`: symmetric Gershgorin
   row-sum spectral bounds (both absolute and diagonal-preserving forms).
3. `smooth_mainLobe_ratio_eq` & `smooth_mainLobe_gcd_ratio_eq`: exact ratio uniqueness
   for `k₁ * p₂ = k₂ * p₁`.
4. `mainLobe_near_collision_card_le` & `mainLobe_near_collision_box_card_le`: Diophantine
   near-collision counting upper bounds for `|k₁ p₂ - k₂ p₁| ≤ C`.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.BilinearDNNDual

/-- Bilinear `DNN` spectral dual bound: if `lam * I + nu * 11ᵀ - Q - S` is positive semidefinite
(for symmetric or general `Q, S`), `S` is entrywise nonnegative, and `a` is entrywise nonnegative,
then `⟨a, Q a⟩ ≤ lam * ‖a‖₂² + nu * (∑ i, a i)²`. -/
theorem dnn_dual_quadratic_le {n : ℕ} (Q S : Fin n → Fin n → ℝ) (lam nu : ℝ)
    (hPSD : ∀ v : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        v i * (lam * (if i = j then 1 else 0) + nu - Q i j - S i j) * v j)
    (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ a i) :
    ∑ i : Fin n, ∑ j : Fin n, a i * Q i j * a j ≤
      lam * (∑ i : Fin n, (a i) ^ 2) + nu * (∑ i : Fin n, a i) ^ 2 := by
  have hpsd_a := hPSD a
  have hS_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * S i j * a j := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (ha i) (hS i j)) (ha j)
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n, a i * (lam * (if i = j then (1 : ℝ) else 0)) * a j =
        lam * (∑ i : Fin n, (a i) ^ 2) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, a i * (lam * (if i = j then (1 : ℝ) else 0)) * a j
          = ∑ i : Fin n, ∑ j : Fin n, if i = j then lam * (a i) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              by_cases hij : i = j
              · subst hij; simp; ring
              · simp [hij]
      _ = ∑ i : Fin n, lam * (a i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = lam * ∑ i : Fin n, (a i) ^ 2 := by rw [← Finset.mul_sum]
  have hones :
      ∑ i : Fin n, ∑ j : Fin n, a i * nu * a j = nu * (∑ i : Fin n, a i) ^ 2 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, a i * nu * a j
          = ∑ i : Fin n, (nu * a i) * ∑ j : Fin n, a j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin n, nu * a i) * ∑ j : Fin n, a j := by rw [← Finset.sum_mul]
      _ = nu * (∑ i : Fin n, a i) ^ 2 := by
            rw [← Finset.mul_sum]
            ring
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n,
          a i * (lam * (if i = j then (1 : ℝ) else 0) + nu - Q i j - S i j) * a j =
        (lam * (∑ i : Fin n, (a i) ^ 2) + nu * (∑ i : Fin n, a i) ^ 2) -
          (∑ i : Fin n, ∑ j : Fin n, a i * Q i j * a j) -
          (∑ i : Fin n, ∑ j : Fin n, a i * S i j * a j) := by
    have hsplit :
        ∀ i j : Fin n,
          a i * (lam * (if i = j then (1 : ℝ) else 0) + nu - Q i j - S i j) * a j =
            a i * (lam * (if i = j then (1 : ℝ) else 0)) * a j + a i * nu * a j -
              a i * Q i j * a j - a i * S i j * a j := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hdiag, hones]
  rw [hexp] at hpsd_a
  linarith

/-- Gershgorin row-sum spectral bound for arbitrary symmetric matrices `Q`:
`|∑ i j, v i * Q i j * v j| ≤ (max_i ∑ j, |Q i j|) * ∑ i, (v i)^2`. -/
theorem gershgorin_sym_quadratic_le {n : ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j : Fin n, Q i j = Q j i) (v : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j| ≤
      (Finset.univ.sup' hne (fun i => ∑ j : Fin n, |Q i j|)) * ∑ i : Fin n, (v i) ^ 2 := by
  set R : ℝ := Finset.univ.sup' hne (fun i => ∑ j : Fin n, |Q i j|)
  have hrow_le : ∀ i : Fin n, ∑ j : Fin n, |Q i j| ≤ R := fun i =>
    Finset.le_sup' (fun k => ∑ j : Fin n, |Q k j|) (Finset.mem_univ i)
  have htri :
      |∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j| ≤
        ∑ i : Fin n, ∑ j : Fin n, |Q i j| * |v i * v j| := by
    calc
      |∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, v i * Q i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * Q i j * v j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, |Q i j| * |v i * v j| := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            ring
  have hhalf :
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * |v i * v j| ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : 2 * |v i * v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
      have hsq : 2 * |v i| * |v j| ≤ |v i| ^ 2 + |v j| ^ 2 := two_mul_le_add_sq |v i| |v j|
      rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq
      linarith
    have hq_nonneg : 0 ≤ |Q i j| := abs_nonneg _
    nlinarith
  have hfirst :
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * (v i) ^ 2 ≤ R * ∑ i : Fin n, (v i) ^ 2 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * (v i) ^ 2
          = ∑ i : Fin n, (v i) ^ 2 * ∑ j : Fin n, |Q i j| := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, (v i) ^ 2 * R := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (hrow_le i) (sq_nonneg _)
      _ = R * ∑ i : Fin n, (v i) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
  have hsecond :
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * (v j) ^ 2 ≤ R * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin n, |Q i j| * (v j) ^ 2
          = ∑ j : Fin n, (v j) ^ 2 * ∑ i : Fin n, |Q j i| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by
                rw [hQ i j]
                ring
      _ ≤ ∑ j : Fin n, (v j) ^ 2 * R := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hrow_le j) (sq_nonneg _)
      _ = R * ∑ i : Fin n, (v i) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
  have hsum_split :
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, |Q i j| * (v i) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, |Q i j| * (v j) ^ 2) := by
    have hterm : ∀ i j : Fin n,
        |Q i j| * ((v i) ^ 2 + (v j) ^ 2) = |Q i j| * (v i) ^ 2 + |Q i j| * (v j) ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib]
  calc
    |∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j|
        ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) :=
          htri.trans hhalf
    _ ≤ (1 / 2 : ℝ) * (R * ∑ i : Fin n, (v i) ^ 2 + R * ∑ i : Fin n, (v i) ^ 2) := by
          rw [hsum_split]
          nlinarith
    _ = R * ∑ i : Fin n, (v i) ^ 2 := by ring

/-- Diagonal-preserving Gershgorin upper bound for symmetric matrices:
`∑ i j, v i * Q i j * v j ≤ (max_i (Q i i + ∑_{j ≠ i} |Q i j|)) * ∑ i, (v i)^2`. -/
theorem gershgorin_diag_dominant_le {n : ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j : Fin n, Q i j = Q j i) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j ≤
      (Finset.univ.sup' hne (fun i => Q i i + ∑ j ∈ Finset.univ.erase i, |Q i j|)) *
        ∑ i : Fin n, (v i) ^ 2 := by
  let Q₀ : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else Q i j
  have hQ₀ : ∀ i j : Fin n, Q₀ i j = Q₀ j i := by
    intro i j
    dsimp [Q₀]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji, hQ i j]
  have hrow₀ : ∀ i : Fin n, ∑ j : Fin n, |Q₀ i j| = ∑ j ∈ Finset.univ.erase i, |Q i j| := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => |Q₀ i j|) (Finset.mem_univ i)]
    simp only [Q₀, ↓reduceIte, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hij]
  set G_max : ℝ :=
    Finset.univ.sup' hne (fun i => Q i i + ∑ j ∈ Finset.univ.erase i, |Q i j|)
  have hrow_le : ∀ i : Fin n, Q i i + ∑ j : Fin n, |Q₀ i j| ≤ G_max := fun i => by
    rw [hrow₀ i]
    exact Finset.le_sup' (fun k => Q k k + ∑ j ∈ Finset.univ.erase k, |Q k j|) (Finset.mem_univ i)
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j =
        (∑ i : Fin n, Q i i * (v i) ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, v i * Q₀ i j * v j := by
    have hdiag :
        ∑ i : Fin n, Q i i * (v i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, if i = j then v i * Q i j * v j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq, mul_comm, mul_left_comm]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [Q₀]
    · simp [Q₀, hij]
  have hoff_abs :
      ∑ i : Fin n, ∑ j : Fin n, v i * Q₀ i j * v j ≤
        ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * |v i * v j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc
      v i * Q₀ i j * v j ≤ |v i * Q₀ i j * v j| := le_abs_self _
      _ = |Q₀ i j| * |v i * v j| := by
            rw [abs_mul, abs_mul, abs_mul]
            ring
  have hoff_half :
      ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * |v i * v j| ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * ((v i) ^ 2 + (v j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : 2 * |v i * v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
      have hsq : 2 * |v i| * |v j| ≤ |v i| ^ 2 + |v j| ^ 2 := two_mul_le_add_sq |v i| |v j|
      rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq
      linarith
    have hq_nonneg : 0 ≤ |Q₀ i j| := abs_nonneg _
    nlinarith
  have hoff_sym :
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * ((v i) ^ 2 + (v j) ^ 2) =
        ∑ i : Fin n, (v i) ^ 2 * ∑ j : Fin n, |Q₀ i j| := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * (v i) ^ 2 =
          ∑ i : Fin n, (v i) ^ 2 * ∑ j : Fin n, |Q₀ i j| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 :
        ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * (v j) ^ 2 =
          ∑ i : Fin n, (v i) ^ 2 * ∑ j : Fin n, |Q₀ i j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [hQ₀ i j]
        ring
    have hsplit_sq :
        ∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * ((v i) ^ 2 + (v j) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * (v i) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, |Q₀ i j| * (v j) ^ 2) := by
      have hterm : ∀ i j : Fin n,
          |Q₀ i j| * ((v i) ^ 2 + (v j) ^ 2) = |Q₀ i j| * (v i) ^ 2 + |Q₀ i j| * (v j) ^ 2 := by
        intro i j; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hsplit_sq, h1, h2]
    ring
  calc
    ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j
        = (∑ i : Fin n, Q i i * (v i) ^ 2) + ∑ i : Fin n, ∑ j : Fin n, v i * Q₀ i j * v j :=
          hsplit
    _ ≤ (∑ i : Fin n, Q i i * (v i) ^ 2) + ∑ i : Fin n, (v i) ^ 2 * ∑ j : Fin n, |Q₀ i j| := by
          linarith [hoff_abs.trans (hoff_half.trans_eq hoff_sym)]
    _ = ∑ i : Fin n, (Q i i + ∑ j : Fin n, |Q₀ i j|) * (v i) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Fin n, G_max * (v i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hrow_le i) (sq_nonneg _)
    _ = G_max * ∑ i : Fin n, (v i) ^ 2 := by rw [← Finset.mul_sum]

/-- Exact main-lobe collision uniqueness for coprime positive pairs:
if `k₁ * p₂ = k₂ * p₁` with `0 < k₁, 0 < p₁, 0 < k₂, 0 < p₂` and `Coprime k₁ p₁`, `Coprime k₂ p₂`,
then `k₁ = k₂` and `p₁ = p₂`. -/
theorem smooth_mainLobe_ratio_eq {k₁ p₁ k₂ p₂ : ℕ}
    (hk₁ : 0 < k₁) (_hp₁ : 0 < p₁) (_hk₂ : 0 < k₂) (_hp₂ : 0 < p₂)
    (hcop₁ : Nat.Coprime k₁ p₁) (hcop₂ : Nat.Coprime k₂ p₂)
    (heq : k₁ * p₂ = k₂ * p₁) :
    k₁ = k₂ ∧ p₁ = p₂ := by
  have hdvd₁ : k₁ ∣ k₂ := by
    have hd : k₁ ∣ k₂ * p₁ := ⟨p₂, by linarith⟩
    exact hcop₁.dvd_of_dvd_mul_right hd
  have hdvd₂ : k₂ ∣ k₁ := by
    have hd : k₂ ∣ k₁ * p₂ := ⟨p₁, by linarith⟩
    exact hcop₂.dvd_of_dvd_mul_right hd
  have hk : k₁ = k₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
  have hp : p₁ = p₂ := by
    subst hk
    exact (Nat.mul_left_cancel hk₁ heq).symm
  exact ⟨hk, hp⟩

/-- Reduced-ratio uniqueness for general positive integers `k₁ * p₂ = k₂ * p₁`:
dividing out `gcd` yields identical reduced numerators and denominators. -/
theorem smooth_mainLobe_gcd_ratio_eq {k₁ p₁ k₂ p₂ : ℕ}
    (hk₁ : 0 < k₁) (hp₁ : 0 < p₁) (hk₂ : 0 < k₂) (hp₂ : 0 < p₂)
    (heq : k₁ * p₂ = k₂ * p₁) :
    k₁ / Nat.gcd k₁ p₁ = k₂ / Nat.gcd k₂ p₂ ∧
      p₁ / Nat.gcd k₁ p₁ = p₂ / Nat.gcd k₂ p₂ := by
  set g₁ := Nat.gcd k₁ p₁
  set g₂ := Nat.gcd k₂ p₂
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left p₁ hk₁
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left p₂ hk₂
  have hred₁ : 0 < k₁ / g₁ := Nat.div_pos (Nat.le_of_dvd hk₁ (Nat.gcd_dvd_left k₁ p₁)) hg₁_pos
  have hredp₁ : 0 < p₁ / g₁ := Nat.div_pos (Nat.le_of_dvd hp₁ (Nat.gcd_dvd_right k₁ p₁)) hg₁_pos
  have hred₂ : 0 < k₂ / g₂ := Nat.div_pos (Nat.le_of_dvd hk₂ (Nat.gcd_dvd_left k₂ p₂)) hg₂_pos
  have hredp₂ : 0 < p₂ / g₂ := Nat.div_pos (Nat.le_of_dvd hp₂ (Nat.gcd_dvd_right k₂ p₂)) hg₂_pos
  have hcop₁ : Nat.Coprime (k₁ / g₁) (p₁ / g₁) := Nat.coprime_div_gcd_div_gcd hg₁_pos
  have hcop₂ : Nat.Coprime (k₂ / g₂) (p₂ / g₂) := Nat.coprime_div_gcd_div_gcd hg₂_pos
  have hmul : (k₁ / g₁) * (p₂ / g₂) = (k₂ / g₂) * (p₁ / g₁) := by
    have hgmul : 0 < g₁ * g₂ := Nat.mul_pos hg₁_pos hg₂_pos
    apply Nat.mul_left_cancel hgmul
    have hk₁_eq : g₁ * (k₁ / g₁) = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ p₁)
    have hp₁_eq : g₁ * (p₁ / g₁) = p₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ p₁)
    have hk₂_eq : g₂ * (k₂ / g₂) = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₂ p₂)
    have hp₂_eq : g₂ * (p₂ / g₂) = p₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₂ p₂)
    calc
      (g₁ * g₂) * ((k₁ / g₁) * (p₂ / g₂))
          = (g₁ * (k₁ / g₁)) * (g₂ * (p₂ / g₂)) := by ring
      _ = k₁ * p₂ := by rw [hk₁_eq, hp₂_eq]
      _ = k₂ * p₁ := heq
      _ = (g₂ * (k₂ / g₂)) * (g₁ * (p₁ / g₁)) := by rw [hk₂_eq, hp₁_eq]
      _ = (g₁ * g₂) * ((k₂ / g₂) * (p₁ / g₁)) := by ring
  exact smooth_mainLobe_ratio_eq hred₁ hredp₁ hred₂ hredp₂ hcop₁ hcop₂ hmul

/-- Diophantine near-collision counting bound for fixed `(k₁, p₁, p₂)` with `p₁ > 0`:
at most `2 * C / p₁ + 1` values `k₂ ∈ K₂` satisfy `|(k₁ : ℤ) * p₂ - (k₂ : ℤ) * p₁| ≤ C`. -/
theorem mainLobe_near_collision_card_le (K₂ : Finset ℕ) (k₁ p₁ p₂ C : ℕ) (hp₁ : 0 < p₁) :
    (K₂.filter (fun k₂ : ℕ =>
      |(k₁ : ℤ) * (p₂ : ℤ) - (k₂ : ℤ) * (p₁ : ℤ)| ≤ (C : ℤ))).card ≤
        2 * C / p₁ + 1 := by
  classical
  set S := K₂.filter (fun k₂ : ℕ => |(k₁ : ℤ) * (p₂ : ℤ) - (k₂ : ℤ) * (p₁ : ℤ)| ≤ (C : ℤ))
  by_cases hne : S.Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image (fun k => k) hne
    have hsub : S ⊆ Finset.Icc k₀ (k₀ + 2 * C / p₁) := by
      intro k₂ hk₂
      have hk_le : k₀ ≤ k₂ := hmin k₂ hk₂
      have hk₀_mem := (Finset.mem_filter.mp hk₀).2
      have hk₂_mem := (Finset.mem_filter.mp hk₂).2
      have hdiff_abs : |(k₂ : ℤ) * (p₁ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ)| ≤ 2 * (C : ℤ) := by
        have h1 : |(k₂ : ℤ) * (p₁ : ℤ) - (k₁ : ℤ) * (p₂ : ℤ)| ≤ (C : ℤ) := by
          simpa [abs_sub_comm] using hk₂_mem
        have h2 : |(k₁ : ℤ) * (p₂ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ)| ≤ (C : ℤ) := hk₀_mem
        calc
          |(k₂ : ℤ) * (p₁ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ)|
              = |((k₂ : ℤ) * (p₁ : ℤ) - (k₁ : ℤ) * (p₂ : ℤ)) +
                  ((k₁ : ℤ) * (p₂ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ))| := by ring_nf
          _ ≤ |(k₂ : ℤ) * (p₁ : ℤ) - (k₁ : ℤ) * (p₂ : ℤ)| +
                |(k₁ : ℤ) * (p₂ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ)| := abs_add_le _ _
          _ ≤ (C : ℤ) + (C : ℤ) := add_le_add h1 h2
          _ = 2 * (C : ℤ) := by ring
      have hdiffZ : ((k₂ - k₀ : ℕ) : ℤ) * (p₁ : ℤ) ≤ 2 * (C : ℤ) := by
        have heq_sub : ((k₂ - k₀ : ℕ) : ℤ) * (p₁ : ℤ) =
            (k₂ : ℤ) * (p₁ : ℤ) - (k₀ : ℤ) * (p₁ : ℤ) := by
          rw [Nat.cast_sub hk_le]
          ring
        rw [heq_sub]
        exact (le_abs_self _).trans hdiff_abs
      have hdiffN : (k₂ - k₀) * p₁ ≤ 2 * C := by exact_mod_cast hdiffZ
      have hdiv : k₂ - k₀ ≤ 2 * C / p₁ := (Nat.le_div_iff_mul_le hp₁).mpr hdiffN
      rw [Finset.mem_Icc]
      omega
    calc
      S.card ≤ (Finset.Icc k₀ (k₀ + 2 * C / p₁)).card := Finset.card_le_card hsub
      _ = 2 * C / p₁ + 1 := by
            rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Global box Diophantine counting bound for near-collisions `|k₁ p₂ - k₂ p₁| ≤ C`
over `(k₁, p₁) ∈ K₁ ×ˢ P₁` and `(k₂, p₂) ∈ K₂ ×ˢ P₂`.
In particular, when `∀ p₁ ∈ P₁, 2 * C < p₁`, each `(k₁, p₁, p₂)` matches at most one `k₂`,
yielding `card ≤ K₁.card * P₁.card * P₂.card`. -/
theorem mainLobe_near_collision_box_card_le
    (K₁ P₁ K₂ P₂ : Finset ℕ) (C : ℕ) (hP₁ : ∀ p₁ ∈ P₁, 0 < p₁) :
    (((K₁ ×ˢ P₁) ×ˢ (K₂ ×ˢ P₂)).filter (fun q =>
      |(q.1.1 : ℤ) * (q.2.2 : ℤ) - (q.2.1 : ℤ) * (q.1.2 : ℤ)| ≤ (C : ℤ))).card ≤
        K₁.card * P₂.card * ∑ p₁ ∈ P₁, (2 * C / p₁ + 1) := by
  classical
  set B := (K₁ ×ˢ P₁) ×ˢ (K₂ ×ˢ P₂)
  set cond : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun q =>
    |(q.1.1 : ℤ) * (q.2.2 : ℤ) - (q.2.1 : ℤ) * (q.1.2 : ℤ)| ≤ (C : ℤ)
  let proj : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun q => ((q.1.1, q.1.2), q.2.2)
  have hmaps : ∀ q ∈ B.filter cond, proj q ∈ (K₁ ×ˢ P₁) ×ˢ P₂ := by
    intro q hq
    have hqB := (Finset.mem_filter.mp hq).1
    rcases Finset.mem_product.mp hqB with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).2⟩
  have hfib_sum :
      (B.filter cond).card =
        ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, ((B.filter cond).filter (fun q => proj q = t)).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := B.filter cond)
      (t := (K₁ ×ˢ P₁) ×ˢ P₂) (g := proj) hmaps (fun _ => (1 : ℕ))
    calc
      (B.filter cond).card = ∑ _q ∈ B.filter cond, 1 := Finset.card_eq_sum_ones _
      _ = ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, ∑ _q ∈ (B.filter cond).filter (fun q => proj q = t), 1 :=
            h.symm
      _ = ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, ((B.filter cond).filter (fun q => proj q = t)).card := by
            simp_rw [← Finset.card_eq_sum_ones]
  have hfib_le :
      ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, ((B.filter cond).filter (fun q => proj q = t)).card ≤
        ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, (2 * C / t.1.2 + 1) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rcases t with ⟨⟨k₁, p₁⟩, p₂⟩
    have hp₁ : 0 < p₁ := hP₁ p₁ (Finset.mem_product.mp (Finset.mem_product.mp ht).1).2
    have hcard_inj :
        ((B.filter cond).filter (fun q => proj q = ((k₁, p₁), p₂))).card ≤
          (K₂.filter (fun k₂ : ℕ =>
            |(k₁ : ℤ) * (p₂ : ℤ) - (k₂ : ℤ) * (p₁ : ℤ)| ≤ (C : ℤ))).card := by
      refine Finset.card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq
        rcases hq with ⟨⟨hqB, hqcond⟩, hproj⟩
        have hq2 := (Finset.mem_product.mp hqB).2
        have hk₂ : q.2.1 ∈ K₂ := (Finset.mem_product.mp hq2).1
        have hproj1 : q.1.1 = k₁ := congrArg (fun x => x.1.1) hproj
        have hproj2 : q.1.2 = p₁ := congrArg (fun x => x.1.2) hproj
        have hproj3 : q.2.2 = p₂ := congrArg (fun x => x.2) hproj
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨hk₂, ?_⟩
        dsimp [cond] at hqcond
        rw [hproj1, hproj2, hproj3] at hqcond
        exact hqcond
      · intro q₁ hq₁ q₂ hq₂ hqeq
        rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have hp_eq : proj q₁ = proj q₂ := hq₁.2.trans hq₂.2.symm
        have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) hp_eq
        have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.1.2) hp_eq
        have h22 : q₁.2.2 = q₂.2.2 := congrArg (fun x => x.2) hp_eq
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext hqeq h22)
    exact hcard_inj.trans (mainLobe_near_collision_card_le K₂ k₁ p₁ p₂ C hp₁)
  have hsum_eval :
      ∑ t ∈ (K₁ ×ˢ P₁) ×ˢ P₂, (2 * C / t.1.2 + 1) =
        K₁.card * P₂.card * ∑ p₁ ∈ P₁, (2 * C / p₁ + 1) := by
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    ring
  exact hfib_sum.trans_le (hfib_le.trans_eq hsum_eval)

end GoldbachCircleToolkit.BilinearDNNDual
