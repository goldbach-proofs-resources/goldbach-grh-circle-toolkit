/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Discrete Dickman Smooth-Permutation Density and Signed Rough-Permutation Möbius Sums

Pure-Mathlib formalization of the exact closed-form identity connecting the signed
cycle-index density of `d`-rough permutations in `S_m` to the discrete Dickman smooth-permutation
probability:

1. `discreteDickman d r`: the probability `e_r(d)` that a uniform permutation in `S_r` has all
   cycles of length `≤ d`, defined by the exact cycle-index recurrence
   `e_0(d) = 1`, `m * e_m(d) = ∑_{j=1}^{min(m, d)} e_{m - j}(d)`.
2. `roughMobiusDensity d m`: the signed cycle-index density
   `a_m(d) = (1 / m!) ∑_{σ ∈ S_m, all cycles > d} (-1)^{#cycles(σ)}`, defined by the exact
   cycle-decomposition recurrence `a_0(d) = 1`, `m * a_m(d) = - ∑_{r=0}^{m - d - 1} a_r(d)`.
3. **Exact Closed-Form Identity (`roughMobiusDensity_eq_neg_discreteDickman_div`)**:
   for every `d ≥ 1` and `m ≥ d + 1`,
   `a_m(d) = e_m(d) - e_{m - 1}(d) = - e_{m - d - 1}(d) / m`.
4. **Universal Strict Negativity (`roughMobiusDensity_le_neg_inv_mul_factorial`,
   `perFibreDrift_strictly_neg`)**:
   since `e_r(d) ≥ 1 / r! > 0`, every `m ≥ d + 1` satisfies
   `a_m(d) ≤ -1 / (m * (m - d - 1)!) < 0`; in particular, `a_{n - d}(d) < 0` throughout
   the entire half-degree range `1 ≤ d ≤ (n - 1) / 2`.
5. **Formal Power Series Identities**:
   `roughMobiusSeries d = (1 - X) * discreteDickmanSeries d` and the exact differential
   equation `(1 - X) * derivative (discreteDickmanSeries d) = (1 - X ^ d) * discreteDickmanSeries d`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators

noncomputable section

namespace GoldbachCircleToolkit.RoughPermutationMobius

/-- The discrete Dickman smooth-permutation probability `e_r(d)` defined by its exact
cycle-index recurrence: `e_0(d) = 1` and
`m * e_m(d) = ∑_{j=1}^{min(m, d)} e_{m - j}(d)` for `m ≥ 1`. -/
def discreteDickman (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      (∑ j ∈ (Finset.Icc 1 (min (m + 1) d)).attach,
        discreteDickman d (m + 1 - j.1)) / ((m + 1 : ℕ) : ℝ)
termination_by n => n
decreasing_by
  have hj : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
  omega

/-- The signed rough-permutation Möbius density `a_m(d)` defined by its exact
cycle-decomposition recurrence: `a_0(d) = 1` and
`m * a_m(d) = - ∑_{r=0}^{m - d - 1} a_r(d)` for `m ≥ 1` (with empty sum `0` when `m ≤ d`). -/
def roughMobiusDensity (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      -(∑ r ∈ (Finset.range (m + 1 - d)).attach, roughMobiusDensity d r.1) / ((m + 1 : ℕ) : ℝ)
termination_by n => n
decreasing_by
  have hr : r.1 < m + 1 - d := Finset.mem_range.mp r.2
  omega

@[simp] theorem discreteDickman_zero (d : ℕ) : discreteDickman d 0 = 1 := by
  rw [discreteDickman]

@[simp] theorem roughMobiusDensity_zero (d : ℕ) : roughMobiusDensity d 0 = 1 := by
  rw [roughMobiusDensity]

/-- Exact recurrence for `discreteDickman d`:
`(m + 1) * e_{m+1}(d) = ∑_{k ∈ [m + 1 - min(m + 1, d), m]} e_k(d)`. -/
theorem discreteDickman_succ_mul (d m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * discreteDickman d (m + 1) =
      ∑ j ∈ Finset.Icc 1 (min (m + 1) d), discreteDickman d (m + 1 - j) := by
  rw [discreteDickman, Finset.sum_attach (f := fun j => discreteDickman d (m + 1 - j))]
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact mul_div_cancel₀ _ hpos

private lemma sum_Icc_sub_eq_sum_Icc (d m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (min (m + 1) d), discreteDickman d (m + 1 - j)) =
      ∑ k ∈ Finset.Icc (m + 1 - min (m + 1) d) m, discreteDickman d k := by
  refine Finset.sum_bij (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_Icc.mp hj₁).2
    have h2 := (Finset.mem_Icc.mp hj₂).2
    omega
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine ⟨m + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Exact recurrence for `roughMobiusDensity d`:
`(m + 1) * a_{m+1}(d) = - ∑_{r=0}^{m - d} a_r(d)`. -/
theorem roughMobiusDensity_succ_mul (d m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * roughMobiusDensity d (m + 1) =
      -(∑ r ∈ Finset.range (m + 1 - d), roughMobiusDensity d r) := by
  rw [roughMobiusDensity, Finset.sum_attach (f := fun r => roughMobiusDensity d r)]
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact mul_div_cancel₀ _ hpos

/-- For `r ≤ d`, every permutation in `S_r` is `d`-smooth, so `e_r(d) = 1`. -/
theorem discreteDickman_eq_one_of_le (d r : ℕ) (hr : r ≤ d) :
    discreteDickman d r = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | m
    · simp
    · have hrec := discreteDickman_succ_mul d m
      have hmin : min (m + 1) d = m + 1 := min_eq_left hr
      rw [hmin] at hrec
      have hsum :
          (∑ j ∈ Finset.Icc 1 (m + 1), discreteDickman d (m + 1 - j)) = ((m + 1 : ℕ) : ℝ) := by
        calc
          (∑ j ∈ Finset.Icc 1 (m + 1), discreteDickman d (m + 1 - j))
            = ∑ _j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                exact ih (m + 1 - j) (by omega) (by omega)
          _ = ((m + 1 : ℕ) : ℝ) := by simp
      rw [hsum] at hrec
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hne (by simpa using hrec)

/-- Lower bound `1 / r! ≤ e_r(d)` for every `d ≥ 1` and `r : ℕ`
(the identity permutation is always `1`-smooth). -/
theorem discreteDickman_ge_inv_factorial (d r : ℕ) (hd : 1 ≤ d) :
    ((r.factorial : ℝ)⁻¹) ≤ discreteDickman d r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | m
    · simp
    · have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hnonneg : ∀ k < m + 1, 0 ≤ discreteDickman d k := fun k hk =>
        le_trans (by positivity) (ih k hk)
      have h1mem : 1 ∈ Finset.Icc 1 (min (m + 1) d) :=
        Finset.mem_Icc.mpr ⟨le_rfl, le_min (Nat.succ_pos m) hd⟩
      have hterm_le :
          discreteDickman d m ≤
            ∑ j ∈ Finset.Icc 1 (min (m + 1) d), discreteDickman d (m + 1 - j) := by
        simpa [Nat.add_sub_cancel] using
          Finset.single_le_sum (f := fun j => discreteDickman d (m + 1 - j))
            (fun j hj => hnonneg (m + 1 - j) (by have := (Finset.mem_Icc.mp hj).1; omega))
            h1mem
      have hih : ((m.factorial : ℝ)⁻¹) ≤ discreteDickman d m := ih m (Nat.lt_succ_self m)
      have hrec := discreteDickman_succ_mul d m
      rw [← hrec] at hterm_le
      have hfac : (((m + 1).factorial : ℝ)⁻¹) = (((m + 1 : ℕ) : ℝ)⁻¹) * ((m.factorial : ℝ)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      rw [hfac]
      have hdiv : ((m + 1 : ℕ) : ℝ)⁻¹ * discreteDickman d m ≤ discreteDickman d (m + 1) := by
        calc
          ((m + 1 : ℕ) : ℝ)⁻¹ * discreteDickman d m
            ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * discreteDickman d (m + 1)) :=
              mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr hpos.le)
          _ = discreteDickman d (m + 1) := inv_mul_cancel_left₀ hpos.ne' _
      exact le_trans (mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hpos.le)) hdiv

/-- Strict positivity `0 < e_r(d)` for every `d ≥ 1` and `r : ℕ`. -/
theorem discreteDickman_pos (d r : ℕ) (hd : 1 ≤ d) : 0 < discreteDickman d r :=
  lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos r))
    (discreteDickman_ge_inv_factorial d r hd)

/-- Upper bound `e_r(d) ≤ 1` for every `d, r : ℕ`. -/
theorem discreteDickman_le_one (d r : ℕ) : discreteDickman d r ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | m
    · simp
    · have hrec := discreteDickman_succ_mul d m
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsum :
          (∑ j ∈ Finset.Icc 1 (min (m + 1) d), discreteDickman d (m + 1 - j)) ≤
            ((m + 1 : ℕ) : ℝ) := by
        calc
          (∑ j ∈ Finset.Icc 1 (min (m + 1) d), discreteDickman d (m + 1 - j))
            ≤ ∑ _j ∈ Finset.Icc 1 (min (m + 1) d), (1 : ℝ) :=
              Finset.sum_le_sum fun j hj => ih (m + 1 - j) (by have := (Finset.mem_Icc.mp hj).1; omega)
          _ = ((min (m + 1) d : ℕ) : ℝ) := by simp
          _ ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_left (m + 1) d
      rw [← hrec] at hsum
      nlinarith

/-- For `1 ≤ m ≤ d`, `e_m(d) - e_{m - 1}(d) = 0`. -/
theorem discreteDickman_diff_eq_zero_of_le (d m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    discreteDickman d m - discreteDickman d (m - 1) = 0 := by
  rw [discreteDickman_eq_one_of_le d m hmd, discreteDickman_eq_one_of_le d (m - 1) (by omega),
    sub_self]

/-- **Exact discrete Dickman difference identity.**
For every `d ≥ 1` and `m ≥ d + 1`,
`e_m(d) - e_{m - 1}(d) = - e_{m - d - 1}(d) / m`. -/
theorem discreteDickman_diff_eq_neg_div (d m : ℕ) (hd : 1 ≤ d) (hm : d + 1 ≤ m) :
    discreteDickman d m - discreteDickman d (m - 1) =
      -(discreteDickman d (m - d - 1)) / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hmpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 := discreteDickman_succ_mul d k
  rw [sum_Icc_sub_eq_sum_Icc, min_eq_right (by omega : d ≤ k + 1)] at h1
  have hsub :
      ((k + 1 : ℕ) : ℝ) * (discreteDickman d (k + 1) - discreteDickman d k) =
        -(discreteDickman d (k + 1 - d - 1)) := by
    rcases Nat.eq_or_lt_of_le hm with heq | hgt
    · -- k + 1 = d + 1, so k = d
      have hkd : k = d := by omega
      subst k
      have hkd1 : d + 1 - d = 1 := by omega
      have hkd0 : d + 1 - d - 1 = 0 := by omega
      rw [hkd1] at h1
      have hsum_eq :
          (∑ i ∈ Finset.Icc 1 d, discreteDickman d i) = (d : ℝ) := by
        calc
          (∑ i ∈ Finset.Icc 1 d, discreteDickman d i)
            = ∑ _i ∈ Finset.Icc 1 d, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi =>
                discreteDickman_eq_one_of_le d i (Finset.mem_Icc.mp hi).2
          _ = (d : ℝ) := by simp
      rw [hsum_eq] at h1
      rw [hkd0, discreteDickman_zero, discreteDickman_eq_one_of_le d d le_rfl]
      push_cast at h1 ⊢
      linarith
    · -- k + 1 ≥ d + 2, so k ≥ d + 1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h2 := discreteDickman_succ_mul d r
      rw [sum_Icc_sub_eq_sum_Icc, min_eq_right (by omega : d ≤ r + 1)] at h2
      have ha : r + 1 + 1 - d = (r + 1 - d) + 1 := by omega
      have hb : r + 1 - d ≤ r + 1 := by omega
      have hshift :
          (∑ i ∈ Finset.Icc (r + 1 + 1 - d) (r + 1), discreteDickman d i) -
            (∑ i ∈ Finset.Icc (r + 1 - d) r, discreteDickman d i) =
            discreteDickman d (r + 1) - discreteDickman d (r + 1 - d) := by
        have hleft :
            ∑ i ∈ Finset.Icc (r + 1 - d) (r + 1), discreteDickman d i =
              (∑ i ∈ Finset.Icc (r + 1 - d) r, discreteDickman d i) + discreteDickman d (r + 1) := by
          rw [Finset.sum_Icc_succ_top (by omega : r + 1 - d ≤ r + 1)]
        have hright :
            ∑ i ∈ Finset.Icc (r + 1 - d) (r + 1), discreteDickman d i =
              discreteDickman d (r + 1 - d) +
                ∑ i ∈ Finset.Icc (r + 1 + 1 - d) (r + 1), discreteDickman d i := by
          rw [← Finset.add_sum_erase (Finset.Icc (r + 1 - d) (r + 1)) (discreteDickman d)
            (Finset.mem_Icc.mpr ⟨le_rfl, hb⟩)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        linarith
      have hidx : r + 1 + 1 - d - 1 = r + 1 - d := by omega
      rw [hidx]
      have hdiff :
          ((r + 1 + 1 : ℕ) : ℝ) * discreteDickman d (r + 1 + 1) -
            ((r + 1 : ℕ) : ℝ) * discreteDickman d (r + 1) =
          discreteDickman d (r + 1) - discreteDickman d (r + 1 - d) := by
        rw [h1, h2, hshift]
      push_cast at hdiff ⊢
      linarith
  rw [eq_div_iff hmpos]
  simpa [mul_comm, Nat.add_sub_cancel] using hsub

/-- **Exact telescoping identity**: the partial sums of `roughMobiusDensity d` equal
`discreteDickman d`, i.e., `∑_{r=0}^m a_r(d) = e_m(d)` for every `d ≥ 1` and `m : ℕ`. -/
theorem sum_roughMobiusDensity_eq_discreteDickman (d m : ℕ) (hd : 1 ≤ d) :
    (∑ r ∈ Finset.range (m + 1), roughMobiusDensity d r) = discreteDickman d m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · simp
    · rw [Finset.sum_range_succ, ih k (Nat.lt_succ_self k)]
      have hrec := roughMobiusDensity_succ_mul d k
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      by_cases hkd : k + 1 ≤ d
      · have hzero : k + 1 - d = 0 := by omega
        rw [hzero, Finset.range_zero, Finset.sum_empty, neg_zero] at hrec
        have ha0 : roughMobiusDensity d (k + 1) = 0 := by
          rcases mul_eq_zero.mp hrec with h | h
          · exact (hkpos h).elim
          · exact h
        rw [ha0, add_zero, discreteDickman_eq_one_of_le d k (by omega),
          discreteDickman_eq_one_of_le d (k + 1) hkd]
      · have hgt : d + 1 ≤ k + 1 := by omega
        have hrange : k + 1 - d = (k - d) + 1 := by omega
        rw [hrange, ih (k - d) (by omega)] at hrec
        have hdiff := discreteDickman_diff_eq_neg_div d (k + 1) hd hgt
        have hidx : k + 1 - d - 1 = k - d := by omega
        rw [hidx, Nat.add_sub_cancel] at hdiff
        have ha : roughMobiusDensity d (k + 1) = -(discreteDickman d (k - d)) / ((k + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hkpos]
          simpa [mul_comm] using hrec
        linarith

/-- For `1 ≤ m ≤ d`, `roughMobiusDensity d m = 0`. -/
theorem roughMobiusDensity_eq_zero_of_le (d m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    roughMobiusDensity d m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hrec := roughMobiusDensity_succ_mul d k
  have hzero : k + 1 - d = 0 := by omega
  rw [hzero, Finset.range_zero, Finset.sum_empty, neg_zero] at hrec
  have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact (mul_eq_zero.mp hrec).resolve_left hkpos

/-- **Exact closed-form identity for signed rough-permutation Möbius sums.**
For every `d ≥ 1` and `m ≥ d + 1`,
`roughMobiusDensity d m = -(discreteDickman d (m - d - 1)) / m`. -/
theorem roughMobiusDensity_eq_neg_discreteDickman_div (d m : ℕ) (hd : 1 ≤ d) (hm : d + 1 ≤ m) :
    roughMobiusDensity d m = -(discreteDickman d (m - d - 1)) / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hrec := roughMobiusDensity_succ_mul d k
  have hrange : k + 1 - d = (k - d) + 1 := by omega
  rw [hrange, sum_roughMobiusDensity_eq_discreteDickman d (k - d) hd] at hrec
  have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hidx : k + 1 - d - 1 = k - d := by omega
  rw [hidx, eq_div_iff hkpos]
  simpa [mul_comm] using hrec

/-- Explicit quantitative negative upper bound:
`a_m(d) ≤ -1 / (m * (m - d - 1)!) < 0` for all `d ≥ 1` and `m ≥ d + 1`. -/
theorem roughMobiusDensity_le_neg_inv_mul_factorial (d m : ℕ) (hd : 1 ≤ d) (hm : d + 1 ≤ m) :
    roughMobiusDensity d m ≤ -(((m : ℝ) * ((m - d - 1).factorial : ℝ))⁻¹) := by
  rw [roughMobiusDensity_eq_neg_discreteDickman_div d m hd hm]
  have hge := discreteDickman_ge_inv_factorial d (m - d - 1) hd
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [neg_div, mul_inv, ← div_eq_inv_mul]
  exact neg_le_neg (div_le_div_of_nonneg_right hge hmpos.le)

/-- **Universal strict negativity on the half-degree strip.**
For every `n : ℕ` and every fibre degree `1 ≤ d` with `2 * d + 1 ≤ n`,
the per-fibre drift constant `a_{n - d}(d)` is strictly negative. -/
theorem perFibreDrift_strictly_neg (n d : ℕ) (hd : 1 ≤ d) (h2d : 2 * d + 1 ≤ n) :
    roughMobiusDensity d (n - d) < 0 := by
  have hm : d + 1 ≤ n - d := by omega
  have hle := roughMobiusDensity_le_neg_inv_mul_factorial d (n - d) hd hm
  have hpos : (0 : ℝ) < (((n - d : ℕ) : ℝ) * (((n - d - d - 1).factorial : ℝ)))⁻¹ := by
    have h1 : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
    have h2 : (0 : ℝ) < ((n - d - d - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  linarith

/-! ### Formal power series formulation -/

/-- The discrete Dickman generating series `E_d(X) = ∑_{r ≥ 0} e_r(d) X^r`. -/
def discreteDickmanSeries (d : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (discreteDickman d)

/-- The signed rough-permutation generating series `A_d(X) = ∑_{m ≥ 0} a_m(d) X^m`. -/
def roughMobiusSeries (d : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (roughMobiusDensity d)

/-- **Exact generating-function factorization**: `A_d(X) = (1 - X) * E_d(X)` in `PowerSeries ℝ`. -/
theorem roughMobiusSeries_eq_one_sub_X_mul (d : ℕ) (hd : 1 ≤ d) :
    roughMobiusSeries d = (1 - PowerSeries.X) * discreteDickmanSeries d := by
  ext m
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℝ),
    PowerSeries.coeff_X_pow_mul']
  simp only [roughMobiusSeries, discreteDickmanSeries, PowerSeries.coeff_mk]
  rcases m with _ | k
  · simp
  · simp only [Nat.le_add_left 1 k, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkd : k + 1 ≤ d
    · rw [roughMobiusDensity_eq_zero_of_le d (k + 1) (Nat.succ_pos k) hkd,
        discreteDickman_eq_one_of_le d (k + 1) hkd,
        discreteDickman_eq_one_of_le d k (by omega), sub_self]
    · have hgt : d + 1 ≤ k + 1 := by omega
      rw [roughMobiusDensity_eq_neg_discreteDickman_div d (k + 1) hd hgt,
        ← discreteDickman_diff_eq_neg_div d (k + 1) hd hgt, Nat.add_sub_cancel]

/-- **Exact formal differential equation**:
`(1 - X) * E_d'(X) = (1 - X ^ d) * E_d(X)` in `PowerSeries ℝ` for every `d ≥ 1`. -/
theorem one_sub_X_mul_derivative_discreteDickmanSeries (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X) * PowerSeries.derivative (discreteDickmanSeries d) =
      (1 - PowerSeries.X ^ d) * discreteDickmanSeries d := by
  ext m
  rw [sub_mul, one_mul, map_sub, sub_mul, one_mul, map_sub,
    show (PowerSeries.X : PowerSeries ℝ) * PowerSeries.derivative (discreteDickmanSeries d) =
      (PowerSeries.X : PowerSeries ℝ) ^ 1 * PowerSeries.derivative (discreteDickmanSeries d) by
        rw [pow_one],
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [discreteDickmanSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  rcases m with _ | k
  · have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
    have hd0 : ¬ d ≤ 0 := by omega
    simp only [ite_eq_right h10, ite_eq_right hd0, Nat.cast_zero, zero_add, mul_one, sub_zero,
      discreteDickman_eq_one_of_le d 1 hd, discreteDickman_zero]
  · simp only [Nat.le_add_left 1 k, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkd : d ≤ k + 1
    · simp only [ite_eq_left hkd]
      have hdiff := discreteDickman_diff_eq_neg_div d (k + 2) hd (by omega)
      have hidx : k + 2 - d - 1 = k + 1 - d := by omega
      have hidx2 : k + 2 - 1 = k + 1 := by omega
      rw [hidx, hidx2] at hdiff
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hmul := (eq_div_iff hne).mp hdiff
      push_cast at hmul ⊢
      linarith
    · simp only [ite_eq_right hkd, sub_zero]
      rw [discreteDickman_eq_one_of_le d (k + 2) (by omega),
        discreteDickman_eq_one_of_le d (k + 1) (by omega)]
      push_cast
      ring

end GoldbachCircleToolkit.RoughPermutationMobius
