/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib

/-!
# Residue-Class Divisor Budgets, `σ₁(q)/q` & `τ(q)/q` Averages, and Linear Sine-Kernel Bounds

Finite arithmetic and harmonic-analysis budgets for double sums over moduli `q ∈ [1, Q]` and
residue-class indices `k ∈ [1, K]` (`k ≡ a [MOD s]`):

1. `card_residue_and_dvd_le`: for positive coprime `s, d`, at most `K / (s * d) + 1` integers
   in `[1, K]` lie in a given residue class modulo `s` and are divisible by `d`.
2. `divisor_quotient_reindex`, `sigma_one_average_reindex`, and `sigma_one_average_le_two_mul`:
   exact bijection `q = d * m` yielding `∑_{q=1}^Q σ₁(q) / q = ∑_{m=1}^Q ⌊Q / m⌋ / m ≤ 2 * Q`.
3. `divisor_count_average_le_square`: `∑_{q=1}^Q τ(q) / q ≤ (∑_{d=1}^Q 1 / d) ^ 2`.
4. `residue_sum_of_divisor_majorant`, `summed_residue_budget`, and
   `summed_residue_budget_prime_modulus`: explicit residue-class double-sum budget
   `(K / s) * H_Q ^ 2 + 2 * Q` for any kernel `R q k` dominated by `∑_{d ∣ q, d ∣ k} d`,
   together with `abs_divisor_moebius_sum_le` for the Kluyver divisor-Möbius expansion.
5. `sine_kernel_weighted_abs_le` and `sine_kernel_residue_sum_of_budget`: linear majorant
   `|sin θ| ≤ |θ|` composing with any explicit weighted residue-class budget.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators

noncomputable section

namespace GoldbachCircleToolkit.DivisorResidueBudget

/-- Finite harmonic sum `H_Q = ∑_{d=1}^Q 1 / d`. -/
def harmonicCutoff (Q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 Q, 1 / (d : ℝ)

/-- Weighted sine-kernel sum `∑_{q=1}^Q R(q, k) * sin(2π k Q / (q N)) / (π k)`. -/
def sineKernelWeightedSum (Q N k : ℕ) (R : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ Icc 1 Q,
    R q k *
      (Real.sin (2 * Real.pi * (k : ℝ) * ((Q : ℝ) / ((q : ℝ) * (N : ℝ)))) /
        (Real.pi * (k : ℝ)))

/-- **Coprime CRT residue-and-divisibility interval count.**
A residue class modulo `s` intersected with multiples of a coprime divisor `d` has at most
`K / (s * d) + 1` points in `[1, K]`. -/
theorem card_residue_and_dvd_le (s d K a : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hcop : Nat.Coprime s d) :
    ((Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)).card ≤ K / (s * d) + 1 := by
  classical
  let S := (Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)
  let m := s * d
  have hm : 0 < m := Nat.mul_pos hs hd
  have hMaps : Set.MapsTo (fun k : ℕ => k / m) (S : Set ℕ) (Icc 0 (K / m) : Set ℕ) := by
    intro k hk
    have hk' : k ∈ Icc 1 K ∧ k % s = a % s ∧ d ∣ k := by simpa [S, mem_filter] using hk
    refine mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    exact Nat.div_le_div_right (mem_Icc.mp hk'.1).2
  have hInj : Set.InjOn (fun k : ℕ => k / m) (S : Set ℕ) := by
    intro x hx y hy hquot
    have hx' : x ∈ Icc 1 K ∧ x % s = a % s ∧ d ∣ x := by simpa [S, mem_filter] using hx
    have hy' : y ∈ Icc 1 K ∧ y % s = a % s ∧ d ∣ y := by simpa [S, mem_filter] using hy
    have hmodS : x ≡ y [MOD s] := by
      change x % s = y % s
      rw [hx'.2.1, hy'.2.1]
    have hmodD : x ≡ y [MOD d] := by
      apply Nat.modEq_iff_dvd.mpr
      exact Int.dvd_sub (Int.natCast_dvd_natCast.mpr hy'.2.2)
        (Int.natCast_dvd_natCast.mpr hx'.2.2)
    have hmodM : x % m = y % m := by
      change x ≡ y [MOD (s * d)]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodS, hmodD⟩
    have hxid : x % m + m * (x / m) = x := Nat.mod_add_div x m
    have hyid : y % m + m * (y / m) = y := Nat.mod_add_div y m
    change x / m = y / m at hquot
    calc
      x = x % m + m * (x / m) := hxid.symm
      _ = y % m + m * (x / m) := by rw [hmodM]
      _ = y % m + m * (y / m) := by rw [hquot]
      _ = y := hyid
  calc
    S.card ≤ (Icc 0 (K / m)).card := card_le_card_of_injOn (fun k : ℕ => k / m) hMaps hInj
    _ = K / m + 1 := by simp
    _ = K / (s * d) + 1 := rfl

/-- **Exact `q = d * m` divisor-quotient reindexing over `[1, Q]`.** -/
theorem divisor_quotient_reindex {R : Type*} [AddCommMonoid R] (Q : ℕ) (F : ℕ → ℕ → R) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, F d (q / d)) =
      ∑ d ∈ Icc 1 Q, ∑ m ∈ (Icc 1 Q).filter (fun m => d * m ≤ Q), F d m := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij'
    (fun p _ => (⟨p.2, p.1 / p.2⟩ : (a : ℕ) × ℕ))
    (fun p _ => (⟨p.1 * p.2, p.1⟩ : (a : ℕ) × ℕ))
  · rintro ⟨q, d⟩ h
    obtain ⟨hq, hd⟩ := mem_sigma.mp h
    obtain ⟨hq0, hqQ⟩ := mem_Icc.mp hq
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hdq := Nat.le_of_dvd hq0 hdiv
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd0, hdq.trans hqQ⟩, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.div_pos hdq hd0, (Nat.div_le_self ..).trans hqQ⟩,
        (Nat.mul_div_cancel' hdiv).le.trans hqQ⟩⟩
  · rintro ⟨d, m⟩ h
    obtain ⟨hd, hm⟩ := mem_sigma.mp h
    obtain ⟨hm, hdmQ⟩ := mem_filter.mp hm
    have hpos := Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp hm).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hdmQ⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d m, hpos.ne'⟩⟩
  · rintro ⟨q, d⟩ h
    simp only [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp h).2).1]
  · rintro ⟨d, m⟩ h
    simp only [Nat.mul_div_cancel_left _ (mem_Icc.mp (mem_sigma.mp h).1).1]
  · intro _ _; rfl

/-- Exact floor-sum identity for the `σ₁(q) / q` average:
`∑_{q=1}^Q σ₁(q) / q = ∑_{m=1}^Q ⌊Q / m⌋ / m`. -/
theorem sigma_one_average_reindex (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) =
      ∑ m ∈ Icc 1 Q, ((Q / m : ℕ) : ℝ) / (m : ℝ) := by
  have hterm (q : ℕ) (hq : 0 < q) :
      (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ) =
        ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ)⁻¹ := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hquotpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hdpos
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hquotne : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
    have hprod : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    field_simp [hqne, hquotne]
    exact hprod
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun q hq => hterm q (Finset.mem_Icc.mp hq).1
    _ = ∑ d ∈ Icc 1 Q, ∑ m ∈ (Icc 1 Q).filter (fun m => d * m ≤ Q), (m : ℝ)⁻¹ :=
          divisor_quotient_reindex Q (fun _ m => (m : ℝ)⁻¹)
    _ = ∑ d ∈ Icc 1 Q, ∑ m ∈ Icc 1 Q, if d * m ≤ Q then (m : ℝ)⁻¹ else 0 := by
          simp_rw [Finset.sum_filter]
    _ = ∑ m ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, if d * m ≤ Q then (m : ℝ)⁻¹ else 0 :=
          Finset.sum_comm
    _ = ∑ m ∈ Icc 1 Q, ((Q / m : ℕ) : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
          have hfilter : (Icc 1 Q).filter (fun d => d * m ≤ Q) = Icc 1 (Q / m) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hdlo, _⟩, hdm⟩
              exact ⟨hdlo, (Nat.le_div_iff_mul_le hmpos).2 hdm⟩
            · rintro ⟨hdlo, hdhi⟩
              exact ⟨⟨hdlo, hdhi.trans (Nat.div_le_self _ _)⟩,
                (Nat.le_div_iff_mul_le hmpos).1 hdhi⟩
          rw [← Finset.sum_filter, hfilter]
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Linear bound on `∑_{q=1}^Q σ₁(q) / q ≤ 2 * Q`.** -/
theorem sigma_one_average_le_two_mul (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) ≤ 2 * (Q : ℝ) := by
  rw [sigma_one_average_reindex]
  calc
    _ ≤ ∑ m ∈ Icc 1 Q, (Q : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      calc
        ((Q / m : ℕ) : ℝ) / (m : ℝ) ≤ ((Q : ℝ) / (m : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right Nat.cast_div_le hmpos.le
        _ = (Q : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by ring
    _ = (Q : ℝ) * ∑ m ∈ Icc 1 Q, ((m : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (Q : ℝ) * 2 := mul_le_mul_of_nonneg_left (by
          have hset : Icc 1 Q = Ioo 0 (Q + 1) := by ext m; simp; omega
          rw [hset]
          simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (Q + 1))) (by positivity)
    _ = 2 * (Q : ℝ) := by ring

/-- **Harmonic-square bound on `∑_{q=1}^Q τ(q) / q ≤ H_Q ^ 2`.** -/
theorem divisor_count_average_le_square (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)) ≤ harmonicCutoff Q ^ 2 := by
  classical
  let F (p : ℕ × ℕ) : ℝ := (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))
  let S := Icc 1 Q
  have heq (q : ℕ) (_hq : q ∈ S) :
      (q.divisors.card : ℝ) / q = ∑ p ∈ q.divisorsAntidiagonal, F p := by
    change _ = ∑ p ∈ q.divisorsAntidiagonal, 1 / (p.1 : ℝ) * (1 / (p.2 : ℝ))
    rw [Nat.sum_divisorsAntidiagonal (fun x y => 1 / (x : ℝ) * (1 / (y : ℝ)))]
    calc
      _ = ∑ _d ∈ q.divisors, 1 / (q : ℝ) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ = _ := by
        refine sum_congr rfl fun d hd => ?_
        have hprod : (d : ℝ) * ((q / d : ℕ) : ℝ) = q := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        rw [one_div_mul_one_div, hprod]
  have hdisj : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro q _ r _ hqr
    apply disjoint_left.mpr
    intro p hp hp'
    exact hqr ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp').1)
  have hsub : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨q, hq, hp⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_Icc.mp hq
    obtain ⟨e, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hpos : 0 < p.1 * p.2 := e ▸ h1
    have ha : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
    have hb : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    have ha' : p.1 ≤ q := by rw [← e]; exact Nat.le_mul_of_pos_right _ hb
    have hb' : p.2 ≤ q := by rw [← e, mul_comm]; exact Nat.le_mul_of_pos_right _ ha
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, ha'.trans h2⟩,
      mem_Icc.mpr ⟨hb, hb'.trans h2⟩⟩
  calc
    _ = ∑ q ∈ S, ∑ p ∈ q.divisorsAntidiagonal, F p := sum_congr rfl heq
    _ = ∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, F p := (sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ S ×ˢ S, F p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [F]; positivity)
    _ = _ := by
          simp [F, S, harmonicCutoff, sq, sum_product, sum_mul, mul_sum]
          rw [sum_comm]

/-- Pointwise divisor majorant for the Kluyver divisor–Möbius expansion
`∑_{d ∣ q, d ∣ k} d * μ(q / d)`. -/
theorem abs_divisor_moebius_sum_le (q k : ℕ) :
    |∑ d ∈ q.divisors, (if d ∣ k then (d : ℝ) else 0) * (ArithmeticFunction.moebius (q / d) : ℝ)| ≤
      ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 := by
  classical
  calc
    _ ≤ ∑ d ∈ q.divisors,
          |(if d ∣ k then (d : ℝ) else 0) * (ArithmeticFunction.moebius (q / d) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 := by
        refine sum_le_sum fun d _ => ?_
        by_cases hdk : d ∣ k
        · have hmu : |(ArithmeticFunction.moebius (q / d) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / d)
          simp only [ite_eq_left hdk, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ))]
          exact mul_le_of_le_one_right (by positivity : 0 ≤ (d : ℝ)) hmu
        · simp [hdk]

/-- **Single-modulus residue-class budget from a divisor majorant and CRT interval counts.** -/
theorem residue_sum_of_divisor_majorant
    (q s K a : ℕ) (R : ℕ → ℝ) (hs : 0 < s)
    (hmajor : ∀ k ∈ Icc 1 K, |R k| ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0)
    (hcount : ∀ d ∈ q.divisors,
      ((Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)).card ≤ K / (s * d) + 1) :
    (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R k|) ≤
      (q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ) + ∑ d ∈ q.divisors, (d : ℝ) := by
  classical
  have hqDiv (d : ℕ) (hd : d ∈ q.divisors) : 0 < d := Nat.pos_of_mem_divisors hd
  calc
    _ ≤ ∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s),
          ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 :=
        sum_le_sum fun k hk => hmajor k (mem_filter.mp hk).1
    _ = ∑ d ∈ q.divisors,
          ∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s),
            if d ∣ k then (d : ℝ) else 0 := sum_comm
    _ = ∑ d ∈ q.divisors,
          (d : ℝ) * (((Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)).card : ℝ) := by
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter]
        have hfilter :
            ((Icc 1 K).filter (fun k => k % s = a % s)).filter (fun k => d ∣ k) =
              (Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k) := by
          ext k; simp only [mem_filter]; tauto
        rw [hfilter, sum_const, nsmul_eq_mul]
        simp [mul_comm]
    _ ≤ ∑ d ∈ q.divisors, (d : ℝ) * (((K / (s * d) + 1 : ℕ) : ℝ)) := by
        refine sum_le_sum fun d hd => ?_
        have hdpos : 0 < (d : ℝ) := by exact_mod_cast hqDiv d hd
        have hcard :
            (((Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)).card : ℝ) ≤
              ((K / (s * d) + 1 : ℕ) : ℝ) := by exact_mod_cast hcount d hd
        exact mul_le_mul_of_nonneg_left hcard hdpos.le
    _ ≤ ∑ d ∈ q.divisors, ((K : ℝ) / (s : ℝ) + (d : ℝ)) := by
        refine sum_le_sum fun d hd => ?_
        have hdR : 0 < (d : ℝ) := by exact_mod_cast hqDiv d hd
        have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
        have hdiv : ((K / (s * d) : ℕ) : ℝ) ≤ (K : ℝ) / ((s : ℝ) * (d : ℝ)) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le : ((K / (s * d) : ℕ) : ℝ) ≤ _)
        have hmul : (d : ℝ) * ((K / (s * d) : ℕ) : ℝ) ≤ (K : ℝ) / (s : ℝ) := by
          calc
            (d : ℝ) * ((K / (s * d) : ℕ) : ℝ)
              ≤ (d : ℝ) * ((K : ℝ) / ((s : ℝ) * (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv hdR.le
            _ = (K : ℝ) / (s : ℝ) := by field_simp [hsR.ne', hdR.ne']
        push_cast
        nlinarith [hmul]
    _ = (q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ) + ∑ d ∈ q.divisors, (d : ℝ) := by
        rw [sum_add_distrib]
        simp only [sum_const, nsmul_eq_mul]
        ring

/-- **Double-sum residue-class budget over moduli `q ∈ [1, Q]` and `k ≡ a [MOD s]`.** -/
theorem summed_residue_budget
    (Q s K a : ℕ) (R : ℕ → ℕ → ℝ) (hs : 0 < s)
    (hmajor : ∀ q ∈ Icc 1 Q, ∀ k ∈ Icc 1 K,
      |R q k| ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0)
    (hcount : ∀ q ∈ Icc 1 Q, ∀ d ∈ q.divisors,
      ((Icc 1 K).filter (fun k => k % s = a % s ∧ d ∣ k)).card ≤ K / (s * d) + 1) :
    (∑ q ∈ Icc 1 Q,
      (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ)) ≤
      ((K : ℝ) / (s : ℝ)) * harmonicCutoff Q ^ 2 + 2 * (Q : ℝ) := by
  have hTau := divisor_count_average_le_square Q
  have hSigma := sigma_one_average_le_two_mul Q
  have hS : 0 < (s : ℝ) := by exact_mod_cast hs
  have hterm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) ≤
        (q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ) + ∑ d ∈ q.divisors, (d : ℝ) :=
    residue_sum_of_divisor_majorant q s K a (R q) hs
      (fun k hk => hmajor q hq k hk) (hcount q hq)
  have hfactor :
      (∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ)) / (q : ℝ)) =
        ((K : ℝ) / (s : ℝ)) * ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
    field_simp [hqpos.ne', hS.ne']
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,
          ((q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ) + ∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        have hqpos : 0 < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
        exact div_le_div_of_nonneg_right (hterm q hq) hqpos.le
    _ = ((K : ℝ) / (s : ℝ)) * (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)) +
          (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) := by
        calc
          _ = ∑ q ∈ Icc 1 Q,
                (((q.divisors.card : ℝ) * (K : ℝ) / (s : ℝ)) / (q : ℝ) +
                  (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) :=
              sum_congr rfl fun _ _ => add_div _ _ _
          _ = _ := by rw [Finset.sum_add_distrib, hfactor]
    _ ≤ ((K : ℝ) / (s : ℝ)) * harmonicCutoff Q ^ 2 + 2 * (Q : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hTau (by positivity)) hSigma

/-- **Prime-modulus specialization of `summed_residue_budget` when `Q < s`.**
Every divisor `d ∣ q ≤ Q` is automatically coprime to the prime `s`. -/
theorem summed_residue_budget_prime_modulus
    (Q s K a : ℕ) (R : ℕ → ℕ → ℝ) (hprime : Nat.Prime s) (hQs : Q < s)
    (hmajor : ∀ q ∈ Icc 1 Q, ∀ k ∈ Icc 1 K,
      |R q k| ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0) :
    (∑ q ∈ Icc 1 Q,
      (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ)) ≤
      ((K : ℝ) / (s : ℝ)) * harmonicCutoff Q ^ 2 + 2 * (Q : ℝ) := by
  refine summed_residue_budget Q s K a R hprime.pos hmajor ?_
  intro q hq d hd
  have hqpos : 0 < q := (mem_Icc.mp hq).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdq : d ≤ q := Nat.le_of_dvd hqpos (Nat.mem_divisors.mp hd).1
  have hqQ : q ≤ Q := (mem_Icc.mp hq).2
  have hcop : Nat.Coprime s d := hprime.coprime_iff_not_dvd.mpr fun hsd => by
    have hsdle : s ≤ d := Nat.le_of_dvd hdpos hsd
    omega
  exact card_residue_and_dvd_le s d K a hprime.pos hdpos hcop

/-- **Linear sine-kernel majorant**: `|sin θ| ≤ |θ|` bounds `sineKernelWeightedSum` by
`(2 * Q / N) * ∑_{q=1}^Q |R q k| / q`. -/
theorem sine_kernel_weighted_abs_le (Q N k : ℕ) (R : ℕ → ℕ → ℝ) (hN : 0 < N) (hk : 0 < k) :
    |sineKernelWeightedSum Q N k R| ≤
      (2 * (Q : ℝ) / (N : ℝ)) * ∑ q ∈ Icc 1 Q, |R q k| / (q : ℝ) := by
  let A : ℝ := 2 * (Q : ℝ) / (N : ℝ)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hterm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      |R q k *
          (Real.sin (2 * Real.pi * (k : ℝ) * ((Q : ℝ) / ((q : ℝ) * (N : ℝ)))) /
            (Real.pi * (k : ℝ)))| ≤ A * (|R q k| / (q : ℝ)) := by
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
    have hden : 0 < Real.pi * (k : ℝ) := mul_pos Real.pi_pos hkpos
    let θ : ℝ := 2 * Real.pi * (k : ℝ) * ((Q : ℝ) / ((q : ℝ) * (N : ℝ)))
    have hθ : 0 ≤ θ := by dsimp [θ]; positivity
    have hsin : |Real.sin θ| ≤ θ := by
      calc
        |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs (x := θ)
        _ = θ := abs_of_nonneg hθ
    have hkernel : |Real.sin θ| / (Real.pi * (k : ℝ)) ≤ A / (q : ℝ) := by
      calc
        _ ≤ θ / (Real.pi * (k : ℝ)) := div_le_div_of_nonneg_right hsin hden.le
        _ = A / (q : ℝ) := by
          dsimp [θ, A]
          field_simp [hqpos.ne', hNpos.ne', hkpos.ne', hden.ne']
    calc
      _ = |R q k| * |Real.sin θ / (Real.pi * (k : ℝ))| := abs_mul _ _
      _ ≤ |R q k| * (A / (q : ℝ)) := by
        rw [abs_div, abs_of_pos hden]
        exact mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)
      _ = A * (|R q k| / (q : ℝ)) := by ring
  unfold sineKernelWeightedSum
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,
          |R q k *
            (Real.sin (2 * Real.pi * (k : ℝ) * ((Q : ℝ) / ((q : ℝ) * (N : ℝ)))) /
              (Real.pi * (k : ℝ)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 Q, A * (|R q k| / (q : ℝ)) := sum_le_sum hterm
    _ = A * ∑ q ∈ Icc 1 Q, |R q k| / (q : ℝ) := by rw [Finset.mul_sum]

/-- **Composing the linear sine-kernel bound with any explicit residue-class budget `B`.** -/
theorem sine_kernel_residue_sum_of_budget
    (Q N K s a : ℕ) (R : ℕ → ℕ → ℝ) (B : ℝ) (hN : 0 < N)
    (hbudget :
      (∑ q ∈ Icc 1 Q,
        (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ)) ≤ B) :
    (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |sineKernelWeightedSum Q N k R|) ≤
      (2 * (Q : ℝ) / (N : ℝ)) * B := by
  let A : ℝ := 2 * (Q : ℝ) / (N : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s),
          A * ∑ q ∈ Icc 1 Q, |R q k| / (q : ℝ) :=
        sum_le_sum fun k hk => sine_kernel_weighted_abs_le Q N k R hN (mem_Icc.mp (mem_filter.mp hk).1).1
    _ = A * ∑ q ∈ Icc 1 Q,
          (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ) := by
        calc
          _ = ∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s),
                ∑ q ∈ Icc 1 Q, A * (|R q k| / (q : ℝ)) :=
              sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ q ∈ Icc 1 Q,
                ∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), A * (|R q k| / (q : ℝ)) :=
              Finset.sum_comm
          _ = ∑ q ∈ Icc 1 Q,
                A * ((∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ)) := by
              refine sum_congr rfl fun _ _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_div]
          _ = A * ∑ q ∈ Icc 1 Q,
                (∑ k ∈ (Icc 1 K).filter (fun k => k % s = a % s), |R q k|) / (q : ℝ) :=
              (Finset.mul_sum ..).symm
    _ ≤ A * B := mul_le_mul_of_nonneg_left hbudget hA

end GoldbachCircleToolkit.DivisorResidueBudget
