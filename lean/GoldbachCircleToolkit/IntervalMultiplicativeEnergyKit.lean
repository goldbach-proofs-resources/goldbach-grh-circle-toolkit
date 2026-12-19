/-
Copyright (c) 2026 wuyichao71. Released under the Apache 2.0 license.

Elementary counting and Hölder lemmas for bilinear-form arguments.

* `sum_card_divisors_eq` and `sum_card_divisors_le`: Dirichlet's identity
  `Σ_{a ≤ X} d(a) = Σ_{d ≤ X} ⌊X/d⌋`, hence `Σ_{a ≤ X} d(a) ≤ X (1 + log (X + 1))`.
* `energy_le`: the multiplicative energy of two integer intervals,
  `#{(a, m, a', m') ∈ ([1,A] × [1,M])² : a m = a' m'} ≤ A (1 + log (A + 1)) · M (1 + log (M + 1))`.
* `regroupR` and `sum_sq_fibers`: regroup a sum over a finite set by three
  `ZMod q`-valued labels; the squared fiber sizes count pairs in a common fiber.
* `holder3`: Hölder's inequality with the three exponents `ℓ/(ℓ-1)`, `2ℓ`, `2ℓ`
  (for real `ℓ > 1`), in the shape used after a shift-by-`ab` step in
  Bag–Shparlinski type bilinear Kloosterman estimates.

These lemmas were extracted from the author's formalization work on the
bilinear Kloosterman task of the Goldbach problem set (see discussion #8992
of the problem repository). They are task-independent and use only Mathlib.
-/
import Mathlib

namespace GoldbachCircleToolkit.IntervalMultiplicativeEnergy

/-- Harmonic bound `Σ_{1 ≤ k < q} 1/k ≤ 1 + log q`. -/
lemma sum_inv_Ico_le_log (q : ℕ) :
    ∑ k ∈ Finset.Ico 1 q, (1 / (k : ℝ)) ≤ 1 + Real.log q := by
  have hh := harmonic_le_one_add_log q
  have hcast : ((harmonic q : ℚ) : ℝ) = ∑ i ∈ Finset.range q, (1 / ((i : ℝ) + 1)) := by
    rw [harmonic]; push_cast; simp [one_div]
  have hsub : ∑ k ∈ Finset.Ico 1 q, (1 / (k : ℝ)) ≤ ∑ i ∈ Finset.range q, (1 / ((i : ℝ) + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (q - 1), (1 / ((1 + k : ℕ) : ℝ))
        = ∑ k ∈ Finset.range (q - 1), (1 / ((k : ℝ) + 1)) :=
          Finset.sum_congr rfl (fun k _ => by push_cast; ring)
      _ ≤ ∑ i ∈ Finset.range q, (1 / ((i : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le q 1))
            (fun i _ _ => by positivity)
  linarith

/-- Dirichlet: `Σ_{a ≤ X} d(a) = Σ_{d ≤ X} ⌊X/d⌋`. -/
lemma sum_card_divisors_eq (X : ℕ) :
    ∑ a ∈ Finset.Icc 1 X, a.divisors.card = ∑ d ∈ Finset.Icc 1 X, X / d := by
  have h1 : ∀ a ∈ Finset.Icc 1 X, a.divisors.card = ((Finset.Icc 1 X).filter (fun d => d ∣ a)).card := by
    intro a ha
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    constructor
    · rintro ⟨hd, ha0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans ha.2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.card_filter, ← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1

/-- Dirichlet's divisor-sum bound `Σ_{a ≤ X} d(a) ≤ X (1 + log (X + 1))`. -/
lemma sum_card_divisors_le (X : ℕ) :
    ∑ a ∈ Finset.Icc 1 X, (a.divisors.card : ℝ) ≤ X * (1 + Real.log (X + 1)) := by
  have h := sum_card_divisors_eq X
  have hc : ∑ a ∈ Finset.Icc 1 X, (a.divisors.card : ℝ) = ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hc]
  calc ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) * (1 / (d : ℝ)) :=
        Finset.sum_le_sum (fun d _ => by rw [mul_one_div]; exact Nat.cast_div_le)
    _ = (X : ℝ) * ∑ d ∈ Finset.Ico 1 (X + 1), (1 / (d : ℝ)) := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ (X : ℝ) * (1 + Real.log ((X + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Ico_le_log (X + 1)) (Nat.cast_nonneg _)
    _ = (X : ℝ) * (1 + Real.log (X + 1)) := by push_cast; rfl

/-- Submultiplicativity `d(a m) ≤ d(a) d(m)`. -/
lemma card_divisors_mul_le (a m : ℕ) : (a * m).divisors.card ≤ a.divisors.card * m.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- A nonzero `k` has at most `d(k)` representations `k = a m` in a box. -/
lemma card_reps_le (A M k : ℕ) (hk : k ≠ 0) :
    ((Finset.Icc 1 A ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => p.1 * p.2 = k)).card ≤ k.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨⟨p.2, hp'.symm⟩, hk⟩
  · intro p hp p' hp' h
    have e1 := (Finset.mem_filter.mp hp).2
    have e2 := (Finset.mem_filter.mp hp').2
    simp only at h
    have hp1 : 0 < p.1 := by
      have := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1; simp at this; omega
    have h2 : p.2 = p'.2 := by
      have : p.1 * p.2 = p.1 * p'.2 := by rw [e1, h, e2]
      exact Nat.eq_of_mul_eq_mul_left hp1 this
    exact Prod.ext h h2

/-- Multiplicative energy of the intervals `[1, A]` and `[1, M]` (over `ℕ`, no reduction). -/
theorem energy_le (A M : ℕ) :
    (((Finset.Icc 1 A ×ˢ Finset.Icc 1 M) ×ˢ (Finset.Icc 1 A ×ˢ Finset.Icc 1 M)).filter
        (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 = x.2.1 * x.2.2)).card
      ≤ (A : ℝ) * (1 + Real.log (A + 1)) * ((M : ℝ) * (1 + Real.log (M + 1))) := by
  set P := Finset.Icc 1 A ×ˢ Finset.Icc 1 M with hP
  -- fiber over the first pair
  have hfib : ((P ×ˢ P).filter (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 = x.2.1 * x.2.2)).card
      = ∑ p ∈ P, (P.filter (fun p' : ℕ × ℕ => p'.1 * p'.2 = p.1 * p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun p' _ => ?_)
    by_cases h : p.1 * p.2 = p'.1 * p'.2 <;> simp [h, eq_comm]
  have hstep : ∀ p ∈ P, ((P.filter (fun p' : ℕ × ℕ => p'.1 * p'.2 = p.1 * p.2)).card : ℝ)
      ≤ (p.1.divisors.card : ℝ) * p.2.divisors.card := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    simp only [Finset.mem_Icc] at hp'
    have hk : p.1 * p.2 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast (card_reps_le A M (p.1 * p.2) hk).trans (card_divisors_mul_le p.1 p.2)
  have hc : ((((P ×ˢ P).filter (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 = x.2.1 * x.2.2)).card : ℕ) : ℝ)
      ≤ ∑ p ∈ P, (p.1.divisors.card : ℝ) * p.2.divisors.card := by
    rw [hfib]; push_cast; exact Finset.sum_le_sum hstep
  refine hc.trans ?_
  rw [hP, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hA := sum_card_divisors_le A
  have hM := sum_card_divisors_le M
  have hlogA : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)])
  exact mul_le_mul hA hM (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

/-- Regroup a real sum over `D` by three `ZMod q` labels. -/
lemma regroupR {q : ℕ} [NeZero q] {κ : Type*} (D : Finset κ) (σ τ υ : κ → ZMod q)
    (G : ZMod q → ZMod q → ZMod q → ℝ) :
    ∑ k ∈ D, G (σ k) (τ k) (υ k)
      = ∑ s : ZMod q, ∑ t : ZMod q, ∑ u : ZMod q,
          ((D.filter (fun k => σ k = s ∧ τ k = t ∧ υ k = u)).card : ℝ) * G s t u := by
  have h1 : ∀ k ∈ D, G (σ k) (τ k) (υ k)
      = ∑ s : ZMod q, ∑ t : ZMod q, ∑ u : ZMod q,
          (if σ k = s ∧ τ k = t ∧ υ k = u then (1 : ℝ) else 0) * G s t u := by
    intro k _
    rw [Finset.sum_eq_single (σ k), Finset.sum_eq_single (τ k), Finset.sum_eq_single (υ k)]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
    · intro t _ ht; apply Finset.sum_eq_zero; intro u _; simp [Ne.symm ht]
    · simp
    · intro s _ hs; apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro u _
      simp [Ne.symm hs]
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_mul, Finset.sum_boole]

/-- The squared fiber sizes count pairs with equal labels. -/
lemma sum_sq_fibers {q : ℕ} [NeZero q] {κ : Type*} (D : Finset κ) (σ τ υ : κ → ZMod q) :
    ∑ s : ZMod q, ∑ t : ZMod q, ∑ u : ZMod q,
        ((D.filter (fun k => σ k = s ∧ τ k = t ∧ υ k = u)).card : ℝ) ^ (2 : ℝ)
      = ((D ×ˢ D).filter (fun x => σ x.1 = σ x.2 ∧ τ x.1 = τ x.2 ∧ υ x.1 = υ x.2)).card := by
  set F : ZMod q → ZMod q → ZMod q → ℝ := fun s t u =>
    ((D.filter (fun k => σ k = s ∧ τ k = t ∧ υ k = u)).card : ℝ) with hF
  have hpair : (((D ×ˢ D).filter (fun x => σ x.1 = σ x.2 ∧ τ x.1 = τ x.2 ∧ υ x.1 = υ x.2)).card : ℝ)
      = ∑ k ∈ D, F (σ k) (τ k) (υ k) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hF, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    by_cases h : σ k = σ k' ∧ τ k = τ k' ∧ υ k = υ k'
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩)]
  rw [hpair, regroupR D σ τ υ F]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ => ?_)))
  rw [Real.rpow_two, sq]

/-- Hölder with the three exponents `ℓ/(ℓ-1)`, `2ℓ`, `2ℓ`:
`Σ ν X ≤ (Σ ν)^{1-1/ℓ} (Σ ν²)^{1/(2ℓ)} (Σ X^{2ℓ})^{1/(2ℓ)}` for nonnegative `ν`, `X`. -/
lemma holder3 {ι : Type*} (s : Finset ι) (ν X : ι → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i) (hX : ∀ i ∈ s, 0 ≤ X i)
    (ℓ : ℝ) (hℓ : 1 < ℓ) :
    ∑ i ∈ s, ν i * X i ≤ (∑ i ∈ s, ν i) ^ ((ℓ - 1) / ℓ) *
      (∑ i ∈ s, ν i ^ (2 : ℝ)) ^ (1 / (2 * ℓ)) * (∑ i ∈ s, X i ^ (2 * ℓ)) ^ (1 / (2 * ℓ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 0 < ℓ - 1 := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hℓ1ne : ℓ - 1 ≠ 0 := hℓ1.ne'
  -- step 1: Hölder with exponents ℓ/(ℓ-1) and ℓ
  have hpq : (ℓ / (ℓ - 1)).HolderConjugate ℓ := (Real.HolderConjugate.conjExponent hℓ).symm
  have s1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := fun i => ν i ^ ((ℓ - 1) / ℓ))
    (g := fun i => ν i ^ (1 / ℓ) * X i) hpq
    (fun i hi => Real.rpow_nonneg (hν i hi) _)
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hν i hi) _) (hX i hi))
  have eL : ∑ i ∈ s, ν i ^ ((ℓ - 1) / ℓ) * (ν i ^ (1 / ℓ) * X i) = ∑ i ∈ s, ν i * X i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have e1 : (ℓ - 1) / ℓ + 1 / ℓ = 1 := by field_simp; ring
    rw [← mul_assoc, ← Real.rpow_add' (hν i hi) (by rw [e1]; norm_num), e1, Real.rpow_one]
  have eA : ∑ i ∈ s, (ν i ^ ((ℓ - 1) / ℓ)) ^ (ℓ / (ℓ - 1)) = ∑ i ∈ s, ν i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Real.rpow_mul (hν i hi), show (ℓ - 1) / ℓ * (ℓ / (ℓ - 1)) = 1 by field_simp, Real.rpow_one]
  have eB : ∑ i ∈ s, (ν i ^ (1 / ℓ) * X i) ^ ℓ = ∑ i ∈ s, ν i * X i ^ ℓ := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (hν i hi) _) (hX i hi), ← Real.rpow_mul (hν i hi),
      show 1 / ℓ * ℓ = 1 by field_simp, Real.rpow_one]
  have eC' : 1 / (ℓ / (ℓ - 1)) = (ℓ - 1) / ℓ := by field_simp
  rw [eL, eA, eB, eC'] at s1
  -- step 2: Cauchy–Schwarz on Σ ν X^ℓ
  have s2 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := ν) (g := fun i => X i ^ ℓ)
    Real.HolderConjugate.two_two hν (fun i hi => Real.rpow_nonneg (hX i hi) _)
  have eD : ∑ i ∈ s, (X i ^ ℓ) ^ (2 : ℝ) = ∑ i ∈ s, X i ^ (2 * ℓ) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Real.rpow_mul (hX i hi), mul_comm]
  rw [eD] at s2
  have hA0 : 0 ≤ ∑ i ∈ s, ν i ^ (2 : ℝ) := Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hν i hi) _)
  have hB0 : 0 ≤ ∑ i ∈ s, X i ^ (2 * ℓ) := Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hX i hi) _)
  have hS0 : 0 ≤ ∑ i ∈ s, ν i * X i ^ ℓ :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hν i hi) (Real.rpow_nonneg (hX i hi) _))
  have s3 : (∑ i ∈ s, ν i * X i ^ ℓ) ^ (1 / ℓ)
      ≤ (∑ i ∈ s, ν i ^ (2 : ℝ)) ^ (1 / (2 * ℓ)) * (∑ i ∈ s, X i ^ (2 * ℓ)) ^ (1 / (2 * ℓ)) := by
    refine (Real.rpow_le_rpow hS0 s2 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _), ← Real.rpow_mul hA0,
      ← Real.rpow_mul hB0, show (1 : ℝ) / 2 * (1 / ℓ) = 1 / (2 * ℓ) by field_simp]
  have hN0 : 0 ≤ (∑ i ∈ s, ν i) ^ ((ℓ - 1) / ℓ) :=
    Real.rpow_nonneg (Finset.sum_nonneg hν) _
  calc ∑ i ∈ s, ν i * X i ≤ (∑ i ∈ s, ν i) ^ ((ℓ - 1) / ℓ) * (∑ i ∈ s, ν i * X i ^ ℓ) ^ (1 / ℓ) := s1
    _ ≤ (∑ i ∈ s, ν i) ^ ((ℓ - 1) / ℓ) * ((∑ i ∈ s, ν i ^ (2 : ℝ)) ^ (1 / (2 * ℓ)) *
          (∑ i ∈ s, X i ^ (2 * ℓ)) ^ (1 / (2 * ℓ))) := mul_le_mul_of_nonneg_left s3 hN0
    _ = _ := by ring

end GoldbachCircleToolkit.IntervalMultiplicativeEnergy
