/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

The translated dyadic grid application comes from @zxcipo753, toolkit issue #524, §1.
We prove the finite sampling identity for general integer frequencies and strides.
-/
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

open GoldbachCircleToolkit.ContinuousParseval
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.GridMomentTransfer

variable {q : ℕ} [NeZero q] {d : ℕ} {β : ℝ}

/-- Keep continuity with the quadrature formula so the latter can be summed termwise. -/
private def ExactGrid (q : ℕ) [NeZero q] (d : ℕ) (β : ℝ) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧
    (∑ u : ZMod q, f (β + d * (u.val : ℝ) / q)) = q * ∫ t in (0 : ℝ)..1, f t

private lemma exactGrid_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, ExactGrid q d β (f i)) :
    ExactGrid q d β (fun t => ∑ i ∈ s, f i t) := by
  refine ⟨continuous_finsetSum _ (fun i hi => (h i hi).1), ?_⟩
  rw [Finset.sum_comm, intervalIntegral.integral_finsetSum
    (fun i hi => (h i hi).1.intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).2)

private lemma exactGrid_mul (a : ℂ) {f : ℝ → ℂ} (h : ExactGrid q d β f) :
    ExactGrid q d β (fun t => a * f t) := by
  refine ⟨continuous_const.mul h.1, ?_⟩
  rw [← Finset.mul_sum, h.2, intervalIntegral.integral_const_mul, mul_left_comm]

/-- Below the first nonzero multiple of the effective grid size, only the constant
frequency has nonzero sum. A non-coprime stride repeats each distinct sample. -/
private lemma exactGrid_char (m : ℤ) (hm : m.natAbs < q / q.gcd d) :
    ExactGrid q d β (fun t => eChar ((m : ℝ) * t)) := by
  refine ⟨continuous_eChar.comp (continuous_const.mul continuous_id), ?_⟩
  rw [integral_eChar_int_unit]
  by_cases h : m = 0
  · simp [h, eChar_zero, ZMod.card]
  have hne : ((↑d * m : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    apply (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h) hm)
    apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q d)
      (Nat.gcd_pos_of_pos_left d (NeZero.pos q))).2
    apply Nat.dvd_gcd_mul_iff_dvd_mul.2
    simpa [Int.natAbs_mul] using (Int.natCast_dvd.mp hdvd)
  have hterm (u : ZMod q) :
      eChar ((m : ℝ) * (β + d * (u.val : ℝ) / q)) =
        eChar (m * β) * ZMod.stdAddChar (u * ((↑d * m : ℤ) : ZMod q)) := by
    rw [mul_add, eChar_add]
    congr 1
    have hu : u * ((↑d * m : ℤ) : ZMod q) = ((↑u.val * (↑d * m) : ℤ) : ZMod q) := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hu, ZMod.stdAddChar_coe, eChar]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  rw [ite_eq_right hne, ite_eq_right h]
  simp

/-- Discrete orthogonality on a translated grid below its first nonzero alias.
This is the character case of the quadrature argument, useful independently of
even moments, for instance in finite Riesz products. -/
theorem grid_eChar_sum_zero (β : ℝ) (d : ℕ) (m : ℤ) (hm : m ≠ 0)
    (hsize : m.natAbs < q / q.gcd d) :
    ∑ u : ZMod q, eChar (m * (β + d * (u.val : ℝ) / q)) = 0 := by
  rw [(exactGrid_char (β := β) m hsize).2, integral_eChar_int_unit, ite_eq_right hm, mul_zero]

variable {ι : Type*} {D : ℕ}

/-- Each pair of factors adds one frequency difference to the running mode.
Keeping that mode in the induction hypothesis avoids enumerating tuples. -/
private lemma exactGrid_twisted (s : Finset ι) (n : ι → ℤ) (w : ι → ℂ)
    (hD : ∀ i ∈ s, ∀ j ∈ s, (n i - n j).natAbs ≤ D)
    (k : ℕ) (m : ℤ) (hk : m.natAbs + k * D < q / q.gcd d) :
    ExactGrid q d β (fun t => eChar (m * t) *
      ((∑ i ∈ s, w i * eChar (n i * t)) * conj (∑ i ∈ s, w i * eChar (n i * t))) ^ k) := by
  induction k generalizing m with
  | zero => simpa using exactGrid_char (β := β) (q := q) (d := d) m (by simpa using hk)
  | succ k ih =>
    let F := fun t : ℝ => ∑ i ∈ s, w i * eChar (n i * t)
    have expand : (fun t : ℝ => eChar (m * t) * (F t * conj (F t)) ^ (k + 1)) =
        fun t => ∑ i ∈ s, ∑ j ∈ s, (w i * conj (w j)) *
          (eChar (((m + (n i - n j) : ℤ) : ℝ) * t) * (F t * conj (F t)) ^ k) := by
      funext t
      rw [pow_succ, ← mul_assoc]
      conv_lhs =>
        rhs
        unfold F
        rw [map_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, conj_eChar, Int.cast_add, Int.cast_sub, add_mul, sub_mul, sub_eq_add_neg,
        eChar_add, eChar_add]
      ring
    rw [expand]
    refine exactGrid_sum s _ fun i hi => exactGrid_sum s _ fun j hj => exactGrid_mul _ ?_
    apply ih
    have := Int.natAbs_add_le m (n i - n j)
    have := hD i hi j hj
    rw [Nat.succ_mul] at hk
    omega

/-- The mean of the 2k-th powers of the norms on a translated grid of stride d
equals the circle moment when k times the frequency diameter is strictly below
the number of distinct samples. Repeated frequencies are allowed. -/
theorem grid_even_moment_eq_integral (s : Finset ι) (n : ι → ℤ) (w : ι → ℂ)
    (β : ℝ) (d k : ℕ) (hD : ∀ i ∈ s, ∀ j ∈ s, (n i - n j).natAbs ≤ D)
    (hk : k * D < q / q.gcd d) :
    (∑ u : ZMod q, ‖∑ i ∈ s, w i * eChar (n i * (β + d * (u.val : ℝ) / q))‖ ^ (2 * k)) =
      q * ∫ t in (0 : ℝ)..1, ‖∑ i ∈ s, w i * eChar (n i * t)‖ ^ (2 * k) := by
  have h := (exactGrid_twisted (q := q) (d := d) (β := β) s n w hD k 0 (by simpa using hk)).2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← intervalIntegral.integral_ofReal, pow_mul, Complex.ofReal_pow]
  simpa only [Int.cast_zero, zero_mul, eChar_zero, one_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using h

/-- A large-value count on the grid from a continuous moment. This counts residues
with multiplicity even if the stride is not coprime to the modulus. -/
theorem card_large_grid_mul_pow_le (s : Finset ι) (n : ι → ℤ) (w : ι → ℂ)
    (β : ℝ) (d k : ℕ) (hD : ∀ i ∈ s, ∀ j ∈ s, (n i - n j).natAbs ≤ D)
    (hk : k * D < q / q.gcd d) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun u : ZMod q =>
      R ≤ ‖∑ i ∈ s, w i * eChar (n i * (β + d * (u.val : ℝ) / q))‖).card : ℝ) * R ^ (2 * k) ≤
      q * ∫ t in (0 : ℝ)..1, ‖∑ i ∈ s, w i * eChar (n i * t)‖ ^ (2 * k) := by
  let g (u : ZMod q) := ‖∑ i ∈ s, w i * eChar (n i * (β + d * (u.val : ℝ) / q))‖
  let A := Finset.univ.filter fun u => R ≤ g u
  rw [← grid_even_moment_eq_integral s n w β d k hD hk]
  calc
    (A.card : ℝ) * R ^ (2 * k) = ∑ _u ∈ A, R ^ (2 * k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A, g u ^ (2 * k) := Finset.sum_le_sum fun _ hu =>
      pow_le_pow_left₀ hR (Finset.mem_filter.mp hu).2 _
    _ ≤ ∑ u, g u ^ (2 * k) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) fun u _ _ => pow_nonneg (norm_nonneg _) _

end GoldbachCircleToolkit.GridMomentTransfer
