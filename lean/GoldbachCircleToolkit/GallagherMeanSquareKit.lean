import Mathlib

/-!
# Gallagher's Lemma on the Real Line

This module formalizes Gallagher's discrete-to-continuous mean-square inequality for
exponential sums over finite sets of natural numbers:

For any `I : Finset ℕ`, coefficient sequence `c : ℕ → ℂ`, and integer `H ≥ 1`,
`∫ β in Set.Icc (-(1 / (2 * H))) (1 / (2 * H)), ‖∑ m ∈ I, c m * e(m β)‖^2`
is bounded above by
`(Real.pi / 2)^2 / H^2 * ∫ y : ℝ, ‖∑ m ∈ I with y < m ≤ y + H, c m‖^2`.

Main public declarations in `GoldbachCircleToolkit.GallagherMeanSquare`:
* `eC`, `eC_add`, `eC_sub`, `norm_eC`, `integral_eC_int`
* `parseval_int_half`: Parseval identity on `[-1/2, 1/2]` for integer frequencies
* `norm_dirichlet_kernel_ge`: `(2 / Real.pi) * H ≤ ‖∑ r < H, e(-r β)‖` on `|β| ≤ 1 / (2 * H)`
* `gallagher_mean_square_nat`: Gallagher's mean-square lemma for integer `H ≥ 1`

Contributed by `@xiyveyveyve` under Apache-2.0 (distilled from independent
formalization work in `goldbach-proofs`).
-/

namespace GoldbachCircleToolkit.GallagherMeanSquare

open scoped BigOperators Topology Interval
open MeasureTheory Set Complex Classical

noncomputable section

/-- Additive character `e(x) = exp(2 π i x)`. -/
def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * star (eC y) := by
  unfold eC
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma integral_eC_int (k : ℤ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), eC ((k : ℝ) * β)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eC]
    norm_num
  · have h2pi : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hfun : (fun β : ℝ => eC ((k : ℝ) * β)) =
        fun β : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (β : ℂ)) := by
      funext β; unfold eC; push_cast; ring_nf
    rw [hfun, integral_exp_mul_complex h2pi, ite_eq_right hk]
    have hdiff : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by
      have h1 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 / 2 : ℝ) : ℂ) -
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [← sub_eq_zero]
      have hfac : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) *
            Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; linear_combination h1
      rw [hfac, Complex.exp_int_mul_two_pi_mul_I, one_mul, sub_self]
    rw [hdiff, sub_self, zero_div]

/-- Finite Parseval on `[-1/2, 1/2]` for an integer-indexed exponential polynomial. -/
lemma parseval_int_half (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖∑ k ∈ S, a k * eC ((k : ℝ) * β)‖ ^ 2) =
      ∑ k ∈ S, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have hnorm : ∀ β : ℝ,
      ((‖∑ k ∈ S, a k * eC ((k : ℝ) * β)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ j ∈ S, a k * star (a j) * eC (((k - j : ℤ) : ℝ) * β) := by
    intro β
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      mul_comm, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, show ((k - j : ℤ) : ℝ) * β = (k : ℝ) * β - (j : ℝ) * β by push_cast; ring, eC_sub]
    ring
  simp_rw [hnorm]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ j ∈ S,
          (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), a k * star (a j) * eC (((k - j : ℤ) : ℝ) * β)) =
            if j = k then ((‖a k‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro j _
        rw [intervalIntegral.integral_const_mul, integral_eC_int]
        by_cases hjk : j = k
        · subst hjk
          simp only [sub_self, ite_true, one_mul, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_conj_mul_self, mul_comm, Complex.star_def]
        · have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
          simp [hne, hjk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S k, ite_eq_left hk]
    · intro j _
      exact (Continuous.intervalIntegrable (by unfold eC; fun_prop) _ _)
  · intro k _
    exact (Continuous.intervalIntegrable (by unfold eC; fun_prop) _ _)

/-- Lower bound on the Dirichlet kernel `‖∑_{r=0}^{H-1} e(-r β)‖ ≥ (2/π) H` for `|β| ≤ 1/(2H)`. -/
lemma norm_dirichlet_kernel_ge {H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ : |β| ≤ 1 / (2 * (H : ℝ))) :
    (2 / Real.pi) * (H : ℝ) ≤ ‖∑ r ∈ Finset.range H, eC (-(r : ℝ) * β)‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  by_cases hβ0 : β = 0
  · subst hβ0
    simp only [mul_zero, eC, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
    nlinarith
  · have hβpos : 0 < |β| := abs_pos.mpr hβ0
    have hgeom : (∑ r ∈ Finset.range H, eC (-(r : ℝ) * β)) * (1 - eC (-β)) = 1 - eC (-(H : ℝ) * β) := by
      have hpow : ∀ r : ℕ, eC (-(r : ℝ) * β) = (eC (-β)) ^ r := by
        intro r
        induction r with
        | zero => simp [eC]
        | succ r ih =>
          rw [pow_succ, ← ih, ← eC_add]
          congr 1; push_cast; ring
      simp_rw [hpow]
      rw [geom_sum_mul_neg]
    have hnorm_sub : ∀ x : ℝ, ‖1 - eC (-x)‖ = 2 * |Real.sin (Real.pi * x)| := by
      intro x
      have hexp : 1 - eC (-x) =
          eC (-x / 2) * (eC (x / 2) - eC (-x / 2)) := by
        rw [mul_sub, ← eC_add, ← eC_add]
        have h1 : -x / 2 + x / 2 = 0 := by ring
        have h2 : -x / 2 + -x / 2 = -x := by ring
        rw [h1, h2]; simp [eC]
      have hsin : eC (x / 2) - eC (-x / 2) = (2 * Complex.I) * (Real.sin (Real.pi * x) : ℂ) := by
        unfold eC
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((x / 2 : ℝ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-x / 2 : ℝ) : ℂ) = -(((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, h2]
        have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        field_simp [hI]
        rw [Complex.I_sq]
        ring
      rw [hexp, norm_mul, norm_eC, one_mul, hsin, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 := congrArg norm hgeom
    rw [norm_mul, hnorm_sub β, show -(H : ℝ) * β = -((H : ℝ) * β) by ring, hnorm_sub ((H : ℝ) * β)] at h1
    have hsin_hi : |Real.sin (Real.pi * β)| ≤ Real.pi * |β| := by
      have := Real.abs_sin_le_abs (x := Real.pi * β)
      rwa [abs_mul, abs_of_pos Real.pi_pos] at this
    have harg_le : Real.pi * ((H : ℝ) * |β|) ≤ Real.pi / 2 := by
      have : (H : ℝ) * |β| ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hβ hHpos.le
        have hrw : (H : ℝ) * (1 / (2 * (H : ℝ))) = 1 / 2 := by field_simp [hHpos.ne']
        linarith
      nlinarith [Real.pi_pos]
    have hsin_lo : (2 / Real.pi) * (Real.pi * ((H : ℝ) * |β|)) ≤ |Real.sin (Real.pi * ((H : ℝ) * β))| := by
      have habs : |Real.sin (Real.pi * ((H : ℝ) * β))| = Real.sin (Real.pi * ((H : ℝ) * |β|)) := by
        rcases le_or_gt 0 β with h0 | h0
        · rw [abs_of_nonneg h0] at harg_le ⊢
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos, harg_le]))]
        · rw [abs_of_neg h0] at harg_le ⊢
          have heq : Real.pi * ((H : ℝ) * (-β)) = -(Real.pi * ((H : ℝ) * β)) := by ring
          have hnegβ : 0 < -β := by linarith
          have hnn : 0 ≤ Real.sin (-(Real.pi * ((H : ℝ) * β))) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by rw [← heq]; positivity) (by linarith [Real.pi_pos, harg_le])
          rw [heq, ← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
      rw [habs]
      exact Real.mul_le_sin (by positivity) harg_le
    have hden_pos : 0 < 2 * |Real.sin (Real.pi * β)| := by
      have hlt : Real.pi * |β| ≤ Real.pi / 2 := by
        have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        nlinarith [Real.pi_pos]
      have hs : 0 < Real.sin (Real.pi * |β|) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have habs : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
        rcases le_or_gt 0 β with h0 | h0
        · rw [abs_of_nonneg h0] at hs ⊢
          rw [abs_of_nonneg hs.le]
        · rw [abs_of_neg h0] at hs ⊢
          have heq : Real.pi * (-β) = -(Real.pi * β) := by ring
          rw [heq] at hs ⊢
          rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hs.le]
      rw [habs]; positivity
    have hmul : (2 / Real.pi) * (H : ℝ) * (2 * |Real.sin (Real.pi * β)|) ≤
        2 * |Real.sin (Real.pi * ((H : ℝ) * β))| := by
      calc (2 / Real.pi) * (H : ℝ) * (2 * |Real.sin (Real.pi * β)|)
          ≤ (2 / Real.pi) * (H : ℝ) * (2 * (Real.pi * |β|)) := by gcongr
        _ = 2 * ((2 / Real.pi) * (Real.pi * ((H : ℝ) * |β|))) := by field_simp [Real.pi_ne_zero]
        _ ≤ 2 * |Real.sin (Real.pi * ((H : ℝ) * β))| := by gcongr
    rw [← h1] at hmul
    exact le_of_mul_le_mul_right hmul hden_pos

/-- Gallagher's lemma for integer `H ≥ 1`. -/
theorem gallagher_mean_square_nat (I : Finset ℕ) (c : ℕ → ℂ) {H : ℕ} (hH : 1 ≤ H) :
    ∫ β in Set.Icc (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))),
      ‖∑ m ∈ I, c m * eC ((m : ℝ) * β)‖ ^ 2 ≤
      (Real.pi / 2) ^ 2 / (H : ℝ) ^ 2 *
        ∫ y : ℝ, ‖∑ m ∈ I.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + (H : ℝ)), c m‖ ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let S : ℝ → ℂ := fun β => ∑ m ∈ I, c m * eC ((m : ℝ) * β)
  let D : ℝ → ℂ := fun β => ∑ r ∈ Finset.range H, eC (-(r : ℝ) * β)
  let M : ℕ := I.sup id + 1
  let Kset : Finset ℤ := Finset.Icc (-(H : ℤ)) (M : ℤ)
  let a : ℤ → ℂ := fun k => ∑ m ∈ I.filter (fun m : ℕ => k ≤ (m : ℤ) ∧ (m : ℤ) < k + (H : ℤ)), c m
  have hprod_eq : ∀ β : ℝ, D β * S β = ∑ k ∈ Kset, a k * eC ((k : ℝ) * β) := by
    intro β
    dsimp only [D, S, a]
    rw [Finset.sum_mul_sum]
    have hlhs : (∑ r ∈ Finset.range H, ∑ m ∈ I, eC (-(r : ℝ) * β) * (c m * eC ((m : ℝ) * β))) =
        ∑ m ∈ I, ∑ r ∈ Finset.range H, c m * eC ((((m : ℤ) - (r : ℤ) : ℤ) : ℝ) * β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
      have h1 : (((m : ℤ) - (r : ℤ) : ℤ) : ℝ) * β = -(r : ℝ) * β + (m : ℝ) * β := by push_cast; ring
      rw [h1, eC_add]; ring
    rw [hlhs]
    have hrhs : (∑ k ∈ Kset, (∑ m ∈ I.filter (fun m : ℕ => k ≤ (m : ℤ) ∧ (m : ℤ) < k + (H : ℤ)), c m) * eC ((k : ℝ) * β)) =
        ∑ m ∈ I, ∑ k ∈ Kset.filter (fun k : ℤ => k ≤ (m : ℤ) ∧ (m : ℤ) < k + (H : ℤ)), c m * eC ((k : ℝ) * β) := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun m hm => ?_
    refine Finset.sum_bij (fun r _ => (m : ℤ) - (r : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr
      have hrH : r < H := Finset.mem_range.mp hr
      have hmM : m ≤ M := (Finset.le_sup (f := id) hm).trans (Nat.le_succ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
    · intro r1 _ r2 _ h; omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
      refine ⟨((m : ℤ) - k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _; rfl
  have hsub : Set.Icc (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    intro β hβ
    have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hdiv : 1 / (2 * (H : ℝ)) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hS_cont : Continuous (fun β : ℝ => ‖S β‖ ^ 2) := by
    have : Continuous S := by dsimp [S]; unfold eC; fun_prop
    exact this.norm.pow 2
  have hDS_cont : Continuous (fun β : ℝ => ‖D β * S β‖ ^ 2) := by
    have h1 : Continuous D := by dsimp [D]; unfold eC; fun_prop
    have h2 : Continuous S := by dsimp [S]; unfold eC; fun_prop
    exact (h1.mul h2).norm.pow 2
  have hstep1 : ((2 / Real.pi) * (H : ℝ)) ^ 2 *
      ∫ β in Set.Icc (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))), ‖S β‖ ^ 2 ≤
      ∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖D β * S β‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have hle1 : ∫ β in Set.Icc (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))),
          ((2 / Real.pi) * (H : ℝ)) ^ 2 * ‖S β‖ ^ 2 ≤
        ∫ β in Set.Icc (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))), ‖D β * S β‖ ^ 2 := by
      refine setIntegral_mono_on (hS_cont.const_mul _).continuousOn.integrableOn_Icc
        hDS_cont.continuousOn.integrableOn_Icc measurableSet_Icc fun β hβ => ?_
      rw [norm_mul]
      have habs : |β| ≤ 1 / (2 * (H : ℝ)) := abs_le.mpr hβ
      have hD := norm_dirichlet_kernel_ge hH habs
      calc ((2 / Real.pi) * (H : ℝ)) ^ 2 * ‖S β‖ ^ 2
          = ((2 / Real.pi) * (H : ℝ) * ‖S β‖) ^ 2 := by ring
        _ ≤ (‖D β‖ * ‖S β‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) 2
    exact hle1.trans (setIntegral_mono_set hDS_cont.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub))
  have hstep2 : ∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖D β * S β‖ ^ 2 =
      ∑ k ∈ Kset, ‖a k‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [hprod_eq]
    exact parseval_int_half Kset a
  have hstep3 : ∑ k ∈ Kset, ‖a k‖ ^ 2 ≤
      ∫ y : ℝ, ‖∑ m ∈ I.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + (H : ℝ)), c m‖ ^ 2 := by
    let F : ℝ → ℝ := fun y => ‖∑ m ∈ I.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + (H : ℝ)), c m‖ ^ 2
    have hconst_on : ∀ k : ℤ, ∀ y ∈ Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ), F y = ‖a k‖ ^ 2 := by
      intro k y hy
      dsimp only [F, a]
      have hfilt : I.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + (H : ℝ)) =
          I.filter (fun m : ℕ => k ≤ (m : ℤ) ∧ (m : ℤ) < k + (H : ℤ)) := by
        ext m
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have h1 : ((k - 1 : ℤ) : ℝ) ≤ y := hy.1
        have h2 : y < (k : ℝ) := hy.2
        constructor
        · intro ⟨hym, hmy⟩
          have hkm : k - 1 < (m : ℤ) := by exact_mod_cast (lt_of_le_of_lt h1 hym)
          have hmk : (m : ℤ) < k + (H : ℤ) := by
            have : ((m : ℤ) : ℝ) < ((k + (H : ℤ) : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · intro ⟨hkm, hmk⟩
          constructor
          · have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            linarith
          · have : (m : ℤ) ≤ (k - 1) + (H : ℤ) := by omega
            have hle : (m : ℝ) ≤ ((k - 1 : ℤ) : ℝ) + (H : ℝ) := by exact_mod_cast this
            linarith
      rw [hfilt]
    let U : Set ℝ := ⋃ k ∈ Kset, Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)
    have hF_piece : ∀ k ∈ Kset, IntegrableOn F (Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)) volume := by
      intro k _
      exact (integrableOn_const (by simp : volume (Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)) ≠ ⊤)).congr_fun
        (fun y hy => (hconst_on k y hy).symm) measurableSet_Ico
    have hF_U : IntegrableOn F U volume := by
      dsimp only [U]
      have hgen : ∀ S : Finset ℤ, (∀ k ∈ S, IntegrableOn F (Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)) volume) →
          IntegrableOn F (⋃ k ∈ S, Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)) volume := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert k s _ ih =>
          intro hs
          rw [Finset.set_biUnion_insert]
          exact (hs k (Finset.mem_insert_self k s)).union (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact hgen Kset hF_piece
    have hF_zero_out : ∀ y, y ∉ U → F y = 0 := by
      intro y hy
      dsimp only [F]
      have hemp : I.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + (H : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm ⟨hym, hmy⟩
        let k : ℤ := ⌊y⌋ + 1
        have hy_mem : y ∈ Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ) := by
          simp only [k, add_sub_cancel_right, Set.mem_Ico, Int.cast_add, Int.cast_one]
          exact ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
        have hmM : m ≤ M := (Finset.le_sup (f := id) hm).trans (Nat.le_succ _)
        have hk_lo : -(H : ℤ) ≤ k := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have : -((H : ℤ) : ℝ) < (k : ℝ) := by
            have := hy_mem.2; push_cast; linarith
          have : -(H : ℤ) < k := by exact_mod_cast this
          omega
        have hk_hi : k ≤ (M : ℤ) := by
          have hlt : ((k - 1 : ℤ) : ℝ) < (m : ℝ) := lt_of_le_of_lt hy_mem.1 hym
          have : k - 1 < (m : ℤ) := by exact_mod_cast hlt
          omega
        have hkK : k ∈ Kset := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
        exact hy (Set.mem_biUnion hkK hy_mem)
      simp [hemp]
    have hF_int : Integrable F volume := by
      have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion Kset fun _ _ => measurableSet_Ico
      have hF_ind : Integrable (U.indicator F) volume :=
        (MeasureTheory.integrable_indicator_iff hU_meas).mpr hF_U
      refine hF_ind.congr (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hF_zero_out y hy]
    have hU_eq : ∫ y : ℝ, F y = ∫ y in U, F y := by
      have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion Kset fun _ _ => measurableSet_Ico
      rw [← MeasureTheory.integral_indicator hU_meas]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hF_zero_out y hy]
    have hdisj : Set.PairwiseDisjoint (Kset : Set ℤ) (fun k => Set.Ico ((k - 1 : ℤ) : ℝ) (k : ℝ)) := by
      intro k1 _ k2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      have h1 : k1 - 1 < k2 := by
        have : ((k1 - 1 : ℤ) : ℝ) < (k2 : ℝ) := lt_of_le_of_lt hy1.1 hy2.2
        exact_mod_cast this
      have h2 : k2 - 1 < k1 := by
        have : ((k2 - 1 : ℤ) : ℝ) < (k1 : ℝ) := lt_of_le_of_lt hy2.1 hy1.2
        exact_mod_cast this
      omega
    rw [hU_eq]
    dsimp only [U]
    rw [MeasureTheory.integral_biUnion_finset Kset (fun _ _ => measurableSet_Ico) hdisj hF_piece]
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [setIntegral_congr_fun measurableSet_Ico (fun y hy => hconst_on k y hy),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by push_cast; linarith)]
    push_cast; ring
  have hfac_pos : 0 < ((2 / Real.pi) * (H : ℝ)) ^ 2 := by positivity
  have hfac_eq : (Real.pi / 2) ^ 2 / (H : ℝ) ^ 2 = (((2 / Real.pi) * (H : ℝ)) ^ 2)⁻¹ := by
    field_simp [Real.pi_ne_zero, hHpos.ne']
  rw [hfac_eq, inv_mul_eq_div, le_div_iff₀' hfac_pos]
  exact hstep1.trans (hstep2.le.trans hstep3)

end

end GoldbachCircleToolkit.GallagherMeanSquare
