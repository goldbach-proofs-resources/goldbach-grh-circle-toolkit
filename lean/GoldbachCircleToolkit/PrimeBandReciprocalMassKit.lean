import Mathlib

/-! A finite, elementary reciprocal-mass bound for prime intervals whose
endpoints have a fixed power ratio. The proof uses the divisor identity for
the von Mangoldt function and needs no prime number theorem. -/

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.PrimeBandReciprocalMass

/-- Primes in (lo, hi] after removing prime divisors of N. -/
noncomputable def puncturedBand (N : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊hi⌋₊).filter (fun p => lo < (p : ℝ) ∧ ¬ p ∣ N)

private theorem divisor_reindex (M : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 M, ∑ d ∈ n.divisors, F d (n / d)) =
      ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), F d e := by
  classical
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 1 M).sigma (fun n => n.divisors)
  let T : Finset (Σ _ : ℕ, ℕ) := (Icc 1 M).sigma (fun d => Icc 1 (M / d))
  have hprops (x : Σ _ : ℕ, ℕ) (hx : x ∈ S) :
      1 ≤ x.1 ∧ x.1 ≤ M ∧ x.2 ∣ x.1 ∧ 1 ≤ x.2 ∧ 1 ≤ x.1 / x.2 := by
    obtain ⟨hn, hd⟩ := mem_sigma.mp hx
    have hn' := mem_Icc.mp hn
    have hd' := Nat.mem_divisors.mp hd
    refine ⟨hn'.1, hn'.2, hd'.1, Nat.pos_of_mem_divisors hd, ?_⟩
    exact Nat.div_pos (Nat.le_of_dvd hn'.1 hd'.1) (Nat.pos_of_mem_divisors hd)
  have hs :
      (∑ x ∈ S, F x.2 (x.1 / x.2)) = ∑ y ∈ T, F y.1 y.2 := by
    apply sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
    · intro x hx
      have hp := hprops x hx
      apply mem_sigma.mpr
      refine ⟨mem_Icc.mpr ⟨hp.2.2.2.1, ?_⟩,
        mem_Icc.mpr ⟨hp.2.2.2.2, ?_⟩⟩
      · exact (Nat.le_of_dvd hp.1 hp.2.2.1).trans hp.2.1
      · exact Nat.div_le_div_right hp.2.1
    · intro x hx y hy hxy
      have hx' := hprops x hx
      have hy' := hprops y hy
      have hd : x.2 = y.2 := congrArg Sigma.fst hxy
      have he : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd hxy
      have he' : x.1 / y.2 = y.1 / y.2 := by simpa [hd] using he
      have hn : x.1 = y.1 := by
        calc
          x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx'.2.2.1).symm
          _ = y.2 * (x.1 / y.2) := by rw [hd]
          _ = y.2 * (y.1 / y.2) := by rw [he']
          _ = y.1 := Nat.mul_div_cancel' hy'.2.2.1
      cases x
      cases y
      simp_all
    · rintro ⟨d, e⟩ hy
      have hy' : d ∈ Icc 1 M ∧ e ∈ Icc 1 (M / d) := by
        simpa only [T, mem_sigma] using hy
      rcases hy' with ⟨hd, he⟩
      have hdp := mem_Icc.mp hd
      have hep := mem_Icc.mp he
      have hdp0 : 0 < d := by omega
      have hde0 : e * d ≤ M := (Nat.le_div_iff_mul_le hdp0).mp hep.2
      have hde : d * e ≤ M := by simpa [Nat.mul_comm] using hde0
      refine ⟨⟨d * e, d⟩, ?_, ?_⟩
      · apply mem_sigma.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hdp.1 hep.1, hde⟩, ?_⟩
        exact Nat.mem_divisors.mpr
          ⟨dvd_mul_right d e, Nat.ne_of_gt (Nat.mul_pos hdp.1 hep.1)⟩
      · apply Sigma.ext
        · rfl
        · simpa only [Nat.mul_div_cancel_left _ hdp0] using (HEq.rfl : HEq e e)
    · intro x hx
      rfl
  simpa only [S, T, sum_sigma] using hs

/-- The finite von Mangoldt reciprocal sum is at most two times log M. -/
theorem vonMangoldt_reciprocal_sum_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ d ∈ Icc 1 M, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
      2 * Real.log (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogs : (∑ n ∈ Icc 1 M, Real.log (n : ℝ)) ≤
      (M : ℝ) * Real.log (M : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 M, Real.log (M : ℝ) := by
        apply sum_le_sum
        intro n hn
        exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
          (by exact_mod_cast (mem_Icc.mp hn).2)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hfloor (d : ℕ) (hd : d ∈ Icc 1 M) :
      (1 : ℝ) / d ≤ 2 * ((M / d : ℕ) : ℝ) / M := by
    have hdp := mem_Icc.mp hd
    have hq : 1 ≤ M / d := Nat.div_pos hdp.2 hdp.1
    have hdpos : 0 < d := by omega
    have hrem := Nat.mod_lt M hdpos
    have he := Nat.div_add_mod M d
    have hqmul : d ≤ (M / d) * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d hq
    have heq : M = (M / d) * d + M % d := by
      simpa only [Nat.mul_comm d (M / d)] using (Nat.div_add_mod M d).symm
    have hnat : M ≤ 2 * ((M / d) * d) := by
      omega
    apply (div_le_div_iff₀ (by exact_mod_cast hdp.1 : (0 : ℝ) < d) hMp).mpr
    simpa only [one_mul] using
      (show (M : ℝ) ≤ 2 * ((M / d : ℕ) : ℝ) * (d : ℝ) by
        exact_mod_cast (show M ≤ 2 * (M / d) * d by simpa only [Nat.mul_assoc] using hnat))
  calc
    _ ≤ ∑ d ∈ Icc 1 M,
        (2 / (M : ℝ)) * (((M / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d) := by
      apply sum_le_sum
      intro d hd
      have hh := mul_le_mul_of_nonneg_left (hfloor d hd)
        (ArithmeticFunction.vonMangoldt_nonneg (n := d))
      convert hh using 1 <;> ring
    _ = (2 / (M : ℝ)) *
        (∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d) := by
      rw [mul_sum]
    _ = (2 / (M : ℝ)) *
        (∑ n ∈ Icc 1 M, Real.log (n : ℝ)) := by
      congr 1
      calc
        (∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d) =
            ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), ArithmeticFunction.vonMangoldt d := by
          apply sum_congr rfl
          intro d hd
          simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ = ∑ n ∈ Icc 1 M, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d :=
          (divisor_reindex M (fun d _ => ArithmeticFunction.vonMangoldt d)).symm
        _ = ∑ n ∈ Icc 1 M, Real.log (n : ℝ) := by
          apply sum_congr rfl
          intro n hn
          exact ArithmeticFunction.vonMangoldt_sum
    _ ≤ (2 / (M : ℝ)) * ((M : ℝ) * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = _ := by field_simp

/-- A finite prime set in a logarithmic interval has an explicit reciprocal
bound. Further arithmetic restrictions are allowed in the set itself. -/
theorem prime_set_reciprocal_sum_le (S : Finset ℕ) (lo hi : ℝ)
    (hlo : 1 < lo) (hhi : 1 ≤ hi)
    (hS : ∀ p ∈ S, p.Prime ∧ lo < (p : ℝ) ∧ (p : ℝ) ≤ hi) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      2 * Real.log hi / Real.log lo := by
  let M := ⌊hi⌋₊
  have hlo0 : 0 < lo := zero_lt_one.trans hlo
  have hlog : 0 < Real.log lo := Real.log_pos hlo
  have hM : 1 ≤ M := (Nat.one_le_floor_iff _).mpr hhi
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : S ⊆ Icc 1 M := by
    intro p hp
    exact mem_Icc.mpr ⟨(hS p hp).1.pos,
      (Nat.le_floor_iff (zero_le_one.trans hhi)).mpr (hS p hp).2.2⟩
  have hlogM : Real.log (M : ℝ) ≤ Real.log hi :=
    Real.log_le_log hMp (Nat.floor_le (zero_le_one.trans hhi))
  calc
    _ ≤ ∑ p ∈ S,
        (1 / Real.log lo) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hpr := (hS p hp).1
      have hl : Real.log lo ≤ ArithmeticFunction.vonMangoldt p := by
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
        exact Real.log_le_log hlo0 (hS p hp).2.1.le
      have hfac : 1 ≤ (1 / Real.log lo) * ArithmeticFunction.vonMangoldt p := by
        have hh : 1 ≤ ArithmeticFunction.vonMangoldt p / Real.log lo :=
          (le_div_iff₀ hlog).mpr (by simpa using hl)
        simpa only [one_div_mul_eq_div] using hh
      have hb := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ (1 : ℝ) / p)
      convert hb using 1 <;> ring
    _ ≤ ∑ p ∈ Icc 1 M,
        (1 / Real.log lo) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp hn => by positivity [ArithmeticFunction.vonMangoldt_nonneg (n := p)])
    _ = (1 / Real.log lo) *
        (∑ p ∈ Icc 1 M, ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by rw [mul_sum]
    _ ≤ (1 / Real.log lo) * (2 * Real.log (M : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (vonMangoldt_reciprocal_sum_le M hM) (by positivity)
    _ ≤ (1 / Real.log lo) * (2 * Real.log hi) := by gcongr
    _ = _ := by ring

/-- For any nonnegative power ratio rho, reciprocal mass in (t, t^rho]
is at most 2*rho. This permits arbitrary subsets and prime-factor exclusions. -/
theorem prime_set_power_interval_le (S : Finset ℕ) (t ρ : ℝ)
    (ht : 1 < t) (hρ : 0 ≤ ρ)
    (hS : ∀ p ∈ S, p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t ^ ρ) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ 2 * ρ := by
  have hhi : 1 ≤ t ^ ρ := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le ht.le hρ
  have hh := prime_set_reciprocal_sum_le S t (t ^ ρ) ht hhi hS
  rw [Real.log_rpow (zero_lt_one.trans ht)] at hh
  convert hh using 1
  field_simp [(Real.log_pos ht).ne']

/-- Primes in (t, t squared] have uniformly bounded reciprocal mass, even
after deleting any prime divisors of N. -/
theorem quadratic_band_reciprocal_mass_le_four (N : ℕ) (t : ℝ) (ht : 1 < t) :
    (∑ p ∈ puncturedBand N t (t ^ 2), (1 : ℝ) / (p : ℝ)) ≤ 4 := by
  have hS (p : ℕ) (hp : p ∈ puncturedBand N t (t ^ 2)) :
      p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t ^ (2 : ℝ) := by
    have hm := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hm.1).2, hm.2.1,
      by simpa only [Real.rpow_two] using
        (Nat.le_floor_iff (sq_nonneg t)).mp (Nat.mem_primesLE.mp hm.1).1⟩
  convert prime_set_power_interval_le (puncturedBand N t (t ^ 2)) t 2 ht (by norm_num) hS using 1
  norm_num

/-- Any finite family of punctured quadratic prime bands has product
normalizer bounded by four to the number of bands. Their endpoints may vary. -/
theorem finite_band_product_le {ι : Type*} (I : Finset ι)
    (N : ι → ℕ) (t : ι → ℝ) (ht : ∀ i ∈ I, 1 < t i) :
    (∏ i ∈ I, ∑ p ∈ puncturedBand (N i) (t i) (t i ^ 2), (1 : ℝ) / (p : ℝ)) ≤
      (4 : ℝ) ^ I.card := by
  calc
    _ ≤ ∏ _i ∈ I, (4 : ℝ) := by
      apply prod_le_prod₀ (fun i hi => sum_nonneg (fun p hp => by positivity))
      intro i hi
      exact quadratic_band_reciprocal_mass_le_four (N i) (t i) (ht i hi)
    _ = _ := by simp

end GoldbachCircleToolkit.PrimeBandReciprocalMass
