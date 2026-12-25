import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary lower bounds for smooth numbers

For every natural exponent `r`, the count of positive `s`-smooth integers
up to any `X ≤ s ^ r` is at least `X / (16*r)^(8*(r-1))`. The statement
`smooth_density` uses multiplication so it also applies at zero.

The identity for the sum of the von Mangoldt function over divisors gives
a lower bound for its reciprocal sum on `s < d ^ 8`, `d ≤ s`. Multiplying
a smooth number by such a divisor increases the range covered by one
eighth of a power of `s`. Each step costs a factor of at most `16*r`.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.SmoothDensity
open Finset ArithmeticFunction
noncomputable section

/-- Divisors used in one step of the density argument. -/
def growthBand (s : ℕ) := (Icc 1 s).filter fun d => s < d^8

lemma growth_divisor_sum (s : ℕ) :
    ∑ d ∈ Icc 1 s, Λ d * (↑(s/d) : ℝ) = ∑ n ∈ Icc 1 s, Real.log n := by
  have hmul (d : ℕ) : Λ d * (↑(s/d) : ℝ) =
      ∑ n ∈ Icc 1 s, if d ∣ n then Λ d else 0 := by
    have hf : ((Icc 1 s).filter (fun n => d ∣ n)) =
        (range s.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_range]
      omega
    rw [← sum_filter, sum_const, hf, Nat.card_multiples', nsmul_eq_mul, mul_comm]
  simp_rw [hmul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← vonMangoldt_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hn0.ne'⟩, fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0, (Nat.le_of_dvd hn0 h.1).trans (mem_Icc.mp hn).2⟩, h.1⟩⟩

lemma growth_upper {s : ℕ} (hs : 1 ≤ s) :
    ∑ d ∈ Icc 1 s, Λ d / d ≤ 2 * Real.log s := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ hs0
  calc
    _ ≤ 2 * ∑ d ∈ Icc 1 s, Λ d * (↑(s/d) : ℝ) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd0, hds⟩ := mem_Icc.mp hd
      have hdr : (0:ℝ) < d := by exact_mod_cast hd0
      have hfloor : s ≤ 2 * (s/d) * d := by
        have h1 := Nat.lt_div_mul_add (show 0 < d from hd0) (a := s)
        have h2 : d ≤ s/d * d := Nat.le_mul_of_pos_left d (Nat.div_pos hds hd0)
        rw [mul_assoc]
        omega
      have he : (s:ℝ) ≤ 2 * (↑(s/d) : ℝ) * d := by exact_mod_cast hfloor
      rw [← mul_div_assoc, div_le_iff₀ hdr]
      linarith only [mul_le_mul_of_nonneg_left he (vonMangoldt_nonneg (n := d))]
    _ = 2 * ∑ n ∈ Icc 1 s, Real.log n := by rw [growth_divisor_sum]
    _ ≤ 2 * ∑ _n ∈ Icc 1 s, Real.log s := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hns⟩ := mem_Icc.mp hn
      exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hns)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

lemma growth_log_half {s : ℕ} (hs : 16 ≤ s) :
    3 * Real.log s / 4 ≤ Real.log ((s:ℝ)/2) := by
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h : Real.log ((2:ℝ)^4) ≤ Real.log s :=
    Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast hs)
  rw [Real.log_pow] at h
  rw [Real.log_div hs0.ne' (by norm_num)]
  norm_num at h
  linarith only [h]

lemma growth_lower {s : ℕ} (hs : 16 ≤ s) :
    3 * Real.log s / 8 ≤ ∑ d ∈ Icc 1 s, Λ d / d := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hl := Real.log_natCast_nonneg s
  apply le_of_mul_le_mul_left _ hs0
  calc
    _ = (s:ℝ) / 2 * (3 * Real.log s / 4) := by ring
    _ ≤ ((Ioc (s/2) s).card : ℝ) * (3 * Real.log s / 4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Nat.card_Ioc]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (show s ≤ (s - s/2) * 2 by omega)
    _ = ∑ _n ∈ Ioc (s/2) s, 3 * Real.log s / 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Ioc (s/2) s, Real.log n := by
      refine sum_le_sum fun n hn => (growth_log_half hs).trans ?_
      have h := (mem_Ioc.mp hn).1
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (show s ≤ n * 2 by omega)
    _ ≤ ∑ n ∈ Icc 1 s, Real.log n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => Real.log_natCast_nonneg n
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, h2⟩
    _ = ∑ d ∈ Icc 1 s, Λ d * (↑(s/d) : ℝ) := (growth_divisor_sum s).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      calc
        _ ≤ Λ d * ((s:ℝ) / d) := mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
        _ = _ := by ring

lemma growth_small {s : ℕ} (hs : 1 ≤ s) :
    ∑ d ∈ (Icc 1 s).filter (fun d => ¬ s < d^8), Λ d / d ≤ Real.log s / 4 := by
  let t := Nat.findGreatest (fun d => d^8 ≤ s) s
  have ht1 : 1 ≤ t := Nat.le_findGreatest (P := fun d => d^8 ≤ s) hs (by simpa)
  have ht8 : t^8 ≤ s := Nat.findGreatest_spec (P := fun d => d^8 ≤ s) hs (by simpa)
  have hset : (Icc 1 s).filter (fun d => ¬ s < d^8) = Icc 1 t := by
    ext d
    simp only [mem_filter, mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨hd, hds⟩, h8⟩
      exact ⟨hd, Nat.le_findGreatest (P := fun d => d^8 ≤ s) hds h8⟩
    · rintro ⟨hd, hdt⟩
      exact ⟨⟨hd, hdt.trans (Nat.findGreatest_le s)⟩, (Nat.pow_le_pow_left hdt 8).trans ht8⟩
  rw [hset]
  refine (growth_upper ht1).trans ?_
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht1
  have hlog : Real.log ((t:ℝ)^8) ≤ Real.log s :=
    Real.log_le_log (by positivity) (by exact_mod_cast ht8)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog]

/-- Lower bound for the weighted mass available for every step. -/
theorem growth_weight {s : ℕ} (hs : 16 ≤ s) :
    Real.log s / 8 ≤ ∑ d ∈ growthBand s, Λ d / d := by
  have hlo := growth_lower hs
  rw [← sum_filter_add_sum_filter_not (Icc 1 s) (fun d => s < d^8)] at hlo
  unfold growthBand
  linarith only [hlo, growth_small (show 1 ≤ s by omega)]

/-- Positive integers up to and including `X` whose prime factors are all at most `s`. -/
def smoothUpTo (s X : ℕ) := (Icc 1 X).filter fun n => ∀ p ∈ n.primeFactors, p ≤ s

theorem smoothUpTo_card_of_le {s X : ℕ} (h : X ≤ s) : (smoothUpTo s X).card = X := by
  unfold smoothUpTo
  rw [filter_true_of_mem, Nat.card_Icc]
  · omega
  intro n hn p hp
  have hn' := mem_Icc.mp hn
  exact (Nat.le_of_dvd hn'.1 (Nat.mem_primeFactors.mp hp).2.1).trans (hn'.2.trans h)

/-- Multiplication by any positive d ≤ s gives a bijection onto smooth multiples of d. -/
lemma smoothUpTo_mul_card {s X d : ℕ} (hd : d ∈ Icc 1 s) :
    (smoothUpTo s (X/d)).card = ((smoothUpTo s X).filter fun n => d ∣ n).card := by
  obtain ⟨hd₁, hds⟩ := mem_Icc.mp hd
  have hd₀ : 0 < d := hd₁
  refine card_bij (fun m _ => d*m) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd₀ h) ?_
  · intro m hm
    obtain ⟨hi, hp⟩ := mem_filter.mp hm
    obtain ⟨hm₁, hmX⟩ := mem_Icc.mp hi
    have hm₀ : 0 < m := hm₁
    have hX := (Nat.le_div_iff_mul_le hd₀).mp hmX
    rw [mul_comm] at hX
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd₀ hm₀, hX⟩, ?_⟩,
      dvd_mul_right d m⟩
    rw [Nat.primeFactors_mul hd₀.ne' hm₀.ne', forall_mem_union]
    exact ⟨fun _ h => (Nat.le_of_dvd hd₀ (Nat.mem_primeFactors.mp h).2.1).trans hds, hp⟩
  · intro n hn
    obtain ⟨hi, ⟨m, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    obtain ⟨hm₁, hmX⟩ := mem_Icc.mp hi
    have hm₀ : 0 < m := Nat.pos_of_mul_pos_left hm₁
    rw [Nat.primeFactors_mul hd₀.ne' hm₀.ne', forall_mem_union] at hp
    rw [mul_comm] at hmX
    exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm₀, (Nat.le_div_iff_mul_le hd₀).mpr hmX⟩, hp.2⟩, rfl⟩

/-- Double counting the multiples of each divisor in a set of smooth numbers. -/
theorem smooth_growth (s X : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 s) :
    (∑ d ∈ A, Λ d * ((smoothUpTo s (X/d)).card : ℝ)) ≤ Real.log X * (smoothUpTo s X).card := by
  have hrow (d : ℕ) (hd : d ∈ A) : Λ d * ((smoothUpTo s (X/d)).card : ℝ) =
      ∑ n ∈ smoothUpTo s X, if d ∣ n then Λ d else 0 := by
    rw [smoothUpTo_mul_card (hA hd), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hrow, sum_comm]
  calc
    _ ≤ ∑ _n ∈ smoothUpTo s X, Real.log X := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₁, hnX⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hn₀ : 0 < n := hn₁
      rw [← sum_filter]
      calc
        _ ≤ ∑ d ∈ n.divisors, Λ d := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn₀.ne'⟩
        _ = Real.log n := vonMangoldt_sum
        _ ≤ Real.log X := Real.log_le_log (by positivity) (by exact_mod_cast hnX)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

lemma growth_step {s X d k : ℕ} (hd : d ∈ growthBand s) (hsX : s < X)
    (hX : X^8 ≤ s^(8+k+1)) :
    (X/d)^8 ≤ s^(8+k) ∧ (X:ℝ) ≤ 2 * (↑(X/d) : ℝ) * (d:ℝ) := by
  obtain ⟨hi, hsd⟩ := mem_filter.mp hd
  obtain ⟨hd1, hds⟩ := mem_Icc.mp hi
  have hd0 : 0 < d := hd1
  refine ⟨?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos hd0 8)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self X d) 8).trans
      (hX.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hsd.le))
  · have hx := Nat.mod_add_div X d
    have hm := Nat.mod_lt X hd0
    have hb : d ≤ d * (X/d) := Nat.le_mul_of_pos_right _ (Nat.div_pos (hds.trans hsX.le) hd0)
    have ht : X ≤ 2 * (X/d) * d := by rw [mul_assoc, mul_comm (X/d)]; omega
    exact_mod_cast ht

/-- A uniform lower bound for the density of smooth numbers. -/
theorem smooth_induction {s r : ℕ} (hs : 16 ≤ s) (hr : 1 ≤ r) (k : ℕ)
    (X : ℕ) (hx : X ≤ s^r) (hX : X^8 ≤ s^(8+k)) :
    (X:ℝ) ≤ (16*(r:ℝ))^k * (smoothUpTo s X).card := by
  induction k generalizing X with
  | zero =>
    have hl : X ≤ s := le_of_not_gt fun h =>
      hX.not_gt (Nat.pow_lt_pow_left h (by decide : 8 ≠ 0))
    rw [smoothUpTo_card_of_le hl, pow_zero, one_mul]
  | succ k ih =>
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    by_cases he : X ≤ s
    · rw [smoothUpTo_card_of_le he]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
    have hsX := lt_of_not_ge he
    have hs1 : 1 < s := by omega
    have hl := Real.log_pos (show (1:ℝ) < s by exact_mod_cast hs1)
    have hlog : Real.log X ≤ r * Real.log s := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hx)
    let C : ℝ := (16*(r:ℝ))^k
    have hC : 0 ≤ C := by unfold C; positivity
    have hg : (X:ℝ) * (Real.log s / 8) ≤ 2*C * (r * Real.log s * (smoothUpTo s X).card) := by
      calc
        _ ≤ (X:ℝ) * ∑ d ∈ growthBand s, Λ d / d :=
          mul_le_mul_of_nonneg_left (growth_weight hs) (Nat.cast_nonneg X)
        _ ≤ 2*C * ∑ d ∈ growthBand s, Λ d * ((smoothUpTo s (X/d)).card : ℝ) := by
          rw [mul_sum, mul_sum]
          apply sum_le_sum
          intro d hd
          have hd0 : 0 < (d:ℝ) := by
            exact_mod_cast (show 0 < d from (mem_Icc.mp (mem_filter.mp hd).1).1)
          obtain ⟨h8, hdx⟩ := growth_step hd hsX hX
          have ih' : (↑(X/d) : ℝ) ≤ C * (smoothUpTo s (X/d)).card :=
            ih _ ((Nat.div_le_self _ _).trans hx) h8
          have hlt := hdx.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ih' (by norm_num : (0:ℝ) ≤ 2)) hd0.le)
          rw [← mul_div_assoc, div_le_iff₀ hd0]
          linarith only [mul_le_mul_of_nonneg_right hlt (vonMangoldt_nonneg (n := d))]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (smooth_growth s X _ (filter_subset _ _)).trans
            (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ hl
    rw [pow_succ]
    change _ ≤ C * _ * _ * _
    linarith only [hg]

/-- A positive proportion of the integers in every initial interval up to
`s ^ r` are `s`-smooth. The bound depends only on the natural exponent `r`. -/
theorem smooth_density {s X r : ℕ} (hx : X ≤ s ^ r) :
    (X : ℝ) ≤ (16 * (r : ℝ)) ^ (8 * (r - 1)) * (smoothUpTo s X).card := by
  by_cases hsmall : X ≤ s
  · rw [smoothUpTo_card_of_le hsmall]
    by_cases hr : r = 0
    · simp [hr]
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  by_cases hr : r = 0
  · have hx1 : X ≤ 1 := by simpa [hr] using hx
    have hX : X = 1 := by omega
    simp [hr, hX, smoothUpTo]
    exact ⟨1, by simp⟩
  have hr1 : 1 ≤ r := by omega
  by_cases hs : 16 ≤ s
  · refine smooth_induction hs hr1 (8*(r-1)) X hx ?_
    rw [show 8+8*(r-1)=r*8 by omega, pow_mul]
    exact Nat.pow_le_pow_left hx 8
  have hr2 : 2 ≤ r := by
    by_contra! h
    rw [show r = 1 by omega, pow_one] at hx
    exact hsmall hx
  have h1 : 1 ∈ smoothUpTo s X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simp
  have hc : (1:ℝ) ≤ (smoothUpTo s X).card := by
    exact_mod_cast (show 1 ≤ (smoothUpTo s X).card from card_pos.mpr ⟨1, h1⟩)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  calc
    (X:ℝ) ≤ (16:ℝ)^r := by exact_mod_cast hx.trans (Nat.pow_le_pow_left (by omega : s ≤ 16) r)
    _ ≤ (16*(r:ℝ))^r := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ (16*(r:ℝ))^(8*(r-1)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hc

end
end GoldbachCircleToolkit.SmoothDensity
