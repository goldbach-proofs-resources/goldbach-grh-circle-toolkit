import Mathlib

/-!
# Reflected divisor moments

Ordered positive factor counts are bounded in mean square by explicit harmonic
powers. Their affine reflected correlations, and complete positive triple-source
averages over a dyadic outer variable, satisfy uniform logarithmic bounds.

All index ranges, positivity conditions, and injectivity hypotheses are explicit.
The results are finite magnitude estimates and do not assert signed cancellation.

Author: hongwei-2026, with Warp assistance (OpenAI gpt-6.1-sol).
Independently formalized from standard divisor convolution and Cauchy inequalities.
Released under Apache-2.0; see the attribution card for mathematical provenance.
-/
open Finset ArithmeticFunction
open scoped Classical

namespace GoldbachCircleToolkit.ReflectedDivisorMomentKit

noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, (1 : ℝ)/(d : ℝ)

theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  sum_nonneg (fun _ _ => by positivity)

theorem reciprocalSum_le_log (N : ℕ) : reciprocalSum N ≤ 1+Real.log (N : ℝ) := by
  have hh := harmonic_le_one_add_log N
  simpa only [reciprocalSum,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using hh

theorem reciprocalSum_mono {M N : ℕ} (hMN : M ≤ N) : reciprocalSum M ≤ reciprocalSum N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMN) (by intros; positivity)

theorem factor_product (v q d : ℕ) (hvq : v ∣ q) (hd : d ∣ q/v) :
    v*d*((q/v)/d) = q := by
  calc
    _ = v*(d*((q/v)/d)) := by ac_rfl
    _ = v*(q/v) := by rw [Nat.mul_div_cancel' hd]
    _ = q := Nat.mul_div_cancel' hvq

theorem weighted_factorization (v Q : ℕ) (hv : 0 < v) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ (Icc 1 Q).filter (fun q => v ∣ q), ∑ d ∈ (q/v).divisors, F d ((q/v)/d) q) =
      ∑ d ∈ Icc 1 (Q/v), ∑ e ∈ Icc 1 (Q/(v*d)), F d e (v*d*e) := by
  classical
  let S : Finset (Σ _ : ℕ,ℕ) := ((Icc 1 Q).filter (fun q => v ∣ q)).sigma (fun q => (q/v).divisors)
  let T : Finset (Σ _ : ℕ,ℕ) := (Icc 1 (Q/v)).sigma (fun d => Icc 1 (Q/(v*d)))
  have hprops (x : Σ _ : ℕ,ℕ) (hx : x ∈ S) :
      v ∣ x.1 ∧ x.2 ∣ x.1/v ∧ 0 < x.2 ∧ 0 < (x.1/v)/x.2 ∧ x.1 ≤ Q := by
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hqI,hvq⟩ := mem_filter.mp hq
    have hqpos := (mem_Icc.mp hqI).1
    have hqv : 0 < x.1/v := Nat.div_pos (Nat.le_of_dvd hqpos hvq) hv
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_mem_divisors hd
    exact ⟨hvq,hdiv,hdpos,Nat.div_pos (Nat.le_of_dvd hqv hdiv) hdpos,(mem_Icc.mp hqI).2⟩
  have hs : (∑ x ∈ S, F x.2 ((x.1/v)/x.2) x.1) =
      ∑ y ∈ T, F y.1 y.2 (v*y.1*y.2) := by
    apply sum_bij (fun x _ => (⟨x.2,(x.1/v)/x.2⟩ : Σ _ : ℕ,ℕ))
    · intro x hx
      have hp := hprops x hx
      apply mem_sigma.mpr
      refine ⟨mem_Icc.mpr ⟨hp.2.2.1,?_⟩,mem_Icc.mpr ⟨hp.2.2.2.1,?_⟩⟩
      · have hqv : 0 < x.1/v := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_sigma.mp hx).2).2
        exact (Nat.le_of_dvd hqv hp.2.1).trans
          (Nat.div_le_div_right hp.2.2.2.2)
      · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hv hp.2.2.1)).mpr
        have he := factor_product v x.1 x.2 hp.1 hp.2.1
        simpa only [Nat.mul_comm ((x.1/v)/x.2) (v*x.2),he] using hp.2.2.2.2
    · rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy hxy
      have hd : d = d' := congrArg Sigma.fst hxy
      have he : (q/v)/d = (q'/v)/d' := congrArg (fun x : Σ _ : ℕ,ℕ => x.2) hxy
      have hpx := hprops ⟨q,d⟩ hx
      have hpy := hprops ⟨q',d'⟩ hy
      have hq : q = q' := by
        calc
          q = v*d*((q/v)/d) := (factor_product v q d hpx.1 hpx.2.1).symm
          _ = v*d'*((q'/v)/d') := by rw [he,hd]
          _ = q' := factor_product v q' d' hpy.1 hpy.2.1
      subst d'
      subst q'
      rfl
    · rintro ⟨d,e⟩ hy
      obtain ⟨hd,he⟩ := mem_sigma.mp hy
      obtain ⟨hdpos,hdQ⟩ := mem_Icc.mp hd
      obtain ⟨hepos,heQ⟩ := mem_Icc.mp he
      have hqv : (v*d*e)/v = d*e := by
        rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hv]
      have hqQ : v*d*e ≤ Q := by
        simpa only [Nat.mul_comm e (v*d)] using
          (Nat.le_div_iff_mul_le (Nat.mul_pos hv hdpos)).mp heQ
      refine ⟨⟨v*d*e,d⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hv hdpos) hepos,hqQ⟩,
        ⟨d*e,by ac_rfl⟩⟩,?_⟩,?_⟩
      · rw [hqv]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right d e,by positivity⟩
      · simp only [hqv,Nat.mul_div_cancel_left _ hdpos]
    · intro x hx
      have hp := hprops x hx
      rw [factor_product v x.1 x.2 hp.1 hp.2.1]
  simpa only [S,T,sum_sigma] using hs



/-- Ordered positive factor tuples, counted by Dirichlet powers of zeta. -/
def tuples (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k) n

theorem tuples_succ (k n : ℕ) : tuples (k+1) n = ∑ d ∈ n.divisors, tuples k d := by
  simp only [tuples,pow_succ,ArithmeticFunction.mul_zeta_apply]

theorem tuples_two (n : ℕ) : tuples 2 n = n.divisors.card := by
  rw [show (2 : ℕ) = 1+1 by decide, tuples_succ]
  have he : ∀ d ∈ n.divisors, tuples 1 d = 1 := by
    intro d hd
    simpa only [tuples,pow_one] using zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
  rw [sum_congr rfl he]
  simp

theorem tuples_prime_pow (k p j : ℕ) (hp : p.Prime) :
    tuples (k+1) (p^j) = (j+k).choose k := by
  induction k generalizing j with
  | zero => simp [tuples, zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [tuples_succ, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    exact Nat.sum_range_add_choose j k

private theorem choose_sq_le (k j : ℕ) :
    ((j+k).choose k)^2 ≤ (j+k*(k+2)).choose (k*(k+2)) := by
  let b := k*(k+2)
  change ((j+k).choose k)^2 ≤ (j+b).choose b
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ : (j+k).choose k*(j+k+1) = (j+1+k).choose k*(j+1) := by
      convert Nat.choose_mul_succ_eq (j+k) k using 1
      rw [show j+k+1 = j+1+k by omega, show j+1+k-k = j+1 by omega]
    have h₂ : (j+b).choose b*(j+b+1) = (j+1+b).choose b*(j+1) := by
      convert Nat.choose_mul_succ_eq (j+b) b using 1
      rw [show j+b+1 = j+1+b by omega, show j+1+b-b = j+1 by omega]
    have h₃ : (j+k+1)^2 ≤ (j+1)*(j+b+1) := by
      have he : (j+1)*(j+b+1) = (j+k+1)^2+j*k^2 := by dsimp only [b]; ring
      rw [he]
      exact Nat.le_add_right _ _
    apply Nat.le_of_mul_le_mul_right (c := (j+1)^2) _ (by positivity)
    calc
      _ = ((j+k).choose k)^2*(j+k+1)^2 := by rw [←mul_pow,←h₁,mul_pow]
      _ ≤ ((j+b).choose b)*((j+1)*(j+b+1)) := Nat.mul_le_mul ih h₃
      _ = _ := by rw [←Nat.mul_assoc, Nat.mul_comm ((j+b).choose b) (j+1),Nat.mul_assoc,h₂]; ring

theorem tuples_sq_le (k n : ℕ) : (tuples (k+1) n)^2 ≤ tuples ((k+1)^2) n := by
  by_cases hn : n = 0
  · simp [hn,tuples]
  let f : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ (k+1)
  let g : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ ((k+1)^2)
  have hf : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  change (f n)^2 ≤ g n
  rw [hf.multiplicative_factorization f hn,hg.multiplicative_factorization g hn]
  change (∏ p ∈ n.primeFactors, f (p^n.factorization p))^2 ≤
    ∏ p ∈ n.primeFactors, g (p^n.factorization p)
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  have he : (k+1)^2 = k*(k+2)+1 := by ring
  change (tuples (k+1) (p^n.factorization p))^2 ≤ tuples ((k+1)^2) (p^n.factorization p)
  rw [he,tuples_prime_pow _ _ _ (Nat.prime_of_mem_primeFactors hp),
    tuples_prime_pow _ _ _ (Nat.prime_of_mem_primeFactors hp)]
  exact choose_sq_le k (n.factorization p)

/-- Reindex by the product of the two positive coordinates. -/
theorem sum_product_by_value (P : Finset ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ n ∈ P, ∑ x ∈ n.divisorsAntidiagonal, F x) =
      ∑ x ∈ P.biUnion Nat.divisorsAntidiagonal, F x := by
  symm
  apply sum_biUnion
  intro m hm n hn hmn
  apply disjoint_left.mpr
  intro x hxm hxn
  exact hmn ((Nat.mem_divisorsAntidiagonal.mp hxm).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hxn).1)

private theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f*g) n : ℝ)/(n : ℝ)) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ)/(a : ℝ))*(∑ b ∈ Icc 1 N, (g b : ℝ)/(b : ℝ)) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ z ∈ n.divisorsAntidiagonal,
        ((f z.1 : ℝ)/(z.1 : ℝ))*((g z.2 : ℝ)/(z.2 : ℝ)) := by
      apply sum_congr rfl
      intro n _
      rw [ArithmeticFunction.mul_apply,Nat.cast_sum,sum_div]
      apply sum_congr rfl
      intro z hz
      rw [←(Nat.mem_divisorsAntidiagonal.mp hz).1,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ Icc 1 N, ((f z.1 : ℝ)/(z.1 : ℝ))*((g z.2 : ℝ)/(z.2 : ℝ)) := by
      rw [sum_product_by_value]
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro z hz
      obtain ⟨n,hn,hz⟩ := mem_biUnion.mp hz
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
      have hn0 : n ≠ 0 := (show 0 < n from hn1).ne'
      have ha : 0 < z.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he.trans_ne hn0))
      have hb : 0 < z.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he.trans_ne hn0))
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_of_dvd hn1 ⟨z.2,he.symm⟩).trans hnN⟩,
        mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hn1 ⟨z.1,by rw [mul_comm,he]⟩).trans hnN⟩⟩
    _ = _ := by rw [sum_product,sum_mul_sum]

theorem tuples_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (tuples k n : ℝ)/(n : ℝ)) ≤ (reciprocalSum N)^k := by
  induction k with
  | zero =>
    simp only [tuples,pow_zero,ArithmeticFunction.one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      ite_div,zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have h : N = 0 := by omega
      simp [h]
  | succ k ih =>
    have hz : (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ)/(n : ℝ)) = reciprocalSum N := by
      unfold reciprocalSum
      exact sum_congr rfl fun n hn => by
        rw [zeta_apply_ne (show 0 < n from (mem_Icc.mp hn).1).ne',Nat.cast_one]
    have hb := harmonic_convolution_le (ArithmeticFunction.zeta^k) ArithmeticFunction.zeta N
    rw [hz] at hb
    exact (by simpa only [tuples,pow_succ] using hb :
      (∑ n ∈ Icc 1 N, (tuples (k+1) n : ℝ)/(n : ℝ)) ≤
        (∑ n ∈ Icc 1 N, (tuples k n : ℝ)/(n : ℝ))*reciprocalSum N).trans
      ((mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg N)).trans_eq (pow_succ _ _).symm)

theorem tuples_sum_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (tuples (k+1) n : ℝ)) ≤ (N : ℝ)*(reciprocalSum N)^k := by
  have he : (∑ n ∈ Icc 1 N, (tuples (k+1) n : ℝ)) =
      ∑ d ∈ Icc 1 N, (tuples k d : ℝ)*((N/d : ℕ) : ℝ) := by
    symm
    calc
      _ = ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 (N/d), (tuples k d : ℝ) := by
        apply sum_congr rfl
        intro d _
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm]
      _ = ∑ n ∈ (Icc 1 N).filter (fun n => 1 ∣ n), ∑ d ∈ (n/1).divisors, (tuples k d : ℝ) := by
        simpa only [one_mul,Nat.div_one] using
          (weighted_factorization 1 N (by decide) (fun d _ _ => (tuples k d : ℝ))).symm
      _ = _ := by simp only [one_dvd,filter_true,Nat.div_one,tuples_succ,Nat.cast_sum]
  rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ)*((tuples k d : ℝ)/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have h : ((N/d : ℕ) : ℝ) ≤ (N : ℝ)/(d : ℝ) := by
        apply (le_div_iff₀ hd0).mpr
        exact_mod_cast Nat.div_mul_le_self N d
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (tuples_harmonic_le k N) (by positivity)

theorem tuples_four_sq_sum_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (tuples 4 n : ℝ)^2) ≤ (N : ℝ)*(reciprocalSum N)^15 := by
  apply (sum_le_sum (g := fun n => (tuples 16 n : ℝ)) fun n _ => ?_).trans (tuples_sum_le 15 N)
  exact_mod_cast (tuples_sq_le 3 n)


abbrev Index := ℕ × (ℕ × ℕ)
def sourceProduct (i : Index) : ℕ := i.1*i.2.1*i.2.2
def Positive (i : Index) : Prop := 0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2

theorem product_pos (i : Index) (hi : Positive i) : 0 < sourceProduct i :=
  Nat.mul_pos (Nat.mul_pos hi.1 hi.2.1) hi.2.2

theorem triple_fiber_card (S : Finset Index) (q : ℕ)
    (hpos : ∀ i ∈ S, Positive i) :
    (S.filter (fun i => sourceProduct i = q)).card ≤ tuples 3 q := by
  let B := q.divisors.biUnion (fun v => (q/v).divisors.image (fun d => (v,(d,q/v/d))))
  have hsub : S.filter (fun i => sourceProduct i = q) ⊆ B := by
    intro i hi
    obtain ⟨hiS,hiQ⟩ := mem_filter.mp hi
    obtain ⟨hv,hd,he⟩ := hpos i hiS
    have hprod : q = i.1*(i.2.1*i.2.2) := by
      simpa only [sourceProduct,Nat.mul_assoc] using hiQ.symm
    have hq : q ≠ 0 := by rw [hprod]; positivity
    have hdiv : q/i.1 = i.2.1*i.2.2 := by rw [hprod,Nat.mul_div_cancel_left _ hv]
    apply mem_biUnion.mpr
    refine ⟨i.1,Nat.mem_divisors.mpr ⟨⟨i.2.1*i.2.2,hprod⟩,hq⟩,?_⟩
    apply mem_image.mpr
    refine ⟨i.2.1,Nat.mem_divisors.mpr ⟨?_,?_⟩,?_⟩
    · rw [hdiv]; exact dvd_mul_right _ _
    · rw [hdiv]; positivity
    · simp only [hdiv,Nat.mul_div_cancel_left _ hd]
  calc
    _ ≤ B.card := card_le_card hsub
    _ ≤ ∑ v ∈ q.divisors, (q/v).divisors.card :=
      card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
    _ = _ := by
      simp_rw [← tuples_two]
      rw [Nat.sum_div_divisors,tuples_succ]

theorem weighted_triple_sum (S : Finset Index) (N : ℕ) (G : ℕ → ℝ)
    (hpos : ∀ i ∈ S, Positive i) (hprod : ∀ i ∈ S, sourceProduct i ≤ N)
    (hG : ∀ q, 0 ≤ G q) :
    (∑ i ∈ S, G (sourceProduct i)) ≤ ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*G q := by
  have hmap (i : Index) (hi : i ∈ S) : sourceProduct i ∈ Icc 1 N :=
    mem_Icc.mpr ⟨product_pos i (hpos i hi),hprod i hi⟩
  calc
    _ = ∑ q ∈ Icc 1 N, ∑ _i ∈ S.filter (fun i => sourceProduct i = q), G q :=
      (sum_fiberwise_of_maps_to' hmap G).symm
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast triple_fiber_card S q hpos) (hG q))

theorem reflected_tuple_average (N a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ (Icc 1 N).filter (fun m => a*m < N),
      (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ)) ≤ (N : ℝ)*(reciprocalSum N)^15 := by
  let P := (Icc 1 N).filter (fun m => a*m < N)
  let f := fun m => (tuples 4 m : ℝ)
  let g := fun m => N-a*m
  have hmap : P.image g ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp hm).2,Nat.sub_le _ _⟩
  have hinj : Set.InjOn g (↑P) := by
    intro m hm n hn he
    change N-a*m = N-a*n at he
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  have hf : (∑ m ∈ P, (f m)^2) ≤ (N : ℝ)*(reciprocalSum N)^15 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (tuples_four_sq_sum_le N)
  have hg : (∑ m ∈ P, (f (g m))^2) ≤ (N : ℝ)*(reciprocalSum N)^15 := by
    have he : (∑ n ∈ P.image g, (f n)^2) = ∑ m ∈ P, (f (g m))^2 := sum_image hinj
    rw [←he]
    exact (sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => sq_nonneg _)).trans
      (tuples_four_sq_sum_le N)
  change (∑ m ∈ P, f m*f (g m)) ≤ _
  have hh : (∑ m ∈ P, 2*(f m*f (g m))) ≤ ∑ m ∈ P, ((f m)^2+(f (g m))^2) :=
    sum_le_sum (fun m _ => by nlinarith only [sq_nonneg (f m-f (g m))])
  rw [←mul_sum,sum_add_distrib] at hh
  linarith only [hh,hf,hg]

noncomputable def reflectedWeight (N a r q : ℕ) : ℝ :=
  if a*r*q < N then ((N-a*r*q).divisors.card : ℝ)^2 else 0

theorem reflectedWeight_nonneg (N a r q : ℕ) : 0 ≤ reflectedWeight N a r q := by
  unfold reflectedWeight
  split_ifs <;> positivity

theorem weighted_outer_average_le_correlation (N a R : ℕ) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    (∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*reflectedWeight N a r q) ≤
      ∑ m ∈ (Icc 1 N).filter (fun m => a*m < N),
        (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ) := by
  let T := (Icc 1 N).filter (fun m => a*m < N)
  let S := ((Ico R (2*R)) ×ˢ Icc 1 N).filter (fun x : ℕ × ℕ => a*x.1*x.2 < N)
  let f := fun x : ℕ × ℕ => (tuples 3 x.2 : ℝ)*(tuples 4 (N-a*(x.1*x.2)) : ℝ)
  have hS : S ⊆ T.biUnion Nat.divisorsAntidiagonal := by
    intro x hx
    obtain ⟨hbox,hhit⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hbox
    have hpos : 0 < x.1*x.2 := Nat.mul_pos (hR.trans (mem_Ico.mp hr).1) (mem_Icc.mp hq).1
    have hpN : x.1*x.2 ≤ N := by
      have he : a*(x.1*x.2) < N := by simpa only [Nat.mul_assoc] using hhit
      exact (Nat.le_mul_of_pos_left _ ha).trans he.le
    exact mem_biUnion.mpr ⟨x.1*x.2,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hpN⟩,
      by simpa only [Nat.mul_assoc] using hhit⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  have hτ (n : ℕ) : (n.divisors.card : ℝ)^2 ≤ tuples 4 n := by
    rw [← tuples_two]
    exact_mod_cast tuples_sq_le 1 n
  calc
    _ ≤ ∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, if a*r*q < N then f (r,q) else 0 := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro q _
      unfold reflectedWeight
      by_cases hh : a*r*q < N
      · rw [ite_eq_left hh,ite_eq_left hh]
        dsimp only [f]
        rw [← Nat.mul_assoc]
        exact mul_le_mul_of_nonneg_left (hτ _) (by positivity)
      · simp only [ite_eq_right hh,mul_zero,le_refl]
    _ = ∑ x ∈ S, f x := by
      dsimp only [S]
      rw [sum_filter,sum_product]
    _ ≤ ∑ x ∈ T.biUnion Nat.divisorsAntidiagonal, f x :=
      sum_le_sum_of_subset_of_nonneg hS (by intros; dsimp only [f]; positivity)
    _ = ∑ m ∈ T, (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ) := by
      rw [←sum_product_by_value]
      apply sum_congr rfl
      intro m _hm
      calc
        _ = ∑ z ∈ m.divisorsAntidiagonal, (tuples 3 z.2 : ℝ)*(tuples 4 (N-a*m) : ℝ) := by
          exact sum_congr rfl (fun z hz => by simp only [f,(Nat.mem_divisorsAntidiagonal.mp hz).1])
        _ = _ := by
          rw [←sum_mul]
          congr 1
          have hh : (∑ z ∈ m.divisorsAntidiagonal, tuples 3 z.2) = tuples 4 m := by
            rw [show (4 : ℕ) = 3+1 by decide,tuples_succ]
            exact Nat.sum_divisorsAntidiagonal' (fun _ y => tuples 3 y)
          exact_mod_cast hh

theorem weighted_outer_average (N a R : ℕ) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    (∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*reflectedWeight N a r q) ≤
      (N : ℝ)*(reciprocalSum N)^15 :=
  (weighted_outer_average_le_correlation N a R ha hR).trans (reflected_tuple_average N a ha)


/-- Mean square for every positive ordered factor count. -/
theorem tuples_sq_sum_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (tuples (k+1) n : ℝ)^2) ≤
      (N : ℝ)*(reciprocalSum N)^((k+1)^2-1) := by
  have hk : 1 ≤ (k+1)^2 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.succ_ne_zero k))
  have hmean := tuples_sum_le ((k+1)^2-1) N
  rw [Nat.sub_add_cancel hk] at hmean
  apply (sum_le_sum (g := fun n => (tuples ((k+1)^2) n : ℝ)) fun n _ => ?_).trans hmean
  exact_mod_cast tuples_sq_le k n

/-- A rectangular Cauchy bound for two different factor counts and an injection. -/
theorem injection_correlation_sq_le (k l X Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : S ⊆ Icc 1 X) (hmap : S.image f ⊆ Icc 1 Y) (hinj : Set.InjOn f (↑S)) :
    (∑ n ∈ S, (tuples (k+1) n : ℝ)*(tuples (l+1) (f n) : ℝ))^2 ≤
      ((X : ℝ)*(reciprocalSum X)^((k+1)^2-1))*
        ((Y : ℝ)*(reciprocalSum Y)^((l+1)^2-1)) := by
  have hf : (∑ n ∈ S, (tuples (k+1) n : ℝ)^2) ≤
      (X : ℝ)*(reciprocalSum X)^((k+1)^2-1) :=
    (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans (tuples_sq_sum_le k X)
  have hg : (∑ n ∈ S, (tuples (l+1) (f n) : ℝ)^2) ≤
      (Y : ℝ)*(reciprocalSum Y)^((l+1)^2-1) := by
    rw [←sum_image hinj (f := fun n => (tuples (l+1) n : ℝ)^2)]
    exact (sum_le_sum_of_subset_of_nonneg hmap (by intros; positivity)).trans (tuples_sq_sum_le l Y)
  exact (sum_mul_sq_le_sq_mul_sq S (fun n => (tuples (k+1) n : ℝ))
    (fun n => (tuples (l+1) (f n) : ℝ))).trans
      (mul_le_mul hf hg (by positivity)
        (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg (reciprocalSum_nonneg X) _)))

/-- Retain a smaller source prefix when bounding an affine reflected average. -/
theorem reflected_prefix_average (N a X : ℕ) (ha : 1 ≤ a) (hX : X ≤ N) :
    (∑ m ∈ (Icc 1 X).filter (fun m => a*m < N),
      (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ)) ≤
      Real.sqrt ((X : ℝ)*(N : ℝ))*(reciprocalSum N)^15 := by
  let S := (Icc 1 X).filter (fun m => a*m < N)
  let f := fun m => N-a*m
  have hmap : S.image f ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp hm).2,Nat.sub_le _ _⟩
  have hinj : Set.InjOn f (↑S) := by
    intro m hm n hn he
    change N-a*m = N-a*n at he
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  have hf : (∑ m ∈ S, (tuples 4 m : ℝ)^2) ≤ (X : ℝ)*(reciprocalSum N)^15 :=
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
      (tuples_four_sq_sum_le X)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (reciprocalSum_nonneg X) (reciprocalSum_mono hX) 15)
          (Nat.cast_nonneg X))
  have hg : (∑ m ∈ S, (tuples 4 (f m) : ℝ)^2) ≤ (N : ℝ)*(reciprocalSum N)^15 := by
    rw [←sum_image hinj (f := fun n => (tuples 4 n : ℝ)^2)]
    exact (sum_le_sum_of_subset_of_nonneg hmap (by intros; positivity)).trans (tuples_four_sq_sum_le N)
  calc
    _ ≤ Real.sqrt (∑ m ∈ S, (tuples 4 m : ℝ)^2)*Real.sqrt (∑ m ∈ S, (tuples 4 (f m) : ℝ)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S (fun m => (tuples 4 m : ℝ)) (fun m => (tuples 4 (f m) : ℝ))
    _ ≤ Real.sqrt ((X : ℝ)*(reciprocalSum N)^15)*Real.sqrt ((N : ℝ)*(reciprocalSum N)^15) :=
      mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [←Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg (reciprocalSum_nonneg N) 15)),
        show ((X : ℝ)*(reciprocalSum N)^15)*((N : ℝ)*(reciprocalSum N)^15) =
          ((X : ℝ)*(N : ℝ))*((reciprocalSum N)^15)^2 by ring,
        Real.sqrt_mul (by positivity : 0 ≤ (X : ℝ)*(N : ℝ)),
        Real.sqrt_sq (pow_nonneg (reciprocalSum_nonneg N) 15)]

/-- Positive affine support itself supplies a shorter source prefix. -/
theorem reflected_tuple_average_le_quotient (N a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ (Icc 1 N).filter (fun m => a*m < N),
      (tuples 4 m : ℝ)*(tuples 4 (N-a*m) : ℝ)) ≤
      Real.sqrt (((N/a : ℕ) : ℝ)*(N : ℝ))*(reciprocalSum N)^15 := by
  have hs : (Icc 1 N).filter (fun m => a*m < N) =
      (Icc 1 (N/a)).filter (fun m => a*m < N) := by
    ext m
    simp only [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hm, _⟩,hprod⟩
      exact ⟨⟨hm,(Nat.le_div_iff_mul_le ha).mpr (by simpa only [Nat.mul_comm] using hprod.le)⟩,hprod⟩
    · rintro ⟨⟨hm,hma⟩,hprod⟩
      exact ⟨⟨hm,hma.trans (Nat.div_le_self N a)⟩,hprod⟩
  rw [hs]
  exact reflected_prefix_average N a (N/a) ha (Nat.div_le_self N a)

/-- The complete dyadic average retains the support saving in the affine slope. -/
theorem weighted_outer_average_le_quotient (N a R : ℕ) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    (∑ r ∈ Ico R (2*R), ∑ q ∈ Icc 1 N, (tuples 3 q : ℝ)*reflectedWeight N a r q) ≤
      Real.sqrt (((N/a : ℕ) : ℝ)*(N : ℝ))*(reciprocalSum N)^15 :=
  (weighted_outer_average_le_correlation N a R ha hR).trans
    (reflected_tuple_average_le_quotient N a ha)

end GoldbachCircleToolkit.ReflectedDivisorMomentKit
