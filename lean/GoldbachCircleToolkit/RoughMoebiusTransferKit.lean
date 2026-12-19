/-
Copyright (c) 2026 TBBnozomi. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Rough Möbius sums from prime interval bounds

Factor each surviving integer as a cofactor times its least prime. Repeated
least prime factors contribute zero. The remaining pairs give consecutive
prime intervals, so a bound on those intervals transfers to the rough sum.
All estimates are finite. The weight need only respect multiplication
by a prime coprime to the cofactor.
-/

namespace GoldbachCircleToolkit.RoughMoebiusTransfer
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Integers from two through X with no prime factor at most z. -/
def rough (z X : ℕ) := (Ioc 1 X).filter fun n => z < n.minFac

/-- The prime itself can be the entire integer when the cofactor is one. -/
def cutoff (X m : ℕ) := if m = 1 then X else min (X / m) (m.minFac - 1)

private theorem admissible {p z X m : ℕ} (hm : 0 < m) :
    p ∈ (Ioc z (cutoff X m)).filter Nat.Prime ↔
       p.Prime ∧ z < p ∧ m*p ≤ X ∧ (m = 1 ∨ p < m.minFac) := by
  rw [mem_filter,mem_Ioc,cutoff]
  by_cases e : m = 1
  · simp [e,and_comm]
  · rw [ite_eq_right e,le_min_iff,Nat.le_div_iff_mul_le hm,Nat.mul_comm p m]
    have := Nat.minFac_pos m
    constructor
    · rintro ⟨⟨hz,hx,hf⟩,hp⟩
      exact ⟨hp,hz,hx,Or.inr (by omega)⟩
    · rintro ⟨hp,hz,hx,hf⟩
      exact ⟨⟨hz,hx,by omega⟩,hp⟩

private theorem least {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (h : m = 1 ∨ p < m.minFac) :
    (m*p).minFac = p ∧ p.Coprime m := by
  have hgt := (Nat.le_minFac (m:=p+1) (n:=m)).mp h
  have hcop : p.Coprime m :=
    hp.coprime_iff_not_dvd.mpr (fun hd => Nat.not_succ_le_self p (hgt p hp hd))
  have hu := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p m)
  have hne : m*p ≠ 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ m from hm)
    rw [one_mul] at this
    have := hp.two_le
    omega
  refine ⟨le_antisymm hu ?_,hcop⟩
  have hr := Nat.minFac_prime hne
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (m*p)) with hd|hd
  · exact Nat.le_of_succ_le (hgt _ hr hd)
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm

private def active (z n : ℕ) : Prop :=
  z < n.minFac ∧ n.minFac.Coprime (n / n.minFac)

private theorem unpair {z X n : ℕ} (hn : n ∈ Ioc 1 X) (ha : active z n) :
    n / n.minFac ∈ Ioc 0 (X / (z+1)) ∧
      n.minFac ∈ (Ioc z (cutoff X (n/n.minFac))).filter Nat.Prime := by
  obtain ⟨hl,hx⟩ := mem_Ioc.mp hn
  let m := n/n.minFac
  have he : m*n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hm : 0 < m := Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)
  refine ⟨mem_Ioc.mpr ⟨hm,(Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left m ha.1).trans (he.le.trans hx))⟩, (admissible hm).mpr
      ⟨Nat.minFac_prime hl.ne',ha.1,he.le.trans hx,?_⟩⟩
  by_cases h : m = 1
  · exact Or.inl h
  right
  have hdiv : m.minFac ∣ n := (Nat.minFac_dvd m).trans (he ▸ dvd_mul_right m n.minFac)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le hdiv
  exact lt_of_le_of_ne hle (fun e => (Nat.minFac_prime hl.ne').coprime_iff_not_dvd.mp ha.2
    (show n.minFac ∣ m by rw [e]; exact Nat.minFac_dvd m))


/-- A least prime factor decomposition for a rough Möbius sum with weight f.
The upper bound on the inner prime is strict at the least factor of m. -/
theorem peel (z X : ℕ) (f : ℕ → ℂ)
    (hmul : ∀ m p : ℕ, p.Prime → p.Coprime m → f (m*p) = f m * f p) :
    (∑ n ∈ rough z X, (μ n : ℂ) * f n) =
    ∑ m ∈ Ioc 0 (X/(z+1)), (-(μ m : ℂ) * f m) *
      ∑ p ∈ (Ioc z (cutoff X m)).filter Nat.Prime, f p := by
  classical
  let S := (Ioc 1 X).filter (active z)
  have hsub : S ⊆ rough z X := fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩
  rw [← sum_subset hsub]
  · simp_rw [mul_sum]
    rw [sum_sigma' (σ:=fun _ : ℕ => ℕ)]
    let T := (Ioc 0 (X/(z+1))).sigma (fun m => (Ioc z (cutoff X m)).filter Nat.Prime)
    have ha (x : Σ _ : ℕ, ℕ) (hx : x ∈ T) :
        0 < x.1 ∧ x.2.Prime ∧ z < x.2 ∧ x.1*x.2 ≤ X ∧
          (x.1*x.2).minFac = x.2 ∧ x.2.Coprime x.1 := by
      obtain ⟨hm,hp⟩ := mem_sigma.mp hx
      have hm' := (mem_Ioc.mp hm).1
      obtain ⟨hpr,hz,hx',hl⟩ := (admissible hm').mp hp
      exact ⟨hm',hpr,hz,hx',least hm' hpr hl⟩
    apply Eq.symm
    apply sum_bij (fun x _ => x.1 * x.2)
    · intro x hx
      obtain ⟨hm,hp,hz,hx',hl,hc⟩ := ha x hx
      have hu : x.2 ≤ x.1 * x.2 := by simpa using Nat.mul_le_mul_right x.2 hm
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.one_lt.trans_le hu,hx'⟩,?_⟩
      rw [active,hl,Nat.mul_div_cancel _ hp.pos]
      exact ⟨hz,hc⟩
    · rintro ⟨m,p⟩ hmp ⟨r,t⟩ hrt he
      obtain ⟨_,hp,_,_,hl,_⟩ := ha _ hmp
      obtain ⟨_,_,_,_,hl',_⟩ := ha _ hrt
      change m*p = r*t at he
      have hpt : p = t := hl.symm.trans ((congrArg Nat.minFac he).trans hl')
      subst t
      rw [Nat.eq_of_mul_eq_mul_right hp.pos he]
    · intro n hn
      obtain ⟨hn,hs⟩ := mem_filter.mp hn
      exact ⟨⟨n/n.minFac,n.minFac⟩,mem_sigma.mpr (unpair hn hs),
        Nat.div_mul_cancel (Nat.minFac_dvd n)⟩
    · intro x hx
      obtain ⟨_,hp,_,_,_,hc⟩ := ha x hx
      rw [isMultiplicative_moebius.map_mul_of_coprime hc.symm,
        moebius_apply_prime hp,hmul _ _ hp hc]
      push_cast
      ring
  · intro n hn hns
    obtain ⟨hn,hz⟩ := mem_filter.mp hn
    have hp := Nat.minFac_prime (mem_Ioc.mp hn).1.ne'
    have hd : n.minFac ∣ n/n.minFac := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn,hz,hp.coprime_iff_not_dvd.mpr h⟩)
    have hsq : ¬ Squarefree n := by
      intro hs
      apply Nat.squarefree_iff_prime_squarefree.mp hs _ hp
      exact (mul_dvd_mul hd (dvd_refl n.minFac)).trans
        (Nat.div_mul_cancel (Nat.minFac_dvd n)).dvd
    simp [moebius_eq_zero_of_not_squarefree hsq]

private theorem coeff_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (m : ℕ) :
    ‖(μ m : ℂ) * f m‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_intCast]
  have hl : (↑|μ m| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=m)
  exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hl)).trans (hf m)

/-- A uniform linear bound for sums on prime intervals gives a harmonic loss
truncated at the largest possible cofactor. -/
theorem norm_rough_le {z X : ℕ} (f : ℕ → ℂ)
    (hmul : ∀ m p : ℕ, p.Prime → p.Coprime m → f (m*p) = f m * f p)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ Y : ℕ, z ≤ Y → Y ≤ X →
      ‖∑ p ∈ (Ioc z Y).filter Nat.Prime, f p‖ ≤ K * Y) :
    ‖∑ n ∈ rough z X, (μ n : ℂ) * f n‖ ≤ K * X * (harmonic (X/(z+1)) : ℝ) := by
  rw [peel z X f hmul,harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have heq : Ioc 0 (X/(z+1)) = Icc 1 (X/(z+1)) := by ext i; simp; omega
  rw [← heq]
  refine sum_le_sum fun m _ => ?_
  have hcut : cutoff X m ≤ X/m := by
    unfold cutoff
    split
    · subst m; simp
    · exact min_le_left _ _
  have hbound : ‖∑ p ∈ (Ioc z (cutoff X m)).filter Nat.Prime, f p‖ ≤ K * cutoff X m := by
    by_cases he : z ≤ cutoff X m
    · exact hs _ he (hcut.trans (Nat.div_le_self _ _))
    rw [Ioc_eq_empty_of_le (le_of_not_ge he),filter_empty,sum_empty,norm_zero]
    positivity
  rw [norm_mul,neg_mul,norm_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (coeff_le hf m)).trans (hbound.trans ?_)
  rw [mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcut).trans Nat.cast_div_le) hk

/-- A union bound over the prime factors of j that can occur in rough numbers.
Each multiple is counted at most once for any one prime. -/
theorem card_removed_le (z X : ℕ) {j : ℕ} (hj : 0 < j) :
    ((rough z X).filter fun n => ¬n.Coprime j).card ≤
      ∑ p ∈ j.primeFactors.filter (fun p => z < p), X / p := by
  let P := j.primeFactors.filter fun p => z < p
  let multiples (p : ℕ) := (Ioc 0 (X/p)).image (fun a => a*p)
  have sub : ((rough z X).filter fun n => ¬n.Coprime j) ⊆ P.biUnion multiples := by
    intro n hn
    obtain ⟨hn,hnj⟩ := mem_filter.mp hn
    obtain ⟨hn,hz⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    obtain ⟨p,hp,hd,hj'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnj
    have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have hP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hj',hj.ne'⟩,
      hz.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)⟩
    exact mem_biUnion.mpr ⟨p,hP,mem_image.mpr
      ⟨n/p,mem_Ioc.mpr ⟨hm,Nat.div_le_div_right hu⟩,Nat.div_mul_cancel hd⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun p _ => ?_))
  exact card_image_le.trans (by simp)

/-- Adding a coprimality condition to a rough sum of arbitrary bounded terms
costs only the sum of the counts of relevant prime multiples. -/
theorem norm_removed_le {E : Type*} [SeminormedAddCommGroup E]
    (z X : ℕ) {j : ℕ} (hj : 0 < j) (g : ℕ → E)
    (hg : ∀ n ∈ rough z X, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ (rough z X).filter (fun n => n.Coprime j), g n) -
        ∑ n ∈ rough z X, g n‖ ≤
      ((∑ p ∈ j.primeFactors.filter (fun p => z < p), X / p : ℕ) : ℝ) := by
  rw [← sum_filter_add_sum_filter_not (rough z X) (fun n => n.Coprime j) g,
    sub_add_cancel_left,norm_neg]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum fun n hn => hg n (mem_filter.mp hn).1).trans ?_
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (Nat.cast_le.mpr (card_removed_le z X hj) :
      (((rough z X).filter fun n => ¬n.Coprime j).card : ℝ) ≤ _)

/-- Transfer prime interval estimates to a coprime rough Möbius sum.
The correction vanishes if every prime divisor of j is at most z. -/
theorem norm_coprime_rough_le {z X j : ℕ} (hj : 0 < j) (f : ℕ → ℂ)
    (hmul : ∀ m p : ℕ, p.Prime → p.Coprime m → f (m*p) = f m * f p)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ Y : ℕ, z ≤ Y → Y ≤ X →
      ‖∑ p ∈ (Ioc z Y).filter Nat.Prime, f p‖ ≤ K * Y) :
    ‖∑ n ∈ (rough z X).filter (fun n => n.Coprime j), (μ n : ℂ) * f n‖ ≤
      K * X * (harmonic (X/(z+1)) : ℝ) +
        ((∑ p ∈ j.primeFactors.filter (fun p => z < p), X / p : ℕ) : ℝ) := by
  have he := norm_removed_le z X hj (fun n => (μ n : ℂ) * f n) (fun n _ => coeff_le hf n)
  have hm := norm_rough_le f hmul hf hk hs
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hm)

end
end GoldbachCircleToolkit.RoughMoebiusTransfer
