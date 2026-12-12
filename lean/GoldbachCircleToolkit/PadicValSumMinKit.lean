/-
The p-adic valuation of a finite sum whose minimum is attained once.

For a prime `p`, a finite set `s` and nonzero rationals `f i`, Mathlib's ultrametric law
`padicValRat.add_eq_min` says that if the valuations of `q` and `r` differ, then the valuation
of `q + r` is their minimum.  Pushing that two-term law through a finite sum needs a small
amount of bookkeeping (the vanishing of an intermediate sum, in particular, has to be handled
separately because `padicValRat p 0` is the junk value `0`), and every p-adic summation
argument repeats it by hand.  The lemmas below package that bookkeeping.

Main results:

* `padicValRat_finset_sum_eq_min`: if `i₀ ∈ s` and `padicValRat p (f i₀)` is strictly below
  every other `padicValRat p (f i)`, then the valuation of the finite sum is
  `padicValRat p (f i₀)`;
* `padicValRat_finset_sum_eq_min'`: the same statement with the nonemptiness witness supplied
  by the membership hypothesis, which is the form used for the specialisations below;
* `padicValRat_Icc_sum_eq_min`: the interval case `∑ k ∈ Finset.Icc a b`, the shape occurring
  in reciprocal sums and Nat interval counting;
* `padicValRat_finset_sum_ge_of_forall_le`: the lower bound behind the proof, namely that a
  common lower bound for the valuations of the terms bounds the valuation of the sum;
* `padicValRat_num_den_of_nonneg` and `padicValSumMin_dvd_num`: for a rational number whose
  valuation is a nonnegative `e`, the numerator carries the whole valuation, the denominator is
  `p`-free, and `p ^ k` divides the numerator for every `k ≤ e`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/
import Mathlib

noncomputable section

namespace GoldbachCircleToolkit.PadicValSumMin

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ## A lower bound for the valuation of a finite sum -/

/-- A common lower bound for the `p`-adic valuations of the nonzero terms of a finite sum
bounds the valuation of the sum, provided the sum itself is nonzero.  The induction splits on
whether the sum over the tail vanishes: in that case the new term is the whole sum, and in the
other case the ultrametric inequality `padicValRat.min_le_padicValRat_add` applies. -/
theorem padicValRat_finset_sum_ge_of_forall_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℚ) (v : ℤ) (hzero : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, v ≤ padicValRat p (f i)) (hsum : ∑ i ∈ s, f i ≠ 0) :
    v ≤ padicValRat p (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    exact absurd rfl hsum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    by_cases h0 : ∑ i ∈ s, f i = 0
    · rw [h0, add_zero] at hsum ⊢
      exact hle a (Finset.mem_insert_self a s)
    · have hzero' : ∀ i ∈ s, f i ≠ 0 := fun i hi => hzero i (Finset.mem_insert_of_mem hi)
      have hle' : ∀ i ∈ s, v ≤ padicValRat p (f i) :=
        fun i hi => hle i (Finset.mem_insert_of_mem hi)
      have hb : v ≤ padicValRat p (∑ i ∈ s, f i) := ih hzero' hle' h0
      exact le_trans (le_min (hle a (Finset.mem_insert_self a s)) hb)
        (padicValRat.min_le_padicValRat_add hsum)

/-! ## The valuation of a sum with a unique strictly minimal term -/

/-- If `padicValRat p (f i₀)` is strictly below the valuation of every other term of a
nonempty finite sum, and the sum is nonzero, then the valuation of the sum is the valuation of
the minimal term. -/
theorem padicValRat_finset_sum_eq_min {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℚ}
    {i₀ : ι} (hne : s.Nonempty) (hzero : ∀ i ∈ s, f i ≠ 0)
    (hsum : ∑ i ∈ s, f i ≠ 0) (hi₀ : i₀ ∈ s)
    (hmin : ∀ i ∈ s, i ≠ i₀ → padicValRat p (f i₀) < padicValRat p (f i)) :
    padicValRat p (∑ i ∈ s, f i) = padicValRat p (f i₀) := by
  have hne' : s.Nonempty := hne
  have hmem : i₀ ∉ s.erase i₀ := Finset.notMem_erase i₀ s
  have hins : insert i₀ (s.erase i₀) = s := Finset.insert_erase hi₀
  have hsum' : f i₀ + ∑ i ∈ s.erase i₀, f i ≠ 0 := by
    rw [← hins, Finset.sum_insert hmem] at hsum
    exact hsum
  rw [← hins, Finset.sum_insert hmem]
  by_cases h0 : ∑ i ∈ s.erase i₀, f i = 0
  · rw [h0, add_zero]
  · have hzeroT : ∀ i ∈ s.erase i₀, f i ≠ 0 :=
      fun i hi => hzero i (Finset.mem_erase.mp hi).2
    have hleT : ∀ i ∈ s.erase i₀, padicValRat p (f i₀) + 1 ≤ padicValRat p (f i) := by
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.mp hi
      have hlt := hmin i his hii
      omega
    have hb : padicValRat p (f i₀) + 1 ≤ padicValRat p (∑ i ∈ s.erase i₀, f i) :=
      padicValRat_finset_sum_ge_of_forall_le (s.erase i₀) f _ hzeroT hleT h0
    have hlt : padicValRat p (f i₀) < padicValRat p (∑ i ∈ s.erase i₀, f i) := by omega
    exact padicValRat.add_eq_of_lt hsum' (hzero i₀ hi₀) h0 hlt

/-- The same statement with the nonemptiness witness supplied by the membership hypothesis;
this is the argument order used by the specialisations below. -/
theorem padicValRat_finset_sum_eq_min' {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℚ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hzero : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ i₀ → padicValRat p (f i₀) < padicValRat p (f i)) :
    padicValRat p (∑ i ∈ s, f i) = padicValRat p (f i₀) :=
  padicValRat_finset_sum_eq_min ⟨i₀, hi₀⟩ hzero hsum hi₀ hmin

/-- The interval case `s = Finset.Icc a b`, the shape occurring in reciprocal sums. -/
theorem padicValRat_Icc_sum_eq_min {a b : ℕ} {f : ℕ → ℚ} {k₀ : ℕ} (hab : a ≤ b)
    (hzero : ∀ k ∈ Finset.Icc a b, f k ≠ 0) (hsum : ∑ k ∈ Finset.Icc a b, f k ≠ 0)
    (hk₀ : k₀ ∈ Finset.Icc a b)
    (hmin : ∀ k ∈ Finset.Icc a b, k ≠ k₀ → padicValRat p (f k₀) < padicValRat p (f k)) :
    padicValRat p (∑ k ∈ Finset.Icc a b, f k) = padicValRat p (f k₀) :=
  padicValRat_finset_sum_eq_min (Finset.nonempty_Icc.mpr hab) hzero hsum hk₀ hmin

/-! ## The numerator and denominator at a nonnegative valuation -/

/-- If the `p`-adic valuation of a rational number is a nonnegative `e`, then the numerator
carries the whole valuation and the denominator is `p`-free. -/
theorem padicValRat_num_den_of_nonneg {S : ℚ} {e : ℤ} (hS : padicValRat p S = e)
    (he : 0 ≤ e) : padicValInt p S.num = e.toNat ∧ multiplicity p S.den = 0 := by
  have hd : e = (padicValInt p S.num : ℤ) - (multiplicity p S.den : ℤ) := by
    rw [← hS, padicValRat_def]
  rcases Rat.num_or_den_zero_padicVal S (Fact.out : Nat.Prime p) with h0 | h0
  · have hb : multiplicity p S.den = 0 := by omega
    have he0 : e = 0 := by omega
    rw [he0] at *
    simp [h0, hb]
  · have ha : padicValInt p S.num = e.toNat := by
      have hcast : (padicValInt p S.num : ℤ) = e := by omega
      have h2 : (padicValInt p S.num : ℤ) = (e.toNat : ℤ) :=
        hcast.trans (Int.toNat_of_nonneg he).symm
      exact Nat.cast_injective h2
    exact ⟨ha, h0⟩

/-- If `padicValRat p S = e`, then `p ^ k` divides the numerator of `S` for every `k ≤ e`. -/
theorem padicValSumMin_dvd_num {S : ℚ} {e : ℤ} (hS : padicValRat p S = e) {k : ℕ}
    (hk : (k : ℤ) ≤ e) : (p : ℤ) ^ k ∣ S.num := by
  have hd : e = (padicValInt p S.num : ℤ) - (multiplicity p S.den : ℤ) := by
    rw [← hS, padicValRat_def]
  have hle : k ≤ padicValInt p S.num := by omega
  exact (padicValInt_dvd_iff k S.num).mpr (Or.inr hle)

end GoldbachCircleToolkit.PadicValSumMin
