import Mathlib

/-!
# Near-ratio fibers of prime products

SPDX-License-Identifier: Apache-2.0

Suppose `p` is fixed and `q` is a tuple of primes with a separate lower bound in
each coordinate. If `m*p` and `n*∏ i, q i` are within `W`, every coordinate of `q`
divides one of the two positive integers `m*p ± e` for some `e ≤ W`.
The count uses `m` and `e` as indices, so the upper bound is linear in `M`.
-/

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.PrimeProductRatioFibers

/-- Two positive multipliers at most `M` bring the products within `W`. -/
def ratioBand (M W p q : ℕ) : Prop :=
  ∃ m ∈ Icc 1 M, ∃ n ∈ Icc 1 M, max (m*p) (n*q) - min (m*p) (n*q) ≤ W

theorem ratioBand_comm (M W p q : ℕ) : ratioBand M W p q ↔ ratioBand M W q p := by
  constructor <;> rintro ⟨m, hm, n, hn, hd⟩ <;>
    exact ⟨n, hn, m, hm, by simpa only [max_comm, min_comm] using hd⟩

/-- A positive integer at most `Y^d` has at most `d` distinct prime divisors at least `Y`. -/
theorem card_largePrimeFactors_le (v d : ℕ) (Y : ℝ) (hv : 0 < v) (hY : 1 < Y)
    (hcap : (v : ℝ) ≤ Y^d) :
    (v.primeFactors.filter (fun q : ℕ => Y ≤ (q : ℝ))).card ≤ d := by
  classical
  let P := v.primeFactors.filter (fun q : ℕ => Y ≤ (q : ℝ))
  have hprod : (∏ q ∈ P, q) ∣ v :=
    (prod_dvd_prod_of_subset P v.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd v)
  have hlower : Y^P.card ≤ (∏ q ∈ P, q : ℕ) := by
    rw [←prod_const, Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => (zero_lt_one.trans hY).le) (fun q hq => (mem_filter.mp hq).2)
  have hupper : (↑(∏ q ∈ P, q) : ℝ) ≤ v := by
    exact_mod_cast Nat.le_of_dvd hv hprod
  exact (pow_le_pow_iff_right₀ hY).mp (hlower.trans (hupper.trans hcap))

/-- Count marked prime tuples in a fixed near-ratio fiber. The multiplier of the right product
does not enter the bound. Large coordinates can use smaller counting exponents `d i`. -/
theorem card_ratioBand_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℕ)) (p M W : ℕ)
    (Y : ι → ℝ) (d : ι → ℕ) (hW : W < p)
    (hY : ∀ i, 1 < Y i) (hcap : ∀ i, ((M*p+W : ℕ) : ℝ) ≤ (Y i)^(d i))
    (hS : ∀ f ∈ S, ∀ i, (f i).Prime ∧ Y i ≤ (f i : ℝ)) :
    (S.filter (fun f : ι → ℕ => ratioBand M W p (∏ i, f i))).card ≤
      2*M*(W+1)*(∏ i, d i) := by
  classical
  let I := (Icc 1 M) ×ˢ (Icc 0 W)
  let A := fun (v : ℕ) i => v.primeFactors.filter (fun q : ℕ => Y i ≤ (q : ℝ))
  let F := fun z : ℕ × ℕ => Fintype.piFinset (A (z.1*p+z.2)) ∪ Fintype.piFinset (A (z.1*p-z.2))
  have hdivisors (f : ι → ℕ) (hf : f ∈ S) (v n : ℕ) (hv : 0 < v) (he : v = n*(∏ i, f i)) :
      f ∈ Fintype.piFinset (A v) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hp, hprime⟩ := hS f hf i
    have hd : f i ∣ ∏ j, f j := dvd_prod_of_mem f (mem_univ i)
    have hdv : (∏ j, f j) ∣ v := ⟨n, he.trans (Nat.mul_comm _ _)⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd.trans hdv, hv.ne'⟩, hprime⟩
  have hshift (m e : ℕ) (hm : m ∈ Icc 1 M) (he : e ∈ Icc 0 W) :
      0 < m*p-e ∧ m*p+e ≤ M*p+W := by
    have hp : p ≤ m*p := by simpa only [one_mul] using Nat.mul_le_mul_right p (mem_Icc.mp hm).1
    have he' := (mem_Icc.mp he).2
    exact ⟨by omega, Nat.add_le_add (Nat.mul_le_mul_right p (mem_Icc.mp hm).2) he'⟩
  have hcover : S.filter (fun f : ι → ℕ => ratioBand M W p (∏ i, f i)) ⊆ I.biUnion F := by
    intro f hf
    obtain ⟨hfS, m, hm, n, _hn, hd⟩ := mem_filter.mp hf
    by_cases hle : n*(∏ i, f i) ≤ m*p
    · let e := m*p-n*(∏ i, f i)
      have he : e ∈ Icc 0 W := mem_Icc.mpr ⟨Nat.zero_le _, by
        simpa only [e, max_eq_left hle, min_eq_right hle] using hd⟩
      exact mem_biUnion.mpr ⟨(m,e), mem_product.mpr ⟨hm,he⟩,
        mem_union.mpr (Or.inr (hdivisors f hfS _ n (hshift m e hm he).1 (Nat.sub_sub_self hle)))⟩
    · have hle' : m*p ≤ n*(∏ i, f i) := le_of_not_ge hle
      let e := n*(∏ i, f i)-m*p
      have he : e ∈ Icc 0 W := mem_Icc.mpr ⟨Nat.zero_le _, by
        simpa only [e, max_eq_right hle', min_eq_left hle'] using hd⟩
      have hv : 0 < m*p+e := (hshift m e hm he).1.trans_le (by omega)
      exact mem_biUnion.mpr ⟨(m,e), mem_product.mpr ⟨hm,he⟩,
        mem_union.mpr (Or.inl (hdivisors f hfS _ n hv (Nat.add_sub_of_le hle')))⟩
  have hboxes (v : ℕ) (hv : 0 < v) (hbound : v ≤ M*p+W) :
      (Fintype.piFinset (A v)).card ≤ ∏ i, d i := by
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun i _ => card_largePrimeFactors_le v (d i) (Y i) hv (hY i)
      ((Nat.cast_le.mpr hbound).trans (hcap i))
  have hF (z : ℕ × ℕ) (hz : z ∈ I) : (F z).card ≤ 2*(∏ i, d i) := by
    obtain ⟨hm,he⟩ := mem_product.mp hz
    obtain ⟨hpos,hcap'⟩ := hshift z.1 z.2 hm he
    have hplus : 0 < z.1*p+z.2 := hpos.trans_le (by omega)
    have hminus : z.1*p-z.2 ≤ M*p+W := (show z.1*p-z.2 ≤ z.1*p+z.2 by omega).trans hcap'
    exact (card_union_le _ _).trans ((Nat.add_le_add (hboxes _ hplus hcap')
      (hboxes _ hpos hminus)).trans_eq (two_mul _).symm)
  calc
    _ ≤ (I.biUnion F).card := card_le_card hcover
    _ ≤ ∑ z ∈ I, (F z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ I, 2*(∏ i, d i) := sum_le_sum hF
    _ = _ := by simp [I, Nat.card_Icc]; ring

end GoldbachCircleToolkit.PrimeProductRatioFibers
