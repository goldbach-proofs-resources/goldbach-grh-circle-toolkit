/-
All-exponent-2 cycle peak external-input, band-count, arbitrary-order global weighted cut,
five-row exclusion certificate, and `EffectiveAbc`-conditional weight bounds for odd perfect
number upward-order graphs.

Section breakdown (unconditional vs. conditional):
- **Unconditional sections** (zero open conjectures):
  `UpShareRoots`, `UpShareCertificate` (`five_rows_impossible`), `UpShareGap`, `UpShareParent`,
  `UpShareRow`, `UpShareCut` (`weighted_cut`, `target_pay`, `marked_cut`), `UpSharePeak`
  (`peak_alternative`), `UpShareBoundary`, `UpShareMiddle` (`peak_cases`), and `UpShareBand`
  (`band_bound`).
- **Conditional section** (parameterized by `abc : EffectiveAbc`, the open effective abc
  conjecture): `UpShareWeight` (`weight_large`, `source_weight`, `few_failures`).

Pure Mathlib + `OddPerfectUpwardOrderCoreKit` + `OddPerfectFamily385Kit`, zero external axioms.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11347` (`Conjectures/OddPerfect/UpwardOrderUnconditional/UpShare*.lean`,
Apache-2.0, see LICENSE). Full provenance lives in `docs/attribution.d/OddPerfectUpShareCutKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.OddPerfectUpwardOrderCoreKit
import GoldbachCircleToolkit.OddPerfectFamily385Kit

namespace GoldbachCircleToolkit.OddPerfectUpwardOrder

-- === Section: UpShareWeight ===
section
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

variable {n p q D : ℕ}

theorem square_row (ha : n.factorization p = 2) : row n p = p^2+p+1 := by
  simp [row,ha,sum_range_succ]
  ring

theorem square_up_one (hq : q.Prime) (ha : n.factorization p = 2)
    (hpq : p < q) (hd : q ∣ row n p) : (row n p).factorization q = 1 := by
  have h := hq.factorization_pos_of_dvd (row_pos n p).ne' hd
  by_contra he
  have hv := (hq.pow_dvd_iff_le_factorization (row_pos n p).ne').mpr
    (show 2 ≤ (row n p).factorization q by omega)
  have hh := Nat.le_of_dvd (row_pos n p) hv
  rw [square_row ha] at hh
  by_cases hz : p = 0
  · subst p
    norm_num at hh
    nlinarith [hq.two_le]
  have hpos : 0 < p := Nat.pos_of_ne_zero hz
  nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q from hpq) 2]

theorem edge_row (e : edge D n p q) : q ∣ row n p := by
  obtain ⟨hp,_,hd⟩ := mem_filter.mp e.1
  rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hd
  exact hd

theorem square_charge (hq : q ∈ n.primeFactors) (ha : n.factorization p = 2)
    (e : edge D n p q) (he : ¬exceptional n p) :
    L p ≤ collision n p := by
  have hv := square_up_one (Nat.prime_of_mem_primeFactors hq) ha e.2.2.2.2.2 (edge_row e)
  have hsh : shared n q := by
    by_contra hh
    exact he ⟨q,hq,hh,hv⟩
  apply le_trans (lmono (Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1).pos e.2.2.2.2.2.le)
  exact single_le_sum (f := L)
    (fun _ hh => lnonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hh).1).pos)
    (mem_filter.mpr ⟨hq,hsh,hv⟩)

def baseCut (ε : ℝ) : ℕ :=
  ⌈Real.exp ((2*L (cutoff (ε/5)) + L 2)/(2*ε))⌉₊

theorem cut_absorb {ε : ℝ} (he : 0 < ε) (hc : baseCut ε ≤ p) :
    2*L (cutoff (ε/5)) + L 2 ≤ 2*ε*L p := by
  have ht : Real.exp ((2*L (cutoff (ε/5)) + L 2)/(2*ε)) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hh := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,div_le_iff₀ (by positivity),mul_comm (Real.log (p : ℝ))] at hh
  exact hh

theorem weight_large (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (hp : p ∈ n.primeFactors) (ha : 4 ≤ n.factorization p)
    (hc : baseCut ε ≤ p) (hu : ¬exceptional n p) :
    (1/2-ε) * (n.factorization p : ℝ) * L p ≤ collision n p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := abc_simple abc (by positivity : 0 < ε/5) pp.one_lt (n.factorization p)
  change ((1-2*(ε/5)) * ((n.factorization p : ℝ)+1) - 3) * L p -
    2*L (cutoff (ε/5)) ≤ L (simple (row n p)) at h
  have h1 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n.factorization p by exact_mod_cast ha)
    (lnonneg pp.pos)
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  linarith [cut_absorb he hc,clean_upper ho hn hp hu]

theorem source_weight (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (hp : p ∈ sources D n) (hc : baseCut ε ≤ p)
    (hu : ¬exceptional n p) :
    (1/2-ε) * (n.factorization p : ℝ) * L p ≤ collision n p := by
  obtain ⟨h,q,hq,e⟩ := mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors h
  have hv := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
  have hev := Nat.even_iff.mp e.2.2.2.2.1
  by_cases ha : n.factorization p = 2
  · have hx := square_charge hq ha e hu
    rw [ha,Nat.cast_ofNat]
    linarith [mul_nonneg he.le (lnonneg pp.pos)]
  exact weight_large abc ho hn he h (by omega) hc hu

theorem few_failures (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    ((sources D n).filter fun p => collision n p <
      (1/2-ε) * (n.factorization p : ℝ) * L p).card ≤ baseCut ε + 1 := by
  let E := n.primeFactors.filter (exceptional n)
  have he1 : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact exceptional_unique ho hn (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  apply le_trans _ ((card_union_le (range (baseCut ε)) E).trans
    (Nat.add_le_add (card_range _).le he1))
  apply card_le_card
  intro p hp
  obtain ⟨h,hlt⟩ := mem_filter.mp hp
  by_cases hc : p < baseCut ε
  · exact mem_union_left _ (mem_range.mpr hc)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,by
    by_contra hu
    exact hlt.not_ge (source_weight abc ho hn he h (le_of_not_gt hc) hu)⟩)

end
end UpwardOrder.Family385
end

-- === Section: UpShareRoots ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

/-- All square rows in the class 1 mod 3. -/
def block (n : ℕ) :=
  n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x-1

variable {n p q x : ℕ}

theorem block_prime (hx : x ∈ block n) : x.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1

theorem block_residue (hx : x ∈ block n) : x % 3 = 1 := by
  have h := (block_prime hx).one_lt
  have := (mem_filter.mp hx).2.2
  omega

theorem block_large (hx : x ∈ block n) : 3 < x := by
  have := (block_prime hx).one_lt
  have := block_residue hx
  omega

theorem block_three (hx : x ∈ block n) : 3 ∣ row n x :=
  row_dvd_of_dvd_length (block_prime hx) (mem_filter.mp hx).2.2
    (by rw [(mem_filter.mp hx).2.1])

theorem square_residue (hq : q.Prime) (ha : n.factorization p = 2)
    (hd : q ∣ row n p) : q = 3 ∨ 3 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · have he := orderOf_eq_one_iff.mp h
    have hd3 : q ∣ 3 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [he] at hz
      push_cast
      linear_combination hz
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
  · right
    rw [← h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

theorem square_mark (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (ha : n.factorization p = 2) (hlt : p < q) (hd : q ∣ row n p) :
    edge 3 n p q := by
  have : Fact q.Prime := ⟨hq⟩
  have pp := Nat.prime_of_mem_primeFactors hp
  have hi : p ∈ incoming n q := by
    refine mem_filter.mpr ⟨hp,hlt.ne,?_⟩
    rw [Nat.sum_divisors_prime_pow pp]
    exact hd
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have h : deg p q = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · have he := congrArg ZMod.val (orderOf_eq_one_iff.mp h)
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_one] at he
      exact (pp.ne_one he).elim
    exact h
  exact ⟨hi,by rw [h]; decide,h.le,by rw [h]; decide,by rw [ha]; decide,hlt⟩

theorem pair_space (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q.Prime) (h3 : q ≠ 3) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 3*q ≤ p+x+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hc := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
  have h1 := block_residue hp
  have h2 := block_residue hx
  rw [square_row (mem_filter.mp hp).2.1] at hd
  rw [square_row (mem_filter.mp hx).2.1] at hf
  have ha : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hb : (x : ZMod q)^2+x+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz : ((p : ZMod q) - x)*(p+x+1) = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp hz with h|h
  · have eq := sub_eq_zero.mp h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh : q ∣ x-p := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
    · have hh : q ∣ p-x := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
  · have hh : q ∣ p+x+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)

theorem second_far (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 2*q < x := by
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have hqo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have h3 := block_large hp
  have h := pair_space hp hx (Nat.prime_of_mem_primeFactors hq) (by omega) hne hd hf
  rw [Nat.odd_iff] at hpo hqo
  omega

end
end UpwardOrder.Family385
end

-- === Section: UpShareCertificate ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def fiveRows : List ℕ := [19,5419,331,292969,163]
def forcedRest : List ℕ := [19,31,61,67,127,139,163,313]
def forcedMass : ℕ := 3^5 * 7^2 * forcedRest.prod

theorem forced_mass_abundant : 2 * forcedMass < ArithmeticFunction.sigma 1 forcedMass := by
  have hb := LocalBalance.compatible_bound forcedRest (by decide +kernel)
  have hmul : ∀ {a b : ℕ}, a.Coprime b →
      ArithmeticFunction.sigma 1 (a * b) =
        ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
    fun h => ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  have h3 : ArithmeticFunction.sigma 1 (3^5) = 364 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have h7 : ArithmeticFunction.sigma 1 (7^2) = 57 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
    decide
  rw [forcedMass, hmul (by decide +kernel : (3^5*7^2 : ℕ).Coprime forcedRest.prod),
    hmul (by decide : (3^5 : ℕ).Coprime (7^2)), h3, h7]
  exact lt_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_left (364*57) hb)

theorem forced_mass_dvd : forcedMass ∣ ∏ p ∈ fiveRows.toFinset, ∑ i ∈ range 3, p^i := by
  rw [List.prod_toFinset (fun p => ∑ i ∈ range 3, p^i) (show fiveRows.Nodup by decide)]
  simp only [sum_range_succ,sum_range_zero]
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

theorem five_rows_impossible {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ fiveRows, p ∈ n.primeFactors ∧ 3 ∣ n.factorization p + 1) : False := by
  have ho : Odd forcedMass := Nat.odd_iff.mpr (by decide +kernel)
  have h := LocalBalance.row_cut hn ho fiveRows.toFinset (fun _ => 3)
    (fun p hp => hs p (List.mem_toFinset.mp hp)) forced_mass_dvd
  exact forced_mass_abundant.not_ge h

end
end UpwardOrder.Family385
end

-- === Section: UpShareGap ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

variable {n p q x : ℕ}

theorem block_odd (hx : x ∈ block n) : Odd x :=
  (block_prime hx).odd_of_ne_two (by have := block_large hx; omega)

theorem second_exact (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) :
    x+p+1 = 3*q ∨ 6*q < x := by
  have hfar := second_far ho hp hx hq hlt hne hd hf
  have qp := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨qp⟩
  have h3 : 3 < q := (block_large hp).trans hlt
  have h6 : Nat.Coprime 6 q := Nat.Coprime.mul_left
    (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega)))
    ((Nat.coprime_primes Nat.prime_three qp).mpr (by omega))
  have h1 := block_residue hp
  have h2 := block_residue hx
  have hpo := Nat.odd_iff.mp (block_odd hp)
  have hxo := Nat.odd_iff.mp (block_odd hx)
  have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have hge := pair_space hp hx qp (by omega) hne hd hf
  rw [square_row (mem_filter.mp hp).2.1] at hd
  rw [square_row (mem_filter.mp hx).2.1] at hf
  have ha : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hb : (x : ZMod q)^2+x+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz : ((x : ZMod q) - p)*(x+p+1) = 0 := by linear_combination hb - ha
  rcases mul_eq_zero.mp hz with h|h
  · have hh : q ∣ x-p := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : p ≤ x),h]
    have := Nat.le_of_dvd (by omega : 0 < x-p) (h6.mul_dvd_of_dvd_of_dvd (by omega) hh)
    omega
  · have hh : q ∣ x+p+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    by_cases he : x+p+1 = 3*q
    · exact Or.inl he
    have hv := Nat.dvd_sub hh (dvd_mul_left q 3)
    have := Nat.le_of_dvd (by omega : 0 < x+p+1-3*q)
      (h6.mul_dvd_of_dvd_of_dvd (by omega) hv)
    omega

theorem small_output (hx : x ∈ block n) (hu : x ∈ sources 3 n)
    (hq : q.Prime) (h3 : q ≠ 3) (hqx : q < x) (hd : q ∣ row n x) :
    3*q < x := by
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp hu
  have zp := Nat.prime_of_mem_primeFactors hz
  have hxz := e.2.2.2.2.2
  have hx3 := block_large hx
  have cp := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
  have cz := Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three zp).mpr (by omega))
    ((Nat.coprime_primes hq zp).mpr (by omega))
  have hv := cz.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd (block_three hx) hd) (edge_row e)
  have ht := Nat.le_of_dvd (row_pos n x) hv
  rw [square_row (mem_filter.mp hx).2.1] at ht
  have haz := Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  have hax := Nat.odd_iff.mp (block_odd hx)
  by_contra! h
  nlinarith [Nat.mul_le_mul h (show x+2 ≤ z by omega)]

theorem active_far (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) (hu : x ∈ sources 3 n) : 6*q < x := by
  have h := second_far ho hp hx hq hlt hne hd hf
  have h3 := block_large hp
  have := small_output hx hu (Nat.prime_of_mem_primeFactors hq) (by omega) (by omega) hf
  rcases second_exact ho hp hx hq hlt hne hd hf with h|h <;> omega

theorem another_feed (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ha : n.factorization p = 2)
    (hb : 2 ≤ n.factorization q) (hlt : p < q) (hd : q ∣ row n p) :
    ∃ x ∈ feeds n q, p ≠ x := by
  have h1 := square_up_one (Nat.prime_of_mem_primeFactors hq) ha hlt hd
  by_contra! hh
  have hu : ¬shared n q := by
    have hi : (feeds n q).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      (hh x hx).symm.trans (hh y hy))
    unfold shared
    omega
  have := unique_value ho hn hq hu (one_feed hp hq h1)
  omega

theorem second_choice (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ block n) (hq : q ∈ n.primeFactors) (hb : 2 ≤ n.factorization q)
    (hlt : p < q) (hd : q ∣ row n p) :
    ∃ x ∈ feeds n q, p ≠ x ∧
      (x ∈ block n → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) := by
  obtain ⟨x,hx,hne⟩ := another_feed ho hn (mem_filter.mp hp).1 hq
    (mem_filter.mp hp).2.1 hb hlt hd
  have hf := (mem_filter.mp hx).2
  exact ⟨x,hx,hne,fun hx' => ⟨second_far ho hp hx' hq hlt hne hd hf,
    active_far ho hp hx' hq hlt hne hd hf⟩⟩

end
end UpwardOrder.Family385
end

-- === Section: UpShareParent ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def inside (n : ℕ) (U : Finset ℕ) :=
  U.filter fun q => feeds n q ⊆ U
def rim (n : ℕ) (U : Finset ℕ) := U \ inside n U
def risingInto (n q : ℕ) := ∃ p ∈ feeds n q, p < q
def linked (n : ℕ) (U : Finset ℕ) := (inside n U).filter (risingInto n)
def fastLinked (n : ℕ) (U : Finset ℕ) := (linked n U).filter fun q =>
  ∀ x ∈ feeds n q, q < x → x ∈ sources 3 n

variable {n p q x : ℕ} {U : Finset ℕ}

theorem has_feed (hn : n.Perfect) (hq : q ∈ n.primeFactors) : (feeds n q).Nonempty := by
  by_contra he
  have qp := Nat.prime_of_mem_primeFactors hq
  have hpos := qp.factorization_pos_of_dvd (mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2)
  rw [← perfect_rows hn,Nat.factorization_prod_apply (fun p _ => (row_pos n p).ne')] at hpos
  have hz : ∑ p ∈ n.primeFactors, (row n p).factorization q = 0 := by
    apply sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd fun hd => he ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
  omega

theorem sole_far (ho : Odd n) (hn : n.Perfect) (hq : q ∈ block n)
    (hx : x ∈ block n) (hf : x ∈ feeds n q) (hu : ¬shared n q) :
    3*q < 2*x := by
  have hv := unique_value ho hn (mem_filter.mp hq).1 hu hf
  rw [(mem_filter.mp hq).2.1] at hv
  have hq2 := ((block_prime hq).pow_dvd_iff_le_factorization (row_pos n x).ne').mpr hv.le
  have h3 := block_large hq
  have hc := ((Nat.coprime_primes Nat.prime_three (block_prime hq)).mpr
    (by omega)).pow_right 2
  have h := Nat.le_of_dvd (row_pos n x) (hc.mul_dvd_of_dvd_of_dvd (block_three hx) hq2)
  rw [square_row (mem_filter.mp hx).2.1] at h
  by_contra! hle
  nlinarith [Nat.pow_le_pow_left hle 2]

theorem feeder_growth (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ inside n U) :
    ∃ x ∈ feeds n q, 3*q < 2*x ∧
      (risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) := by
  obtain ⟨hu,hf⟩ := mem_filter.mp hq
  have hb := hs hu
  have hm := (mem_filter.mp hb).1
  by_cases hr : risingInto n q
  · obtain ⟨p,hp,hlt⟩ := hr
    obtain ⟨x,hx,_,h⟩ := second_choice ho hn (hs (hf hp)) hm
      (mem_filter.mp hb).2.1.ge hlt (mem_filter.mp hp).2
    have h' := h (hs (hf hx))
    exact ⟨x,hx,by have := h'.1; omega,fun _ => h'⟩
  obtain ⟨x,hx⟩ := has_feed hn hm
  by_cases hsh : shared n q
  · have hnle : ¬(feeds n q).card ≤ 1 := by unfold shared at hsh; omega
    rw [card_le_one] at hnle
    push Not at hnle
    obtain ⟨a,ha,b,hb',hne⟩ := hnle
    have hh := pair_space (hs (hf ha)) (hs (hf hb')) (block_prime hb)
      (by have := block_large hb; omega) hne (mem_filter.mp ha).2 (mem_filter.mp hb').2
    have hea := Nat.odd_iff.mp (block_odd (hs (hf ha)))
    have heb := Nat.odd_iff.mp (block_odd (hs (hf hb')))
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨b,hb',by omega,fun he => (hr he).elim⟩
    · exact ⟨a,ha,by omega,fun he => (hr he).elim⟩
  exact ⟨x,hx,sole_far ho hn hb (hs (hf hx)) hx hsh,fun he => (hr he).elim⟩

theorem top_rim (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ U) (ht : ∀ x ∈ U, 2*x ≤ 3*q) : q ∈ rim n U := by
  refine mem_sdiff.mpr ⟨hq,fun hi => ?_⟩
  obtain ⟨x,hx,hlt,_⟩ := feeder_growth ho hn hs hi
  exact hlt.not_ge (ht x ((mem_filter.mp hi).2 hx))

theorem rising_rim (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ U) (hr : risingInto n q) (ht : ∀ x ∈ U, x ≤ 2*q) : q ∈ rim n U := by
  refine mem_sdiff.mpr ⟨hq,fun hi => ?_⟩
  obtain ⟨x,hx,_,h⟩ := feeder_growth ho hn hs hi
  exact (h hr).1.not_ge (ht x ((mem_filter.mp hi).2 hx))

theorem rim_source (hq : q ∈ rim n U) : ∃ x ∈ feeds n q, x ∉ U := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hq
  by_contra! he
  exact h' (mem_filter.mpr ⟨h,fun x hx => he x hx⟩)

end
end UpwardOrder.Family385
end

-- === Section: UpShareRow ===
section
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {n x q : ℕ} {S : Finset ℕ}

/-- W is summed once per vertex. -/
def w (q : ℕ) : ℝ := (q:ℝ)^2 * L q
def W (U : Finset ℕ) := ∑ q ∈ U, w q

def fast (n q : ℕ) := ∀ x ∈ feeds n q, q < x → x ∈ sources 3 n

def rate (n q : ℕ) : ℝ :=
  9 + (if risingInto n q then 7 else 0) +
    (if risingInto n q ∧ fast n q then 128 else 0)

def budget (n x : ℕ) : ℝ :=
  8 * w x - (if x ∈ sources 3 n then 4 * w x else 0)

theorem w_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ w p :=
  mul_nonneg (sq_nonneg _) (lnonneg hp.pos)

theorem log_support {m : ℕ} (hs : S ⊆ m.primeFactors) :
    ∑ q ∈ S, L q = L (∏ q ∈ S, q) := by
  unfold L
  rw [Nat.cast_prod,Real.log_prod]
  intro q hq
  exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero

theorem row_reserve (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    3 * ∏ q ∈ S, q ≤ row n x ∧
    (x ∈ sources 3 n → ∏ q ∈ S, q ≤ x) := by
  have h3 : 3 ∉ S := fun h => (lt_irrefl 3) (block_large (hs 3 h).1)
  have hu : insert 3 S ⊆ (row n x).primeFactors := by
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,block_three hx,(row_pos _ _).ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨block_prime (hs r h).1,(hs r h).2.1,(row_pos _ _).ne'⟩
  have aux (T : Finset ℕ) (ht : T ⊆ (row n x).primeFactors) :
      ∏ r ∈ T, r ≤ row n x :=
    Nat.le_of_dvd (row_pos _ _) ((prod_dvd_prod_of_subset _ _ id ht).trans
      (Nat.prod_primeFactors_dvd _))
  constructor
  · simpa only [prod_insert h3] using aux _ hu
  intro h
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp h
  have hlt := e.2.2.2.2.2
  have hx3 := block_large hx
  have hnz : z ∉ insert 3 S := by
    intro hm
    rcases mem_insert.mp hm with h|h
    · omega
    have := (hs z h).2.2
    omega
  have hv := aux (insert z (insert 3 S)) (insert_subset
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hz,edge_row e,
      (row_pos _ _).ne'⟩) hu)
  rw [prod_insert hnz,prod_insert h3,square_row (mem_filter.mp hx).2.1] at hv
  by_contra! hgt
  nlinarith [Nat.mul_le_mul hlt.le hgt.le]

theorem row_log (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    ∑ q ∈ S, L q ≤ 2 * L x ∧
    (x ∈ sources 3 n → ∑ q ∈ S, L q ≤ L x) := by
  have hsub : S ⊆ n.primeFactors := fun r hr => (mem_filter.mp (hs r hr).1).1
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (block_prime (hs q hq).1).pos
  obtain ⟨ht,hu⟩ := row_reserve hx hs
  rw [log_support hsub]
  refine ⟨?_,fun h => lmono hpos (hu h)⟩
  rw [square_row (mem_filter.mp hx).2.1] at ht
  have := block_large hx
  have hh := lmono hpos (show ∏ q ∈ S, q ≤ x^2 by nlinarith)
  rwa [lpow,Nat.cast_ofNat] at hh

theorem point_debit (hq : q ∈ block n) (hx : x ∈ feeds n q)
    (hfar : 3*q < 2*x) (hr : risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) :
    rate n q * w q ≤ 4 * (x:ℝ)^2 * L q := by
  rw [w,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (lnonneg (block_prime hq).pos)
  by_cases h : risingInto n q
  · obtain ⟨h2,h6⟩ := hr h
    by_cases hf : fast n q
    · have hbig := h6 (hf x hx (by omega))
      have hh : 6 * (q:ℝ) < x := by exact_mod_cast hbig
      simp only [rate,h,hf,true_and,↓reduceIte]
      nlinarith [sq_nonneg ((x:ℝ) - 6*q),show (0:ℝ) ≤ q by positivity]
    · have hh : 2 * (q:ℝ) < x := by exact_mod_cast h2
      simp only [rate,h,hf,true_and,↓reduceIte]
      nlinarith [sq_nonneg ((x:ℝ) - 2*q),show (0:ℝ) ≤ q by positivity]
  · have hh : 3 * (q:ℝ) < 2*x := by exact_mod_cast hfar
    simp [rate,h]
    nlinarith [sq_nonneg (2*(x:ℝ) - 3*q),show (0:ℝ) ≤ q by positivity]

theorem row_debit (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ x ∈ feeds n q ∧ 3*q < 2*x ∧
      (risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x))) :
    ∑ q ∈ S, rate n q * w q ≤ budget n x := by
  have h := sum_le_sum (s := S) (fun q hq => point_debit (hs q hq).1 (hs q hq).2.1
    (hs q hq).2.2.1 (hs q hq).2.2.2)
  rw [← mul_sum] at h
  have hg := row_log (S := S) hx fun q hq =>
    ⟨(hs q hq).1,(mem_filter.mp (hs q hq).2.1).2,by have := (hs q hq).2.2.1; omega⟩
  apply h.trans
  unfold budget w
  split
  · next he =>
    linarith [mul_le_mul_of_nonneg_left (hg.2 he) (sq_nonneg (x:ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hg.1 (sq_nonneg (x:ℝ))]

end
end UpwardOrder.Family385
end

-- === Section: UpShareCut ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

variable {n D q : ℕ} {U V : Finset ℕ}

theorem W_mono (h : U ⊆ V) (hs : V ⊆ block n) : W U ≤ W V :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hv _ => w_nonneg (block_prime (hs hv)))

theorem W_nonneg (hs : U ⊆ block n) : 0 ≤ W U :=
  sum_nonneg fun _ h => w_nonneg (block_prime (hs h))

theorem total_debit (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    ∑ q ∈ inside n U, rate n q * w q ≤ ∑ x ∈ U, budget n x := by
  choose! f hf hfar hmore using (fun q hq => feeder_growth ho hn hs (q := q) hq)
  have hfu : ∀ q ∈ inside n U, f q ∈ U :=
    fun q hq => (mem_filter.mp hq).2 (hf q hq)
  rw [← sum_fiberwise_of_maps_to hfu]
  apply sum_le_sum
  intro x hx
  apply row_debit (hs hx)
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact ⟨hs (mem_filter.mp h).1,hf q h,hfar q h,hmore q h⟩

theorem debit_eq (n : ℕ) (U : Finset ℕ) :
    ∑ q ∈ inside n U, rate n q * w q =
      9*W (inside n U) + 7*W (linked n U) + 128*W (fastLinked n U) := by
  unfold fastLinked linked W
  rw [filter_filter,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  unfold rate fast
  split_ifs <;> ring

theorem budget_eq (n : ℕ) (U : Finset ℕ) :
    ∑ x ∈ U, budget n x = 8*W U - 4*W (U ∩ sources 3 n) := by
  have hu : U ∩ sources 3 n = U.filter fun x => x ∈ sources 3 n := by ext; simp
  unfold W budget
  rw [hu,sum_filter,mul_sum,mul_sum,sum_sub_distrib]
  simp only [mul_ite,mul_zero]

theorem weighted_cut (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    W U + 7*W (linked n U) + 128*W (fastLinked n U) + 4*W (U ∩ sources 3 n)
      ≤ 9*W (rim n U) := by
  have h := total_debit ho hn hs
  rw [debit_eq,budget_eq] at h
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  linarith

theorem linked_pay (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    W (linked n U) + 16*W (fastLinked n U) + W (U ∩ sources 3 n) / 2 ≤ W (rim n U) := by
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  have hh : W (linked n U) ≤ W (inside n U) :=
    W_mono (filter_subset _ _) ((filter_subset _ _).trans hs)
  linarith [weighted_cut ho hn hs]

theorem all_active (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hu : U ⊆ sources 3 n) :
    36*W (linked n U) ≤ W U := by
  have eq : fastLinked n U = linked n U := by
    apply filter_true_of_mem
    intro q hq x hx _
    exact hu ((mem_filter.mp (mem_filter.mp hq).1).2 hx)
  have hi := weighted_cut ho hn hs
  rw [eq,inter_eq_left.mpr hu] at hi
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  have hh : W (linked n U) ≤ W (inside n U) :=
    W_mono (filter_subset _ _) ((filter_subset _ _).trans hs)
  linarith

theorem target_inside (hq : q ∈ targets D n) (hi : q ∈ inside n U) :
    q ∈ linked n U := by
  obtain ⟨_,p,e⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hi,p,mem_filter.mpr ⟨(mem_filter.mp e.1).1,edge_row e⟩,e.2.2.2.2.2⟩

theorem target_pay (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) (D : ℕ) :
    W (targets D n ∩ U) + 16*W (fastLinked n U) + W (U ∩ sources 3 n) / 2
      ≤ 2*W (rim n U) := by
  have hi : targets D n ∩ inside n U ⊆ linked n U :=
    fun _ h => target_inside (mem_inter.mp h).1 (mem_inter.mp h).2
  have h1 := W_mono hi ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
  have h2 : (targets D n ∩ U) \ (targets D n ∩ inside n U) ⊆ rim n U := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hq' => h' (mem_inter.mpr ⟨(mem_inter.mp h).1,hq'⟩)⟩
  have h3 := W_mono h2 (sdiff_subset.trans hs)
  have eq : W ((targets D n ∩ U) \ (targets D n ∩ inside n U)) +
      W (targets D n ∩ inside n U) = W (targets D n ∩ U) :=
    sum_sdiff (inter_subset_inter Subset.rfl (filter_subset _ _))
  linarith [linked_pay ho hn hs]

end
end UpwardOrder.Family385
end

-- === Section: UpSharePeak ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def zone (n x : ℕ) :=
  x ∈ n.primeFactors ∧ n.factorization x = 2 ∧ ∃ y ∈ feeds n x, n.factorization y = 2

/-- Includes any union of directed cycles with square exponents. -/
def supported (n : ℕ) (U : Finset ℕ) :=
  ∀ q ∈ U, q ∈ n.primeFactors ∧ n.factorization q = 2 ∧ ∃ p ∈ U, p ∈ feeds n q

def shortInput (n q : ℕ) :=
  ∃ x ∈ feeds n q, n.factorization x ≠ 2 ∨ ∃ y ∈ feeds n x, n.factorization y ≠ 2

variable {n p q x : ℕ} {U : Finset ℕ}

theorem in_zone (hs : supported n U) (hx : x ∈ U) : zone n x := by
  obtain ⟨h,ha,y,hy,hf⟩ := hs x hx
  exact ⟨h,ha,y,hf,(hs y hy).2.1⟩

theorem zone_class (h : zone n x) : x = 3 ∨ x ∈ block n := by
  obtain ⟨hx,ha,y,hy,he⟩ := h
  have h' := square_residue (Nat.prime_of_mem_primeFactors hx) he (mem_filter.mp hy).2
  exact h'.imp_right fun hr => mem_filter.mpr ⟨hx,ha,hr⟩

theorem input_from_outside (hn : n.Perfect) (hx : x ∈ feeds n q) (hz : ¬zone n x) :
    shortInput n q := by
  refine ⟨x,hx,?_⟩
  by_cases ha : n.factorization x = 2
  · obtain ⟨y,hy⟩ := has_feed hn (mem_filter.mp hx).1
    exact Or.inr ⟨y,hy,fun he => hz ⟨(mem_filter.mp hx).1,ha,y,hy,he⟩⟩
  · exact Or.inl ha

theorem three_destination (hz : zone n 3) (hq : q ∈ n.primeFactors)
    (hd : q ∣ row n 3) : q = 13 := by
  rw [square_row hz.2.1] at hd
  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq)
    (by decide : Nat.Prime 13)).mp hd

theorem thirteen_small (hz : zone n x) (hd : 13 ∣ row n x) (hle : x ≤ 2*13) : x = 3 := by
  have hp := Nat.prime_of_mem_primeFactors hz.1
  rw [square_row hz.2.1] at hd
  have he : ∀ i < 27, Nat.Prime i → 13 ∣ i^2+i+1 → i = 3 := by decide +kernel
  exact he x (by omega) hp hd

theorem zone_separation (ho : Odd n) (hp : zone n p) (hx : zone n x)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) :
    2*q < x ∧ (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61)) := by
  rcases zone_class hp with rfl|hp'
  · obtain rfl := three_destination hp hq hd
    have h2 : 2*13 < x := lt_of_not_ge fun h => hne (thirteen_small hx hf h).symm
    refine ⟨h2,fun hu => ?_⟩
    rcases zone_class hx with rfl|hx'
    · omega
    have hv := small_output hx' hu (by decide : Nat.Prime 13) (by decide) (by omega) hf
    by_cases h : 6*13 < x
    · exact Or.inl h
    have hp' := block_prime hx'
    rw [square_row hx.2.1] at hf
    have hsmall : ∀ i < 79, 39 < i → Nat.Prime i → 13 ∣ i^2+i+1 → i = 61 :=
      by decide +kernel
    exact Or.inr ⟨rfl,hsmall x (by omega) hv hp' hf⟩
  rcases zone_class hx with rfl|hx'
  · obtain rfl := three_destination hx hq hf
    exact (hne (thirteen_small hp hd (by omega))).elim
  exact ⟨second_far ho hp' hx' hq hlt hne hd hf,
    fun he => Or.inl (active_far ho hp' hx' hq hlt hne hd hf he)⟩

theorem peak_mark (hs : supported n U) (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    ∃ p ∈ U, edge 3 n p q := by
  obtain ⟨h,_,p,hp,hf⟩ := hs q hq
  have hne : p ≠ q := fun he => no_loop (hs p hp).1 (he.symm ▸ (mem_filter.mp hf).2)
  exact ⟨p,hp,square_mark (hs p hp).1 (Nat.prime_of_mem_primeFactors h)
    (hs p hp).2.1 (lt_of_le_of_ne (hm p hp) hne) (mem_filter.mp hf).2⟩

theorem peak_outside (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    ∃ x ∈ feeds n q, x ∉ U ∧ (zone n x → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61))) := by
  obtain ⟨p,hp,e⟩ := peak_mark hs hq hm
  obtain ⟨hq',ha,_⟩ := hs q hq
  have hlt := e.2.2.2.2.2
  have hd := edge_row e
  obtain ⟨x,hx,hne⟩ := another_feed ho hn (hs p hp).1 hq' (hs p hp).2.1 ha.ge hlt hd
  have h (hz : zone n x) := zone_separation ho (in_zone hs hp) hz hq' hlt hne hd
    (mem_filter.mp hx).2
  exact ⟨x,hx,fun he => by have := (h (in_zone hs he)).1; have := hm x he; omega,h⟩

theorem peak_alternative (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    shortInput n q ∨ ∃ x ∈ feeds n q, x ∉ U ∧ zone n x ∧ 2*q < x ∧
      (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61)) := by
  obtain ⟨x,hx,ho',hh⟩ := peak_outside ho hn hs hq hm
  by_cases hz : zone n x
  · exact Or.inr ⟨x,hx,ho',hz,hh hz⟩
  exact Or.inl (input_from_outside hn hx hz)

end
end UpwardOrder.Family385
end

-- === Section: UpShareBoundary ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def squares (n : ℕ) := n.primeFactors.filter fun p => n.factorization p = 2
def boundary (n : ℕ) := (squares n).filter fun q =>
  q = 3 ∨ q = 13 ∨ shortInput n q

variable {n q D : ℕ} {S T : Finset ℕ}

theorem square_nonneg (hs : S ⊆ squares n) : 0 ≤ W S :=
  sum_nonneg fun _ h => w_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs h)).1)

theorem square_mono (h : S ⊆ T) (ht : T ⊆ squares n) : W S ≤ W T :=
  sum_le_sum_of_subset_of_nonneg h fun _ hy _ =>
    w_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp (ht hy)).1)

theorem block_square (n : ℕ) : block n ⊆ squares n :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem rim_boundary (hn : n.Perfect) : rim n (block n) ⊆ boundary n := by
  intro q hq
  have hb := (mem_sdiff.mp hq).1
  have hs := (block_square n) hb
  obtain ⟨x,hx,he⟩ := rim_source hq
  refine mem_filter.mpr ⟨hs,Or.inr ?_⟩
  by_cases hz : zone n x
  · have h3 := (zone_class hz).resolve_right he
    subst x
    exact Or.inl (three_destination hz (mem_filter.mp hs).1 (mem_filter.mp hx).2)
  exact Or.inr (input_from_outside hn hx hz)

theorem others_boundary (hn : n.Perfect) : squares n \ block n ⊆ boundary n := by
  intro q hq
  obtain ⟨hs,hne⟩ := mem_sdiff.mp hq
  refine mem_filter.mpr ⟨hs,?_⟩
  have h := (mem_filter.mp hs).1
  obtain ⟨p,hp⟩ := has_feed hn h
  by_cases ha : n.factorization p = 2
  · exact Or.inl ((zone_class ⟨h,(mem_filter.mp hs).2,p,hp,ha⟩).resolve_right hne)
  exact Or.inr (Or.inr ⟨p,hp,Or.inl ha⟩)

theorem rim_plus_others (hn : n.Perfect) :
    W (rim n (block n)) + W (squares n \ block n) ≤ W (boundary n) := by
  have hd : Disjoint (rim n (block n)) (squares n \ block n) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1)
  have hh := square_mono (union_subset (rim_boundary hn) (others_boundary hn))
    (filter_subset _ _ : boundary n ⊆ squares n)
  unfold W at *
  rwa [sum_union hd] at hh

theorem square_cut (ho : Odd n) (hn : n.Perfect) :
    W (squares n) + 7*W (linked n (block n)) + 128*W (fastLinked n (block n)) +
      4*W (block n ∩ sources 3 n) ≤ 9*W (boundary n) := by
  have hh := weighted_cut ho hn (Subset.rfl : block n ⊆ block n)
  have he : W (squares n \ block n) + W (block n) = W (squares n) :=
    sum_sdiff (block_square n)
  have hpos := square_nonneg (sdiff_subset : squares n \ block n ⊆ squares n)
  linarith [rim_plus_others hn]

theorem marked_square_cut (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    W (targets D n ∩ squares n) + 16*W (fastLinked n (block n)) +
      W (block n ∩ sources 3 n) / 2 ≤ 2*W (boundary n) := by
  have hsub : (targets D n ∩ squares n) \ (targets D n ∩ block n) ⊆
      squares n \ block n := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun he => h' (mem_inter.mpr ⟨(mem_inter.mp h).1,he⟩)⟩
  have hle := square_mono hsub sdiff_subset
  have he : W ((targets D n ∩ squares n) \ (targets D n ∩ block n)) +
      W (targets D n ∩ block n) = W (targets D n ∩ squares n) :=
    sum_sdiff (inter_subset_inter Subset.rfl (block_square n))
  have hpos := square_nonneg (sdiff_subset : squares n \ block n ⊆ squares n)
  linarith [rim_plus_others hn,target_pay ho hn (Subset.rfl : block n ⊆ block n) D]

theorem marked_cut (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    W (targets D n) ≤ W (targets D n \ squares n) + 2*W (boundary n) := by
  have h1 := W_nonneg (inter_subset_left : block n ∩ sources 3 n ⊆ block n)
  have hf : fastLinked n (block n) ⊆ block n :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  have he : W (targets D n \ squares n) + W (targets D n ∩ squares n) = W (targets D n) :=
    by
      have eq : targets D n \ squares n = targets D n \ (targets D n ∩ squares n) := by
        ext q
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [eq]
      exact sum_sdiff inter_subset_left
  linarith [marked_square_cut ho hn D,W_nonneg hf]

end
end UpwardOrder.Family385
end

-- === Section: UpShareMiddle ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

/-- Two smaller cube-root columns in the same open interval cannot share a row. -/
def mediumRow (n q x : ℕ) :=
  x ∈ block n ∧ 2*q < x ∧ x < 3*q ∧ q ∣ row n x

def middle (n : ℕ) := (targets 3 n).filter fun q => ∃ x, mediumRow n q x

variable {n q r x : ℕ} {U : Finset ℕ}

theorem medium_inactive (hq : q ∈ targets 3 n) (h : mediumRow n q x) :
    x ∉ sources 3 n := by
  obtain ⟨hx,h2,h3,hd⟩ := h
  have hmod := cubic_target_mod (by decide) hq
  intro hu
  have ht := small_output hx hu (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
    (by omega) (by omega) hd
  omega

theorem medium_unique (hq : q ∈ targets 3 n) (hr : r ∈ targets 3 n)
    (ha : mediumRow n q x) (hb : mediumRow n r x) : q = r := by
  by_contra hne
  obtain ⟨hx,h2,h3,hd⟩ := ha
  obtain ⟨_,h2',h3',hd'⟩ := hb
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  have mq := cubic_target_mod (by decide) hq
  have mr := cubic_target_mod (by decide) hr
  have hc := Nat.Coprime.mul_right
    ((Nat.coprime_primes Nat.prime_three qp).mpr (by omega))
    ((Nat.coprime_primes Nat.prime_three rp).mpr (by omega))
  have hv := hc.mul_dvd_of_dvd_of_dvd (block_three hx)
    (((Nat.coprime_primes qp rp).mpr hne).mul_dvd_of_dvd_of_dvd hd hd')
  rw [square_row (mem_filter.mp hx).2.1] at hv
  obtain ⟨k,hk⟩ := hv
  have hpos := Nat.mul_pos qp.pos rp.pos
  have hmin : 1 < k := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul h2.le h2'.le,Nat.mul_le_mul_left (3*(q*r)) ht]
  have hmax : k < 3 := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul (show x+1 ≤ 3*q from h3) (show x+1 ≤ 3*r from h3'),
      Nat.mul_le_mul_left (3*(q*r)) ht,block_large hx]
  have ho := block_odd hx
  have he : Odd (x^2+x+1) := (ho.pow.add_odd ho).add_odd (by decide)
  have hk' := he.of_dvd_nat (show k ∣ x^2+x+1 by rw [hk]; exact dvd_mul_left _ _)
  rw [Nat.odd_iff] at hk'
  omega

theorem middle_injection (n : ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f (middle n) ∧
      ∀ q ∈ middle n, f q ∈ block n \ sources 3 n ∧ mediumRow n q (f q) := by
  have hh : ∀ q ∈ middle n, ∃ x, mediumRow n q x := fun _ h => (mem_filter.mp h).2
  choose! f hf using hh
  refine ⟨f,?_,fun q hq => ⟨mem_sdiff.mpr ⟨(hf q hq).1,
    medium_inactive (mem_filter.mp hq).1 (hf q hq)⟩,hf q hq⟩⟩
  intro q hq r hr he
  exact medium_unique (mem_filter.mp hq).1 (mem_filter.mp hr).1 (hf q hq)
    (by rw [he]; exact hf r hr)

theorem middle_count (hn : n.Perfect) :
    (middle n).card + (block n ∩ sources 3 n).card ≤ n.factorization 3 := by
  obtain ⟨f,hf,hm⟩ := middle_injection n
  have hc : (middle n).card ≤ (block n \ sources 3 n).card :=
    card_le_card_of_injOn f (fun q hq => (hm q hq).1) hf
  apply (Nat.add_le_add_right hc _).trans
  rw [card_sdiff_add_card_inter]
  apply le_trans _ (aligned_count hn Nat.prime_three (by decide))
  apply card_le_card
  intro x hx
  obtain ⟨h,ha,hm'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,hm',by rw [ha]⟩

theorem peak_cases (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    q = 13 ∨ shortInput n q ∨ q ∈ middle n ∨
      ∃ x ∈ feeds n q, x ∉ U ∧ x ∈ block n ∧ 6*q < x := by
  by_cases h13 : q = 13
  · exact Or.inl h13
  right
  obtain ⟨p,hp,e⟩ := peak_mark hs hq hm
  have hh := (hs q hq).1
  have hd := edge_row e
  have hp' : p ∈ block n := by
    rcases zone_class (in_zone hs hp) with rfl|h
    · exact (h13 (three_destination (in_zone hs hp) hh hd)).elim
    exact h
  obtain ⟨x,hx,hout,hfar⟩ := peak_outside ho hn hs hq hm
  by_cases hz : zone n x
  · right
    have hf := (mem_filter.mp hx).2
    have hx' : x ∈ block n := by
      rcases zone_class hz with rfl|h
      · exact (h13 (three_destination hz hh hf)).elim
      exact h
    have hne : p ≠ x := fun he => hout (he ▸ hp)
    rcases second_exact ho hp' hx' hh e.2.2.2.2.2 hne hd hf with eq|h
    · have := block_large hp'
      exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hh,p,e⟩,x,hx',(hfar hz).1,by omega,hf⟩)
    exact Or.inr ⟨x,hx,hout,hx',h⟩
  exact Or.inl (input_from_outside hn hx hz)

end
end UpwardOrder.Family385
end

-- === Section: UpShareBand ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def peak (n q : ℕ) := ∃ U, supported n U ∧ q ∈ U ∧ ∀ p ∈ U, p ≤ q
def giant (n Y k : ℕ) (Q : Finset ℕ) :=
  ∃ q ∈ Q, ∃ x ∈ block n, q ∣ row n x ∧ 2*q < x ∧ Y^k < x

variable {n q x Y k : ℕ} {Q : Finset ℕ}

theorem peak_block (h : peak n q) : q ∈ block n := by
  obtain ⟨U,hs,hq,hm⟩ := h
  obtain ⟨p,_,he⟩ := peak_mark hs hq hm
  obtain ⟨h,ha,_⟩ := hs q hq
  exact mem_filter.mpr ⟨h,ha,(edge_three he (Nat.prime_of_mem_primeFactors h) (by decide)).2.2⟩

theorem peak_parent (ho : Odd n) (hn : n.Perfect) (h : peak n q)
    (hne : ¬shortInput n q) : ∃ x ∈ block n, q ∣ row n x ∧ 2*q < x := by
  have hb := block_large (peak_block h)
  obtain ⟨U,hs,hq,hm⟩ := h
  obtain ⟨x,hx,_,hz,h2,_⟩ := (peak_alternative ho hn hs hq hm).resolve_left hne
  have hxb := (zone_class hz).resolve_left (by omega)
  exact ⟨x,hxb,(mem_filter.mp hx).2,h2⟩

theorem block_count (hn : n.Perfect) : (block n).card ≤ n.factorization 3 := by
  apply le_trans _ (aligned_count hn Nat.prime_three (by decide))
  apply card_le_card
  intro x hx
  obtain ⟨h,ha,hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,hm,by rw [ha]⟩

theorem common_cost (hx : x ∈ block n) (hy : 0 < Y) (hk : x ≤ Y^k)
    (hh : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ 2*q < x ∧ Y ≤ q) :
    Q.card < 2*k ∧ (x ∈ sources 3 n → Q.card < k) := by
  have hl := pow_card_le_prod Q (fun q => q) Y fun q hq => (hh q hq).2.2.2
  have hspec : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x := by
    intro q hq
    obtain ⟨h,hd,ht,_⟩ := hh q hq
    exact ⟨h,hd,by omega⟩
  have hv := (row_reserve hx hspec).1
  rw [square_row (mem_filter.mp hx).2.1] at hv
  have h3 := block_large hx
  constructor
  · by_contra! hc
    have hh' := (Nat.pow_le_pow_right hy hc).trans hl
    rw [Nat.mul_comm 2 k,pow_mul] at hh'
    have ht := (Nat.pow_le_pow_left hk 2).trans hh'
    nlinarith
  intro hu
  by_contra! hc
  have hge := hk.trans ((Nat.pow_le_pow_right hy hc).trans hl)
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp hu
  have hz' := e.2.2.2.2.2
  have hsub : insert z Q ⊆ (row n x).primeFactors := by
    apply insert_subset
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hz,edge_row e,
        (row_pos _ _).ne'⟩
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨block_prime (hh q hq).1,(hh q hq).2.1,(row_pos _ _).ne'⟩
  have hm := Nat.le_of_dvd (row_pos n x)
    ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  have hnz : z ∉ Q := fun h => hz'.asymm (hspec z h).2.2
  rw [prod_insert hnz,square_row (mem_filter.mp hx).2.1] at hm
  simp only [id_eq] at hm
  have ha := Nat.odd_iff.mp (block_odd hx)
  have hb := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hz).odd_of_ne_two (by omega))
  nlinarith [Nat.mul_le_mul (show x+2 ≤ z by omega) hge]

theorem band_bound (ho : Odd n) (hn : n.Perfect) (hy : 0 < Y)
    (hh : ∀ q ∈ Q, peak n q ∧ Y ≤ q ∧ q ≤ 2*Y ∧ ¬shortInput n q)
    (k : ℕ) :
    giant n Y k Q ∨
    ∃ X : Finset ℕ, X ⊆ block n ∧ Disjoint Q X ∧
      Q.card + X.card ≤ n.factorization 3 ∧ Q.card ≤ (2*k-1)*X.card := by
  by_cases hg : giant n Y k Q
  · exact Or.inl hg
  right
  choose! f hf hd ht using (fun q hq =>
    peak_parent ho hn (hh q hq).1 (hh q hq).2.2.2)
  let X := Q.image f
  have hX : X ⊆ block n := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact hf q hq
  have hQ : Q ⊆ block n := fun q hq => peak_block (hh q hq).1
  have hdis : Disjoint Q X := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
    have := (hh (f q) hx).2.2.1
    have := (hh q hq).2.1
    have := ht q hq
    omega
  refine ⟨X,hX,hdis,?_,?_⟩
  · rw [← card_union_of_disjoint hdis]
    exact (card_le_card (union_subset hQ hX)).trans (block_count hn)
  apply card_le_mul_card_image_of_maps_to (f := f) (fun q hq => mem_image_of_mem f hq)
  intro x hx
  have hk : x ≤ Y^k := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact le_of_not_gt fun h => hg ⟨q,hq,f q,hf q hq,hd q hq,ht q hq,h⟩
  apply Nat.le_pred_of_lt
  refine (common_cost (hX hx) hy hk ?_).1
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact ⟨hQ h,hd q h,ht q h,(hh q h).2.1⟩

end
end UpwardOrder.Family385
end

end GoldbachCircleToolkit.OddPerfectUpwardOrder
