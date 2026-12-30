import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat

/-!
# Modular Hyperbola Box Counting via Elementary Kloosterman Fourth Moments

SPDX-License-Identifier: Apache-2.0

Self-contained pure-Mathlib formalization (using Mathlib's `AddChar.IsPrimitive`,
`AddChar.sum_mulShift`, `AddChar.norm_apply`, `AddChar.map_neg_eq_conj`, and
`ZMod.stdAddChar` / `ZMod.isPrimitive_stdAddChar`) of:
1. Elementary fourth-moment bound for Kloosterman sums over finite fields (`kloosterman_four_le`).
2. Chinese-remainder multiplicativity and squarefree modular Kloosterman bound (`squarefree_modular`).
3. L1 and divisor-weighted discrete Fourier norm bounds for interval indicator waves (`prefix_nonzero`, `weighted_modes`).
4. Modular hyperbola rectangle counting with squarefree modulus (`rectangle_count`).
5. Divisibility-scaled modular hyperbola box counting (`scaled_box_estimate`, `sieve_box`).

Relation to `GoldbachCircleToolkit.KloostermanDispersionKit` on `main`:
`KloostermanDispersionKit` proves sharper Kloosterman bounds for `ZMod.stdAddChar`, including
`kloostermanSum_norm_pow_four_le_prime` (`‖S(m,n;p)‖⁴ ≤ 2p³` for `m, n ≠ 0`),
`kloostermanSum_norm_pow_four_le_squarefree` (`‖S(m,n;q)‖⁴ ≤ τ(q) q³` for `m, n` coprime to `q`),
`kloostermanSum_mul_of_coprime` (twisted multiplicativity), and the interval L1 bound
`q(1 + log q)` via `stdAddChar_Ico_norm_le` and `sum_q_div_two_min_le`.
By contrast, this module proves `kloosterman_four_le` over any finite field, `prefix_nonzero`
for any primitive additive character, and `modular_prime` / `squarefree_modular` for arbitrary
`r, t : ℕ` carrying `gcd(q, r)`; when `m` and `n` are coprime to `q`, the factor `3^ω(q) q³`
here is weaker than `main`'s `2^ω(q) q³ = τ(q) q³`.

All theorems depend solely on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Note: This module uses explicit `ZMod q` additive characters without requiring GRH or analytic continuation.
-/

namespace GoldbachCircleToolkit.ModularHyperbolaBox

open Finset
open scoped Classical ComplexConjugate

-- Section: ModularMoment

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def kloosterman (ψ : AddChar K ℂ) (r t : K) :=
  ∑ x : Kˣ, ψ (r * (x:K) + t * ((x⁻¹:Kˣ):K))

def sumCoords (x : Kˣ × Kˣ) := (x.1:K) + x.2
def invCoords (x : Kˣ × Kˣ) := ((x.1⁻¹:Kˣ):K) + ((x.2⁻¹:Kˣ):K)

noncomputable def repeats (x : Kˣ × Kˣ) :=
  univ.filter fun y : Kˣ × Kˣ => sumCoords x = sumCoords y ∧ invCoords x = invCoords y

omit [Fintype K] [DecidableEq K] in
private theorem prod_inv_sum (x : Kˣ × Kˣ) :
    (x.1:K) * x.2 * invCoords x = sumCoords x := by
  obtain ⟨x,y⟩ := x
  simp only [invCoords, sumCoords, Units.val_inv_eq_inv_val]
  have hx := x.ne_zero
  have hy := y.ne_zero
  field_simp
  ring

private theorem factor_unique (x y : Kˣ × Kˣ) (hs : sumCoords x ≠ 0)
    (h : y ∈ repeats x) : y = x ∨ y = x.swap := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
  have hz : invCoords x ≠ 0 := by
    intro hh
    apply hs
    rw [← prod_inv_sum,hh,mul_zero]
  have he : (x.1:K)*x.2 = (y.1:K)*y.2 := by
    apply mul_right_cancel₀ hz
    rw [prod_inv_sum,h₁,h₂,prod_inv_sum]
  unfold sumCoords at h₁
  have h0 : ((y.1:K)-x.1)*((y.1:K)-x.2) = 0 := by
    calc
      _ = (x.1:K)*x.2 - (y.1:K)*y.2 - (y.1:K)*((x.1:K)+x.2-((y.1:K)+y.2)) := by ring
      _ = 0 := by rw [h₁,he,sub_self,sub_self,mul_zero,sub_zero]
  rcases mul_eq_zero.mp h0 with h0|h0
  · have h' := sub_eq_zero.mp h0
    exact Or.inl (Prod.ext (Units.ext h') (Units.ext (by rw [h'] at h₁; exact (add_left_cancel h₁).symm)))
  · have h' := sub_eq_zero.mp h0
    refine Or.inr (Prod.ext (Units.ext h') (Units.ext ?_))
    rw [h',add_comm (x.1:K)] at h₁
    exact (add_left_cancel h₁).symm

theorem repeats_le (x : Kˣ × Kˣ) :
    (repeats x).card ≤ 2 + if sumCoords x = 0 then Fintype.card Kˣ else 0 := by
  split
  · have hi : Set.InjOn Prod.fst (repeats x : Set (Kˣ × Kˣ)) := by
      intro a ha b hb he
      have hh := ((mem_filter.mp ha).2.1).symm.trans (mem_filter.mp hb).2.1
      unfold sumCoords at hh
      change a.1=b.1 at he
      rw [he] at hh
      exact Prod.ext he (Units.ext (add_left_cancel hh))
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [← card_image_of_injOn hi]
    exact card_le_univ _
  · rename_i h
    have hsub : repeats x ⊆ {x,x.swap} := fun y hy =>
      mem_insert.mpr ((factor_unique x y h hy).imp_right mem_singleton.mpr)
    exact (card_le_card hsub).trans (by simpa using card_insert_le x ({x.swap} : Finset (Kˣ × Kˣ)))

theorem repeats_sum_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∑ x : Kˣ × Kˣ, (repeats x).card) ≤ 3 * (Fintype.card Kˣ)^2 := by
  have hz : (univ.filter fun x : Kˣ × Kˣ => sumCoords x = 0).card ≤ Fintype.card Kˣ := by
    have hi : Set.InjOn Prod.fst (↑(univ.filter fun x : Kˣ × Kˣ => sumCoords x = 0) :
        Set (Kˣ × Kˣ)) := by
      intro a ha b hb he
      have hh := ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
      unfold sumCoords at hh
      change a.1=b.1 at he
      rw [he] at hh
      exact Prod.ext he (Units.ext (add_left_cancel hh))
    rw [← card_image_of_injOn hi]
    exact card_le_univ _
  refine (sum_le_sum (fun x _ => repeats_le x)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,Fintype.card_prod]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _).trans_eq (by ring)

theorem kloosterman_sq (ψ : AddChar K ℂ) (r t : K) :
    (kloosterman ψ r t)^2 =
      ∑ x : Kˣ × Kˣ, ψ (r * sumCoords x + t * invCoords x) := by
  rw [sq,kloosterman,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← ψ.map_add_eq_mul]
  unfold sumCoords invCoords
  congr 1
  ring

private theorem norm_fourth (ψ : AddChar K ℂ) (r t : K) :
    ((‖kloosterman ψ r t‖^4 : ℝ):ℂ) =
    ∑ x : Kˣ × Kˣ, ∑ y : Kˣ × Kˣ,
      ψ (r * (sumCoords x - sumCoords y) + t * (invCoords x - invCoords y)) := by
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,← norm_pow,Complex.ofReal_pow,← Complex.mul_conj',
    kloosterman_sq,map_sum,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_neg_eq_conj,← ψ.map_add_eq_mul]
  congr 1
  ring

theorem fourth_moment (ψ : AddChar K ℂ) (hp : AddChar.IsPrimitive ψ) :
    (∑ r : K, ∑ t : K, ‖kloosterman ψ r t‖^4) =
      (Fintype.card K:ℝ)^2 * (∑ x : Kˣ × Kˣ, ((repeats x).card:ℝ)) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    norm_fourth ψ _ _]
  conv_lhs =>
    enter [2,r]
    rw [sum_comm]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    enter [2,r]
    rw [sum_comm]
  rw [sum_comm,repeats,← sum_boole,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [ψ.map_add_eq_mul,← mul_sum,AddChar.sum_mulShift _ hp,← sum_mul,
    sub_eq_zero]
  by_cases h : sumCoords x = sumCoords y <;>
    by_cases h' : invCoords x = invCoords y <;> simp [h,h',sq]

theorem frequency_scale (ψ : AddChar K ℂ) (r t : K) (a : Kˣ) :
    kloosterman ψ (r*a) (t*((a⁻¹:Kˣ):K)) = kloosterman ψ r t := by
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => ?_
  change ψ _ = ψ (r * ((a*x:Kˣ):K) + t * (((a*x)⁻¹:Kˣ):K))
  simp only [Units.val_mul,mul_inv_rev]
  congr 1
  ring

omit [Fintype K] [DecidableEq K] in
theorem frequency_injective (r t : K) (h : r ≠ 0 ∨ t ≠ 0) :
    Function.Injective (fun a : Kˣ => (r*(a:K),t*((a⁻¹:Kˣ):K))) := by
  intro x y he
  rcases h with hr|ht
  · exact Units.ext (mul_left_cancel₀ hr (congrArg Prod.fst he))
  · apply inv_injective
    exact Units.ext (mul_left_cancel₀ ht (congrArg Prod.snd he))

theorem kloosterman_four_le (ψ : AddChar K ℂ) (hp : AddChar.IsPrimitive ψ)
    (r t : K) (h : r ≠ 0 ∨ t ≠ 0) :
    ‖kloosterman ψ r t‖^4 ≤ 3 * (Fintype.card K:ℝ)^2 * Fintype.card Kˣ := by
  let f : Kˣ → K × K := fun a => (r*(a:K),t*((a⁻¹:Kˣ):K))
  let G (z : K × K) := ‖kloosterman ψ z.1 z.2‖^4
  have hx : (∑ a : Kˣ, G (f a)) ≤ ∑ z : K × K, G z := by
    rw [← sum_image ((frequency_injective r t h).injOn (s:=↑(univ : Finset Kˣ)))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold G;positivity)
  simp only [G,f,frequency_scale,sum_const,card_univ,nsmul_eq_mul,Fintype.sum_prod_type] at hx
  rw [fourth_moment ψ hp] at hx
  have hy : (∑ x : Kˣ × Kˣ, ((repeats x).card:ℝ)) ≤ 3*(Fintype.card Kˣ:ℝ)^2 := by
    exact_mod_cast repeats_sum_le K
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=Kˣ)) : 0 < (Fintype.card Kˣ:ℝ))
  exact (hx.trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))).trans_eq (by ring)

-- Section: ModularCRT

noncomputable def modularSum (q : ℕ) [NeZero q] (ψ : AddChar (ZMod q) ℂ) (r t : ℕ) :=
  ∑ x : (ZMod q)ˣ, ψ (r * (x:ZMod q) + t * ((x⁻¹:(ZMod q)ˣ):ZMod q))

theorem modular_symm (q : ℕ) [NeZero q] (ψ : AddChar (ZMod q) ℂ) (r t : ℕ) :
    modularSum q ψ r t = modularSum q ψ t r := by
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x => ?_
  simp only [Equiv.inv_apply,inv_inv,add_comm]

theorem modular_product (a b : ℕ) [NeZero a] [NeZero b] (hc : a.Coprime b)
    (ψ : AddChar (ZMod (a*b)) ℂ) (hp : AddChar.IsPrimitive ψ) :
    ∃ (φ : AddChar (ZMod a) ℂ) (χ : AddChar (ZMod b) ℂ),
      AddChar.IsPrimitive φ ∧ AddChar.IsPrimitive χ ∧
      ∀ r t, modularSum (a*b) ψ r t = modularSum a φ r t * modularSum b χ r t := by
  let E := ZMod.chineseRemainder hc
  let φ : AddChar (ZMod a) ℂ := {
    toFun := fun x => ψ (E.symm (x,0))
    map_zero_eq_one' := by rw [show ((0:ZMod a),(0:ZMod b)) = 0 by rfl,map_zero,ψ.map_zero_eq_one]
    map_add_eq_mul' := by
      intro x y
      rw [show (x+y,(0:ZMod b)) = (x,0)+(y,0) by simp,map_add,ψ.map_add_eq_mul] }
  let χ : AddChar (ZMod b) ℂ := {
    toFun := fun y => ψ (E.symm (0,y))
    map_zero_eq_one' := by rw [show ((0:ZMod a),(0:ZMod b)) = 0 by rfl,map_zero,ψ.map_zero_eq_one]
    map_add_eq_mul' := by
      intro x y
      rw [show ((0:ZMod a),x+y) = (0,x)+(0,y) by simp,map_add,ψ.map_add_eq_mul] }
  have hz (v : ZMod a × ZMod b) (h : ψ (E.symm v) = 1) : v = 0 := by
    apply E.symm.injective
    rw [map_zero]
    exact (hp.zmod_char_eq_one_iff (a*b) _).mp h
  refine ⟨φ,χ,AddChar.zmod_char_primitive_of_eq_one_only_at_zero a φ
    (fun x h => congrArg Prod.fst (hz (x,0) h)),
    AddChar.zmod_char_primitive_of_eq_one_only_at_zero b χ
    (fun y h => congrArg Prod.snd (hz (0,y) h)),?_⟩
  have hsplit (x : ZMod (a*b)) : ψ x = φ (E x).1 * χ (E x).2 := by
    change ψ x = ψ (E.symm ((E x).1,0))*ψ (E.symm (0,(E x).2))
    rw [← ψ.map_add_eq_mul,← map_add,show ((E x).1,(0:ZMod b))+(0,(E x).2)=E x by simp,
      E.symm_apply_apply]
  let F : (ZMod (a*b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv E.toMulEquiv).trans MulEquiv.prodUnits
  intro r t
  rw [modularSum,modularSum,modularSum,sum_mul_sum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv F.toEquiv _ _ fun x => ?_
  rw [hsplit,map_add,map_mul,map_mul,map_natCast,map_natCast]
  rfl

theorem modular_prime (p : ℕ) [NeZero p] (hp : Nat.Prime p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : AddChar.IsPrimitive ψ) (r t : ℕ) :
    ‖modularSum p ψ r t‖^4 ≤ 3 * (p:ℝ)^3 * Nat.gcd p r := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ r
  · have h1 : ‖modularSum p ψ r t‖ ≤ (p:ℝ) := by
      refine (norm_sum_le ..).trans ?_

      have hn (x : ZMod p) : ‖ψ x‖ = 1 :=
        AddChar.norm_apply ψ x
      simp only [hn,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq (ZMod.card p))
    rw [Nat.gcd_eq_left h]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
    nlinarith only [show 0 ≤ (p:ℝ)^4 by positivity]

  have h' : (r:ZMod p) ≠ 0 := fun h' => h ((ZMod.natCast_eq_zero_iff _ _).mp h')
  have H := kloosterman_four_le ψ hψ (r:ZMod p) (t:ZMod p) (Or.inl h')
  have hcard : Fintype.card (ZMod p)ˣ ≤ p :=
    (Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq (ZMod.card p)
  rw [ZMod.card] at H
  refine H.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans ?_)
  have hpos := Nat.one_le_iff_ne_zero.mpr (Nat.gcd_pos_of_pos_left r hp.pos).ne'
  rw [mul_assoc,← pow_succ]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hpos)

theorem squarefree_modular (r t : ℕ) (q : ℕ) : ∀ [NeZero q], Squarefree q →
    ∀ ψ : AddChar (ZMod q) ℂ, AddChar.IsPrimitive ψ →
    ‖modularSum q ψ r t‖^4 ≤
      3^q.primeFactors.card * (q:ℝ)^3 * Nat.gcd q r := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hz hq ψ hψ
    by_cases hq' : q = 1
    · subst q
      have h : ‖modularSum 1 ψ r t‖ ≤ 1 := by
        unfold modularSum
        simp [Subsingleton.elim (α:=ZMod 1) _ 0]
      simpa using pow_le_pow_left₀ (norm_nonneg _) h 4
    let p := q.minFac
    let b := q/p
    have hp : p.Prime := Nat.minFac_prime hq'
    have hpb : p*b=q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hn := Nat.pos_of_ne_zero hq.ne_zero
    have hb : 0 < b := Nat.pos_of_mul_pos_left (hpb.symm ▸ hn : 0 < p*b)
    have hlt : b < q := Nat.div_lt_self hn hp.one_lt
    have hs : Squarefree (p*b) := hpb.symm ▸ hq
    obtain ⟨hc,_,hsb⟩ := Nat.squarefree_mul_iff.mp hs
    have he (r : ℕ) : Nat.gcd (p*b) r = Nat.gcd p r * Nat.gcd b r := by
      apply Nat.dvd_antisymm
      · by_cases hr : p ∣ r
        · obtain ⟨v,rfl⟩ := hr
          rw [Nat.gcd_mul_left,Nat.gcd_eq_left (dvd_mul_right ..)]
          exact Nat.mul_dvd_mul_left _ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))
        · rw [hp.coprime_iff_not_dvd.mpr hr |>.gcd_eq_one,one_mul]
          exact Nat.dvd_gcd ((hp.coprime_iff_not_dvd.mpr hr).symm.coprime_dvd_left
            (Nat.gcd_dvd_right _ _) |>.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _))
            (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          ((hc.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
            (Nat.gcd_dvd_left _ _) |>.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero b := ⟨hb.ne'⟩
    revert ψ
    suffices hu : ∀ [NeZero (p*b)], ∀ ψ : AddChar (ZMod (p*b)) ℂ, AddChar.IsPrimitive ψ →
        ‖modularSum (p*b) ψ r t‖^4 ≤
          3^(p*b).primeFactors.card * ((p*b:ℕ):ℝ)^3 * Nat.gcd (p*b) r by
      rw [hpb] at hu
      exact hu
    intro _ ψ hψ
    obtain ⟨φ,χ,hφ,hχ,hm⟩ := modular_product p b hc ψ hψ
    rw [hm,norm_mul,mul_pow,he,hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors,
      hp.primeFactors,card_singleton,pow_add,Nat.cast_mul,Nat.cast_mul]
    refine (mul_le_mul (modular_prime p hp φ hφ r t) (ih b hlt hsb χ hχ)
      (by positivity) (by positivity)).trans_eq ?_
    ring

-- Section: PrefixNorm

variable {q : ℕ} [NeZero q]

noncomputable def prefixWave (ψ : AddChar (ZMod q) ℂ) (m : ℕ) (r : ZMod q) :=
  ∑ j ∈ range m, ψ (r * j)

omit [NeZero q] in
theorem prefix_cat (ψ : AddChar (ZMod q) ℂ) (m n : ℕ) (r : ZMod q) :
    prefixWave ψ (m+n) r = prefixWave ψ m r + ψ (r*m) * prefixWave ψ n r := by
  simp only [prefixWave,sum_range_add,Nat.cast_add,mul_add,ψ.map_add_eq_mul,mul_sum]

theorem prefix_reduce (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m : ℕ) (r : ZMod q) (hr : r ≠ 0) : prefixWave ψ m r = prefixWave ψ (m % q) r := by
  have hne : ψ (r*↑(1:ℕ)) ≠ 1 := by
    rw [Nat.cast_one,mul_one]
    exact mt (hp.zmod_char_eq_one_iff q r).mp hr
  have hper : ((m % q:ℕ):ZMod q) = m := by
    simpa only [ZMod.val_natCast] using ZMod.natCast_zmod_val (m:ZMod q)
  have hsub (k : ℕ) : (ψ (r*↑(1:ℕ))-1) * prefixWave ψ k r = ψ (r*k) - 1 := by
    have h₁ := prefix_cat ψ 1 k r
    rw [add_comm, prefix_cat] at h₁
    have hone : prefixWave ψ 1 r = 1 := by simp [prefixWave]
    rw [hone] at h₁
    rw [sub_mul,one_mul,eq_sub_iff_add_eq]
    calc
      _ = 1 + ψ (r*↑(1:ℕ)) * prefixWave ψ k r - prefixWave ψ k r := by ring
      _ = _ := by rw [← h₁];ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [hsub,hsub,hper]

theorem prefix_parseval (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m : ℕ) (hm : m ≤ q) :
    (∑ r : ZMod q, ‖prefixWave ψ m r‖^2) = (m:ℝ)*q := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj',prefixWave,map_sum,sum_mul_sum,← AddChar.map_neg_eq_conj,
    ← ψ.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  rw [sum_comm]
  refine Eq.trans (b:=∑ _x ∈ range m,(q:ℂ)) ?_ (by simp)
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ hp,ZMod.card,sub_eq_zero]
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl]
  intro j hj hne
  have hh : (i:ZMod q) ≠ j := by
    intro h
    have heq := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] at heq
    exact hne heq.symm
  rw [ite_eq_right hh,Nat.cast_zero]

theorem prefix_step (ψ : AddChar (ZMod q) ℂ) (m b : ℕ) (r : ZMod q) :
    2 * (‖prefixWave ψ m r‖ * ‖prefixWave ψ b r‖) ≤
    ‖prefixWave ψ m r‖ * ‖prefixWave ψ (b+b) r‖ + 2 * ‖prefixWave ψ b r‖^2 := by
  let X := prefixWave ψ m r
  let Y := prefixWave ψ b r
  let T := prefixWave ψ (b+b) r
  let a := ψ (r*m)
  have ht : ((2:ℂ)*X)*Y = X*T + (1-a)*Y^2 := by
    have h := prefix_cat ψ m b r
    rw [add_comm,prefix_cat] at h
    change Y + _ * X = X + a * Y at h
    have h1 : T = Y + ψ (r*b)*Y := prefix_cat ψ b b r
    rw [h1]
    calc
      _ = X*(Y+ψ (r*b)*Y)+(1-a)*Y^2 + (X+a*Y-(Y+ψ (r*b)*X))*Y := by ring
      _ = _ := by rw [h,sub_self,zero_mul,add_zero]
  have h2 : ‖1-a‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one,show ‖a‖ = 1 from AddChar.norm_apply ..]
    norm_num
  have h3 := (congrArg norm ht).le.trans (norm_add_le ..)
  simp only [norm_mul,norm_pow,Complex.norm_ofNat] at h3
  rw [← mul_assoc]
  exact h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))

noncomputable def mixedNorm (ψ : AddChar (ZMod q) ℂ) (m b : ℕ) :=
  ∑ r : ZMod q, ‖prefixWave ψ m r‖ * ‖prefixWave ψ b r‖

theorem prefix_double (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m b : ℕ) (hb : b ≤ q) :
    2*mixedNorm ψ m b ≤ mixedNorm ψ m (b+b) + 2*((b:ℝ)*q) := by
  unfold mixedNorm
  rw [← prefix_parseval ψ hp b hb,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun r _ => prefix_step ψ m b r

theorem prefix_iteration (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m j : ℕ) (hj : 2^j ≤ q) :
    (2:ℝ)^j * (∑ r : ZMod q, ‖prefixWave ψ m r‖) ≤
      mixedNorm ψ m (2^j) + (j:ℝ)*q*2^j := by
  induction j with
  | zero => simp [mixedNorm,prefixWave]
  | succ j ih =>
    have hle := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)).trans hj
    have hd := prefix_double ψ hp m (2^j) hle
    rw [Nat.cast_pow,Nat.cast_ofNat] at hd
    rw [pow_succ (2:ℕ),mul_two,Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ)]
    linarith only [hd,ih hle]

theorem prefix_l1 (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m : ℕ) (hm : m ≤ q) :
    (∑ r : ZMod q, ‖prefixWave ψ m r‖) ≤ ((Nat.log 2 q:ℝ)+2)*q := by
  let j := Nat.log 2 q
  have hq := NeZero.ne q
  have hj : 2^j ≤ q := Nat.pow_log_le_self 2 hq
  have hq' : (q:ℝ) ≤ 2^j*2 := by
    exact_mod_cast (show q ≤ 2^j*2 from (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le)
  have hc : 2*mixedNorm ψ m (2^j) ≤ (m:ℝ)*q + (2^j:ℕ)*q := by
    rw [← prefix_parseval ψ hp m hm,← prefix_parseval ψ hp _ hj,mixedNorm,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    linarith only [sq_nonneg (‖prefixWave ψ m r‖ - ‖prefixWave ψ (2^j) r‖)]
  rw [Nat.cast_pow,Nat.cast_ofNat] at hc
  have hm' : (m:ℝ) ≤ q := by exact_mod_cast hm
  have hj' : (2:ℝ)^j ≤ q := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^j by positivity)
  refine (prefix_iteration ψ hp m j hj).trans ?_
  change _ ≤ (2:ℝ)^j * ((j+2:ℝ)*q)
  nlinarith only [hc,mul_le_mul_of_nonneg_right (hm'.trans hq') (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right (hj'.trans hq') (Nat.cast_nonneg (α:=ℝ) q)]

noncomputable def modes (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).erase 0

theorem prefix_nonzero (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ) (m : ℕ) :
    (∑ r ∈ modes q, ‖prefixWave ψ m r‖) ≤ ((Nat.log 2 q:ℝ)+2)*q := by
  refine le_trans ?_ (prefix_l1 ψ hp (m % q) (Nat.mod_lt m (NeZero.pos q)).le)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=modes q) (subset_univ _)
    (fun _ _ _ => norm_nonneg _))
  exact le_of_eq (sum_congr rfl fun r hr =>
    congrArg norm (prefix_reduce ψ hp m r (mem_erase.mp hr).1))

-- Section: WeightedModes

variable {q : ℕ} [NeZero q]

theorem lower_character (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (d k : ℕ) [NeZero k] (h : d*k=q) :
    ∃ χ : AddChar (ZMod k) ℂ, AddChar.IsPrimitive χ ∧ ∀ n : ℕ, χ n = ψ (d*(n:ZMod q)) := by
  have hmod (n : ℕ) : (d:ZMod q) * (n % k:ℕ) = d * (n:ZMod q) := by
    have hh := congrArg (fun a : ℕ => (d:ZMod q)*(a:ZMod q)) (Nat.mod_add_div n k)
    simp only [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,← Nat.cast_mul d k,h,ZMod.natCast_self,
      zero_mul,add_zero] at hh
    exact hh
  let χ : AddChar (ZMod k) ℂ := {
    toFun := fun x => ψ (d*(x.val:ZMod q))
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
      obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
      simp only [← Nat.cast_add,ZMod.val_natCast,hmod]
      rw [Nat.cast_add,mul_add,ψ.map_add_eq_mul] }
  have hχ (n : ℕ) : χ n = ψ (d*(n:ZMod q)) := by
    change ψ (d*(((n:ZMod k).val):ZMod q)) = _
    rw [ZMod.val_natCast,hmod]
  refine ⟨χ,AddChar.zmod_char_primitive_of_eq_one_only_at_zero k χ ?_,hχ⟩
  intro x hx
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [hχ] at hx
  have hz := (hp.zmod_char_eq_one_iff q _).mp hx
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,← h] at hz
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos q : 0<d*k)) hz

theorem divisor_modes (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (m d k : ℕ) [NeZero k] (h : d*k=q) :
    (∑ r ∈ modes q with d ∣ r.val, ‖prefixWave ψ m r‖) ≤ ((Nat.log 2 q:ℝ)+2)*k := by
  obtain ⟨χ,hχ,hval⟩ := lower_character ψ hp d k h
  let S := (modes q).filter (fun r => d ∣ r.val)
  let f (r : ZMod q) := ((r.val/d:ℕ):ZMod k)
  have hd : 0 < d := Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos q : 0<d*k)
  have hs (r : ZMod q) (hr : r ∈ S) : d*(f r).val = r.val := by
    have hl : r.val/d < k := (Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [mul_comm,h];exact r.val_lt)
    unfold f
    rw [ZMod.val_natCast_of_lt hl,Nat.mul_div_cancel' (mem_filter.mp hr).2]
  have hf : Set.InjOn f S := by
    intro r hr s hs' he
    apply ZMod.val_injective
    rw [← hs r hr,← hs s hs',he]
  have hmap (r : ZMod q) (hr : r ∈ S) : f r ∈ modes k := by
    refine mem_erase.mpr ⟨fun he => ?_,mem_univ _⟩
    have hr' := hs r hr
    rw [he,ZMod.val_zero,mul_zero] at hr'
    exact (mem_erase.mp (mem_filter.mp hr).1).1 ((ZMod.val_eq_zero _).mp hr'.symm)
  have hmatch (r : ZMod q) (hr : r ∈ S) : prefixWave ψ m r = prefixWave χ m (f r) := by
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← ZMod.natCast_zmod_val (f r),← Nat.cast_mul,hval,Nat.cast_mul,
      ← mul_assoc,← Nat.cast_mul,hs r hr,ZMod.natCast_zmod_val]
  have hsub : (∑ r ∈ S, ‖prefixWave ψ m r‖) ≤ ∑ s ∈ modes k, ‖prefixWave χ m s‖ :=
    sum_le_sum_of_injOn f hf (image_subset_iff.mpr hmap)
      (fun r hr => (congrArg norm (hmatch r hr)).le)
      (fun _ _ _ => norm_nonneg _)
  refine (hsub.trans (prefix_nonzero χ hχ m)).trans ?_
  have hkq : k ≤ q := (Nat.le_mul_of_pos_left k hd).trans_eq h
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (Nat.log_mono_right hkq)) le_rfl) (Nat.cast_nonneg _)

noncomputable def modeWeight (q : ℕ) := (q.divisors.card:ℝ)*((Nat.log 2 q:ℝ)+2)

theorem weighted_modes (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ) (m : ℕ) :
    (∑ r ∈ modes q, (Nat.gcd q r.val:ℝ) * ‖prefixWave ψ m r‖) ≤ modeWeight q * q := by
  let C := (Nat.log 2 q:ℝ)+2
  let F (d : ℕ) (r : ZMod q) := if d ∣ r.val then (d:ℝ) * ‖prefixWave ψ m r‖ else 0
  calc
    _ ≤ ∑ r ∈ modes q, ∑ d ∈ q.divisors, F d r := by
      refine sum_le_sum fun r _ => ?_
      have hv : Nat.gcd q r.val ∈ q.divisors := Nat.mem_divisors.mpr
        ⟨Nat.gcd_dvd_left ..,NeZero.ne _⟩
      refine le_trans ?_ (single_le_sum (f:=fun d => F d r)
        (fun i _ => by unfold F;split <;> positivity) hv)
      unfold F
      rw [ite_eq_left (Nat.gcd_dvd_right ..)]
    _ ≤ ∑ _d ∈ q.divisors, C*q := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
      have : NeZero k := ⟨fun h => (NeZero.ne q) (by rw [hk,h,mul_zero])⟩
      unfold F
      rw [← sum_filter,← mul_sum]
      refine (mul_le_mul_of_nonneg_left (divisor_modes ψ hp m d k hk.symm)
        (Nat.cast_nonneg _)).trans_eq ?_
      change (d:ℝ) * (C*k) = C*q
      rw [mul_left_comm,← Nat.cast_mul,hk.symm]
    _ = _ := by rw [sum_const,nsmul_eq_mul,modeWeight,mul_assoc]

-- Section: BoxFourier

variable {q : ℕ} [NeZero q]

def rectCount (h : (ZMod q)ˣ) (a b m n : ℕ) :=
  ((range m ×ˢ range n).filter fun i => ((a+i.1:ℕ):ZMod q)*((b+i.2:ℕ):ZMod q) = h).card

noncomputable def visits (a m : ℕ) (x : ZMod q) : ℂ :=
  ∑ i ∈ range m, if x = ((a+i:ℕ):ZMod q) then 1 else 0

noncomputable def coeff (ψ : AddChar (ZMod q) ℂ) (a m : ℕ) (r : ZMod q) :=
  conj (ψ (r*a) * prefixWave ψ m r)

noncomputable def hyperSum (ψ : AddChar (ZMod q) ℂ) (h : (ZMod q)ˣ) (r t : ZMod q) :=
  ∑ x : (ZMod q)ˣ, ψ (r*(x:ZMod q)+t*((h*x⁻¹:(ZMod q)ˣ):ZMod q))

theorem hyper_symm (ψ : AddChar (ZMod q) ℂ) (h : (ZMod q)ˣ) (r t : ZMod q) :
    hyperSum ψ h r t = hyperSum ψ h t r := by
  let F : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.inv _).trans (Equiv.mulLeft h)
  refine Fintype.sum_equiv F _ _ fun x => ?_
  have h0 : h*(h*x⁻¹)⁻¹ = x := by rw [mul_inv_rev,inv_inv,mul_left_comm,mul_inv_cancel,mul_one]
  change _ = ψ (t*((h*x⁻¹:(ZMod q)ˣ):ZMod q)+r*((h*(h*x⁻¹)⁻¹:(ZMod q)ˣ):ZMod q))
  rw [h0,add_comm]

theorem hyper_eq (ψ : AddChar (ZMod q) ℂ) (h : (ZMod q)ˣ) (r t : ZMod q) :
    hyperSum ψ h r t = modularSum q ψ r.val (t*(h:ZMod q)).val := by
  simp only [hyperSum,modularSum,ZMod.natCast_zmod_val,Units.val_mul,mul_assoc]

theorem norm_coeff (ψ : AddChar (ZMod q) ℂ) (a m : ℕ) (r : ZMod q) :
    ‖coeff ψ a m r‖ = ‖prefixWave ψ m r‖ := by
  rw [coeff,RCLike.norm_conj,norm_mul,AddChar.norm_apply,one_mul]

theorem invert_visits (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (a m : ℕ) (x : ZMod q) :
    (q:ℂ) * visits a m x = ∑ r : ZMod q, coeff ψ a m r * ψ (r*x) := by
  simp only [visits,coeff,prefixWave,mul_sum,map_sum,sum_mul,
    ← AddChar.map_neg_eq_conj,← ψ.map_add_eq_mul]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ => ?_
  have h (r : ZMod q) : -(r*a+r*j)+r*x = r*(x-(a+j)) := by ring
  simp only [h,AddChar.sum_mulShift _ hp,ZMod.card,sub_eq_zero,Nat.cast_add]
  split <;> simp

theorem unit_match (h : (ZMod q)ˣ) (x y : ZMod q) :
    (∑ z : (ZMod q)ˣ, (if (z:ZMod q) = x then (1:ℂ) else 0) *
      (if ((h*z⁻¹:(ZMod q)ˣ):ZMod q) = y then 1 else 0)) =
    if x*y=(h:ZMod q) then 1 else 0 := by
  have he (z : (ZMod q)ˣ) : ((h*z⁻¹:(ZMod q)ˣ):ZMod q) = y ↔ (z:ZMod q)*y = h := by
    constructor
    · rintro rfl
      rw [← Units.val_mul,mul_left_comm,mul_inv_cancel,mul_one]
    · intro h'
      rw [Units.val_mul,← h',mul_comm (z:ZMod q),mul_assoc,← Units.val_mul,mul_inv_cancel,
        Units.val_one,mul_one]
  by_cases h1 : x*y = (h:ZMod q)
  · rw [ite_eq_left h1]
    have hu : IsUnit x := isUnit_of_mul_isUnit_left (y:=y) (by rw [h1];exact h.isUnit)
    obtain ⟨z,rfl⟩ := hu
    rw [sum_eq_single z,ite_eq_left rfl,ite_eq_left ((he _).mpr h1),one_mul]
    · intro w _ hne
      rw [ite_eq_right (fun e => hne (Units.ext e)),zero_mul]
    · simp
  rw [ite_eq_right h1]
  refine sum_eq_zero fun z _ => ?_
  split
  · rename_i h'
    rw [ite_eq_right (mt (he z).mp (h'.symm ▸ h1)),mul_zero]
  rw [zero_mul]

theorem rect_visits (h : (ZMod q)ˣ) (a b m n : ℕ) :
    (rectCount h a b m n : ℂ) =
      ∑ z : (ZMod q)ˣ, visits a m (z:ZMod q) * visits b n ((h*z⁻¹:(ZMod q)ˣ):ZMod q) := by
  rw [rectCount,← sum_boole,sum_product]
  simp only [visits,sum_mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun j _ => (unit_match _ _ _).symm

noncomputable def rectTerm (ψ : AddChar (ZMod q) ℂ) (h : (ZMod q)ˣ)
    (a b m n : ℕ) (r t : ZMod q) :=
  coeff ψ a m r * coeff ψ b n t * hyperSum ψ h r t

theorem rect_fourier (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (h : (ZMod q)ˣ) (a b m n : ℕ) :
    (q:ℂ)^2 * rectCount h a b m n =
      ∑ r : ZMod q, ∑ t : ZMod q, rectTerm ψ h a b m n r t := by
  rw [rect_visits,mul_sum]
  simp only [rectTerm,hyperSum,mul_sum]
  conv_rhs =>
    enter [2,r]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sq,mul_mul_mul_comm,invert_visits ψ hp,invert_visits ψ hp,sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  rw [ψ.map_add_eq_mul]
  ring

theorem rect_zero (ψ : AddChar (ZMod q) ℂ) (h : (ZMod q)ˣ) (a b m n : ℕ) :
    rectTerm ψ h a b m n 0 0 = (m:ℂ)*n*Fintype.card (ZMod q)ˣ := by
  simp [rectTerm,coeff,prefixWave,hyperSum]

-- Section: BoxEstimate

variable {q : ℕ} [NeZero q]

noncomputable def hyperFactor (q : ℕ) :=
  Real.sqrt (Real.sqrt (3^q.primeFactors.card * (q:ℝ)^3))

theorem hyper_bound (hq : Squarefree q) (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (h : (ZMod q)ˣ) (r t : ZMod q) :
    ‖hyperSum ψ h r t‖ ≤ hyperFactor q * Nat.gcd q r.val := by
  let B := 3^q.primeFactors.card * (q:ℝ)^3
  have hb : 0 ≤ B := by unfold B;positivity
  have hc : hyperFactor q ^ 4 = B := by
    change Real.sqrt (Real.sqrt B) ^ 4 = B
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hb]
  have hu : 1 ≤ (Nat.gcd q r.val:ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r.val (NeZero.pos q)
  rw [hyper_eq]
  by_contra! h'
  have ht := pow_lt_pow_left₀ h' (by unfold hyperFactor;positivity) (by decide : 4 ≠ 0)
  rw [mul_pow,hc] at ht
  refine ht.not_ge ((squarefree_modular _ _ q hq ψ hp).trans ?_)
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hu (by decide : 4 ≠ 0)) hb

theorem mode_decomp (f : ZMod q → ℂ) :
    ∑ r, f r = (∑ r ∈ modes q, f r) + f 0 :=
  (sum_erase_add _ _ (mem_univ _)).symm

theorem mode_total (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ) (n : ℕ) :
    (∑ t, ‖prefixWave ψ n t‖) ≤ ((Nat.log 2 q:ℝ)+2)*q+n := by
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod q))]
  have he : ‖prefixWave ψ n 0‖ = n := by simp [prefixWave]
  rw [he]
  exact add_le_add (prefix_nonzero ψ hp n) le_rfl

theorem rect_side_bound (hq : Squarefree q) (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (h : (ZMod q)ˣ) (a b m n : ℕ) :
    ‖∑ r ∈ modes q, ∑ t, rectTerm ψ h a b m n r t‖ ≤
      hyperFactor q * (modeWeight q * q) * (((Nat.log 2 q:ℝ)+2)*q+n) := by
  have hK : 0 ≤ hyperFactor q := by unfold hyperFactor;positivity
  let X (r : ZMod q) := (Nat.gcd q r.val:ℝ)*‖prefixWave ψ m r‖
  let Y (t : ZMod q) := ‖prefixWave ψ n t‖
  refine le_trans (b:=hyperFactor q * (∑ r ∈ modes q,X r) * ∑ t,Y t) ?_ ?_
  · rw [mul_sum (s:=modes q),sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun r _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun t _ => ?_)
    rw [rectTerm,norm_mul,norm_mul,norm_coeff,norm_coeff]
    refine (mul_le_mul_of_nonneg_left (hyper_bound hq ψ hp h r t) (by positivity)).trans_eq ?_
    unfold X Y
    ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left (weighted_modes ψ hp m) hK)
    (mode_total ψ hp n) (sum_nonneg fun t _ => norm_nonneg _)
    (by unfold modeWeight;positivity)

theorem rect_axis_bound (hq : Squarefree q) (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (h : (ZMod q)ˣ) (a b m n : ℕ) :
    ‖∑ t ∈ modes q, rectTerm ψ h a b m n 0 t‖ ≤
      (m:ℝ) * hyperFactor q * (modeWeight q * q) := by
  have hK : 0 ≤ hyperFactor q := by unfold hyperFactor;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_modes ψ hp n)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hK))
  rw [mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun t _ => ?_)
  rw [rectTerm,norm_mul,norm_mul,norm_coeff,norm_coeff,hyper_symm ψ h 0 t,
    show ‖prefixWave ψ m 0‖ = m by simp [prefixWave]]
  exact (mul_le_mul_of_nonneg_left (hyper_bound hq ψ hp h t 0) (by positivity)).trans_eq (by ring)

theorem modular_rectangle (hq : Squarefree q) (ψ : AddChar (ZMod q) ℂ) (hp : AddChar.IsPrimitive ψ)
    (h : (ZMod q)ˣ) (a b m n : ℕ) :
    |(rectCount h a b m n:ℝ) - (m:ℝ)*n*q.totient/(q:ℝ)^2| ≤
      hyperFactor q * modeWeight q * ((Nat.log 2 q:ℝ)+2 + ((m:ℝ)+n)/q) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  let R := rectTerm ψ h a b m n
  have he : (q:ℂ)^2 * rectCount h a b m n - (m:ℂ)*n*q.totient =
      (∑ r ∈ modes q, ∑ t, R r t) + ∑ t ∈ modes q,R 0 t := by
    rw [rect_fourier ψ hp,mode_decomp,mode_decomp (R 0)]
    unfold R
    rw [rect_zero,ZMod.card_units_eq_totient,← add_assoc,add_sub_cancel_right]
  have ht := (congrArg norm he).le.trans ((norm_add_le ..).trans
    (add_le_add (rect_side_bound hq ψ hp h a b m n) (rect_axis_bound hq ψ hp h a b m n)))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq')
  rw [← abs_of_nonneg (sq_nonneg (q:ℝ)),← abs_mul,abs_of_nonneg (sq_nonneg (q:ℝ)),mul_sub,
    mul_div_cancel₀ _ (sq_pos_of_pos hq').ne',
    ← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  refine ht.trans_eq ?_
  field_simp
  ring

theorem rectangle_count (hq : Squarefree q)
    (h : (ZMod q)ˣ) (a b m n : ℕ) :
    |(rectCount h a b m n:ℝ) - (m:ℝ)*n*q.totient/(q:ℝ)^2| ≤
      hyperFactor q * modeWeight q * ((Nat.log 2 q:ℝ)+2 + ((m:ℝ)+n)/q) :=
  modular_rectangle hq ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q) h a b m n

-- Section: ScaledBox

variable {q : ℕ} [NeZero q]

def scaledCount (h : (ZMod q)ˣ) (A B C D u v : ℕ) :=
  ((Ioc A B ×ˢ Ioc C D).filter fun z =>
    u ∣ z.1 ∧ v ∣ z.2 ∧ (z.1:ZMod q)*z.2 = h).card

def compressed (A B u : ℕ) := B/u - A/u

private theorem inflate {A B u i : ℕ} (hu : 0 < u) (hi : i ∈ range (compressed A B u)) :
    u * (A/u+1+i) ∈ Ioc A B ∧ u * (A/u+1+i) / u - (A/u+1) = i := by
  have hi' := mem_range.mp hi
  unfold compressed at hi'
  rw [Nat.mul_div_cancel_left _ hu]
  refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,by omega⟩
  · rw [mul_comm,← Nat.div_lt_iff_lt_mul hu]
    omega
  · rw [mul_comm,← Nat.le_div_iff_mul_le hu]
    omega

private theorem compress {A B u x : ℕ} (hu : 0 < u) (hx : x ∈ Ioc A B) (hd : u ∣ x) :
    x/u - (A/u+1) ∈ range (compressed A B u) ∧ u*(A/u+1+(x/u - (A/u+1))) = x := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  have h₁ : A/u < x/u := (Nat.div_lt_iff_lt_mul hu).mpr
    (by rw [Nat.div_mul_cancel hd];exact hl)
  have h₂ : x/u ≤ B/u := Nat.div_le_div_right hr
  refine ⟨mem_range.mpr (by unfold compressed;omega),?_⟩
  rw [Nat.add_sub_of_le h₁,Nat.mul_div_cancel' hd]

omit [NeZero q] in
theorem scale_box (h : (ZMod q)ˣ) (A B C D u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hc : (u*v).Coprime q) :
    scaledCount h A B C D u v =
      rectCount ((ZMod.unitOfCoprime (u*v) hc)⁻¹ * h) (A/u+1) (C/v+1)
        (compressed A B u) (compressed C D v) := by
  let z := ZMod.unitOfCoprime (u*v) hc
  have eq (i j : ℕ) :
      ((u*i:ℕ):ZMod q) * ((v*j:ℕ):ZMod q) = h ↔
      (i:ZMod q) * j = ((z⁻¹*h:(ZMod q)ˣ):ZMod q) := by
    have he : ((u*i:ℕ):ZMod q) * ((v*j:ℕ):ZMod q) = (z:ZMod q) * ((i:ZMod q) * j) := by
      simp only [z,ZMod.coe_unitOfCoprime,Nat.cast_mul]
      ring
    rw [he]
    constructor
    · intro h'
      rw [Units.val_mul,← h',← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
    · intro h'
      rw [h',← Units.val_mul,← mul_assoc,mul_inv_cancel,one_mul]
  symm
  refine card_bij' (fun i _ => (u*(A/u+1+i.1),v*(C/v+1+i.2)))
    (fun x _ => (x.1/u-(A/u+1),x.2/v-(C/v+1))) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(inflate hu hl).1,(inflate hv hr).1⟩,
      dvd_mul_right ..,dvd_mul_right ..,(eq _ _).mpr (mem_filter.mp hi).2⟩
  · rintro ⟨x,y⟩ hi
    obtain ⟨hbox,hd,he,hxy⟩ := mem_filter.mp hi
    obtain ⟨hl,hr⟩ := mem_product.mp hbox
    obtain ⟨hx,hx'⟩ := compress hu hl hd
    obtain ⟨hy,hy'⟩ := compress hv hr he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,(eq _ _).mp ?_⟩
    rw [hx',hy']
    exact hxy
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hi).1
    exact Prod.ext (inflate hu hl).2 (inflate hv hr).2
  · intro i hi
    obtain ⟨hbox,hd,he,_⟩ := mem_filter.mp hi
    obtain ⟨hl,hr⟩ := mem_product.mp hbox
    exact Prod.ext (compress hu hl hd).2 (compress hv hr he).2

private theorem floor_err (n u : ℕ) (hu : 0 < u) :
    0 ≤ (n:ℝ)/u-(n/u:ℕ) ∧ (n:ℝ)/u-(n/u:ℕ) ≤ 1 := by
  have hup : (0:ℝ) < u := Nat.cast_pos.mpr hu
  rw [sub_nonneg,le_div_iff₀ hup,sub_le_iff_le_add,div_le_iff₀ hup]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n u
  have ht : (n:ℝ) < ((n/u:ℕ)+1:ℝ)*u := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (n/u))
  linarith

private theorem span_err (A B u : ℕ) (hab : A ≤ B) (hu : 0 < u) :
    |(compressed A B u:ℝ) - ((B:ℝ)-A)/u| ≤ 1 := by
  have h : A/u ≤ B/u := Nat.div_le_div_right hab
  rw [compressed,Nat.cast_sub h,sub_div,abs_le]
  constructor <;> linarith only [(floor_err A u hu).1,(floor_err A u hu).2,
    (floor_err B u hu).1,(floor_err B u hu).2]

private theorem area_err (A B C D u v : ℕ) (hab : A ≤ B) (hcd : C ≤ D) (hu : 0 < u) (hv : 0 < v) :
    |(compressed A B u:ℝ) * compressed C D v -
       ((B:ℝ)-A)*((D:ℝ)-C)/((u:ℝ)*v)| ≤ B+(D:ℝ) := by
  let m := (compressed A B u:ℝ)
  let n := (compressed C D v:ℝ)
  let X := ((B:ℝ)-A)/u
  let Y := ((D:ℝ)-C)/v
  have hx : |X| ≤ B := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _))]
    exact (div_le_self (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (by exact_mod_cast hu)).trans
      (sub_le_self _ (Nat.cast_nonneg _))
  have hn : |n| ≤ D := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  rw [← div_mul_div_comm]
  change |m*n-X*Y| ≤ _
  rw [show m*n-X*Y = X*(n-Y)+(m-X)*n by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (span_err C D v hcd hv)).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg _) (span_err A B u hab hu)).trans hn)

noncomputable def boxError (q B D : ℕ) :=
  hyperFactor q * modeWeight q * ((Nat.log 2 q:ℝ)+2 + ((B:ℝ)+D)/q) + ((B:ℝ)+D)/q

theorem scaled_box_estimate (hq : Squarefree q) (h : (ZMod q)ˣ)
    (A B C D u v : ℕ) (hab : A ≤ B) (hcd : C ≤ D) (hu : 0 < u) (hv : 0 < v)
    (hc : (u*v).Coprime q) :
    |(scaledCount h A B C D u v:ℝ) - ((B:ℝ)-A)*(D-C:ℝ)/((u:ℝ)*v)*q.totient/(q:ℝ)^2| ≤
      boxError q B D := by
  rw [scale_box h A B C D u v hu hv hc]
  refine (abs_sub_le _ ((compressed A B u:ℝ)*compressed C D v*q.totient/(q:ℝ)^2) _).trans ?_
  unfold boxError
  refine add_le_add ((rectangle_count hq _ _ _ _ _).trans ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (by unfold hyperFactor modeWeight;positivity)
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)))
        (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)))) (Nat.cast_nonneg _)
  · have ht : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos _)
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
      abs_of_nonneg (sq_nonneg (q:ℝ))]
    refine (div_le_div_of_nonneg_right (mul_le_mul (area_err A B C D u v hab hcd hu hv)
      (Nat.cast_le.mpr (Nat.totient_le q)) (Nat.cast_nonneg _) (by positivity))
      (sq_nonneg (q:ℝ))).trans_eq ?_
    field_simp

theorem sieve_box (a r : ℕ) [NeZero (a*r)] (hs : Squarefree (a*r))
    (h : (ZMod (a*r))ˣ) (C N u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hc : (u*v).Coprime (a*r)) :
    |(scaledCount h C (2*C) 0 (N/C) u v:ℝ) -
      (C:ℝ)*(N/C:ℕ) * ((a.totient:ℝ)/a^2) * ((r.totient:ℝ)/((r:ℝ)^2*u*v))|
    ≤ boxError (a*r) (2*C) (N/C) := by
  have hg := (Nat.squarefree_mul_iff.mp hs).1
  refine le_trans (le_of_eq ?_) (scaled_box_estimate hs h C (2*C) 0 (N/C) u v
    (by omega) (Nat.zero_le _) hu hv hc)
  rw [Nat.totient_mul hg,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_zero,sub_zero]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

end GoldbachCircleToolkit.ModularHyperbolaBox
