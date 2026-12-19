/-
Copyright (c) 2026 hongwei-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact gcd reduction for centered cyclic residue neighborhoods, followed by a
two-sided degree bound for weighted pair sums. The weights may have either sign.
The arguments use finite counting and Young's inequality only.
-/
import Mathlib

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.CyclicResiduePairEnergy

noncomputable def scaledHom (s m : ℕ) (hm : m ∣ s) : ZMod m →+ ZMod s :=
  ZMod.lift m ⟨(AddMonoidHom.mulLeft ((s/m : ℕ) : ZMod s)).comp (Int.castAddHom (ZMod s)), by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      Int.coe_castAddHom, Int.cast_natCast]
    rw [←Nat.cast_mul,Nat.div_mul_cancel hm,ZMod.natCast_self]⟩

theorem scaledHom_intCast (s m : ℕ) (hm : m ∣ s) (z : ℤ) :
    scaledHom s m hm (z : ZMod m) = ((s/m : ℕ) : ZMod s)*(z : ZMod s) := by
  exact ZMod.lift_coe _ _ z

theorem scaledHom_natCast (s m : ℕ) (hm : m ∣ s) (n : ℕ) :
    scaledHom s m hm (n : ZMod m) = ((s/m : ℕ) : ZMod s)*(n : ZMod s) := by
  simpa only [Int.cast_natCast] using scaledHom_intCast s m hm (n : ℤ)

theorem scaled_minAbs (g m : ℕ) (hg : 0 < g) (hm : 0 < m) (x : ZMod m) :
    (scaledHom (g*m) m (dvd_mul_left m g) x).valMinAbs.natAbs = g*x.valMinAbs.natAbs := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (g*m) := ⟨(Nat.mul_pos hg hm).ne'⟩
  have hdiv : g*m/m = g := Nat.mul_div_cancel g hm
  have hv : (scaledHom (g*m) m (dvd_mul_left m g) x).val = g*x.val := by
    conv_lhs => rw [←ZMod.natCast_zmod_val x,scaledHom_natCast]
    rw [hdiv,←Nat.cast_mul,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt hg)
  rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.valMinAbs_natAbs_eq_min,hv,←Nat.mul_sub_left_distrib]
  by_cases hh : x.val ≤ m-x.val
  · rw [min_eq_left hh,min_eq_left (Nat.mul_le_mul_left g hh)]
  · have hh' : m-x.val ≤ x.val := (not_le.mp hh).le
    rw [min_eq_right hh',min_eq_right (Nat.mul_le_mul_left g hh')]

noncomputable def band (m H : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter (fun i => i.valMinAbs.natAbs ≤ H)

theorem band_card (m H : ℕ) [NeZero m] : (band m H).card ≤ 2*H+1 := by
  have hc := card_le_card_of_injOn (s := band m H) (t := Icc (-(H : ℤ)) (H : ℤ))
    ZMod.valMinAbs
    (by
      intro i hi
      have h : i.valMinAbs.natAbs ≤ H := (mem_filter.mp hi).2
      apply mem_Icc.mpr
      omega)
    (fun _ _ _ _ h => ZMod.valMinAbs_inj.mp h)
  rw [Int.card_Icc] at hc
  omega

def closeResidue (m H q t : ℕ) : Prop :=
  ((t : ZMod m)-(q : ZMod m)).valMinAbs.natAbs ≤ H

theorem fiber_card (Q m H : ℕ) (hm : 0 < m) (ψ : ZMod m → ZMod m)
    (hψ : Function.Injective ψ) :
    ((Icc 1 Q).filter (fun (q : ℕ) => (ψ (q : ZMod m)).valMinAbs.natAbs ≤ H)).card ≤
      (Q/m+1)*(2*H+1) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply (card_le_card_of_injOn
    (s := (Icc 1 Q).filter (fun (q : ℕ) => (ψ (q : ZMod m)).valMinAbs.natAbs ≤ H))
    (t := range (Q/m+1) ×ˢ band m H)
    (fun (q : ℕ) => (q/m,ψ (q : ZMod m))) ?_ ?_).trans
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (band_card m H)
  · intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp hq).2)),mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  · intro q _ t _ he
    have hdiv : q/m = t/m := congrArg Prod.fst he
    have hz : (q : ZMod m) = (t : ZMod m) := hψ (congrArg Prod.snd he)
    have hmod : q % m = t % m := (ZMod.natCast_eq_natCast_iff' q t m).mp hz
    have hq' := Nat.mod_add_div q m
    have ht' := Nat.mod_add_div t m
    rw [hdiv,hmod] at hq'
    exact hq'.symm.trans ht'

theorem degree_pair_abs (Q : ℕ) (D : ℝ) (rel : ℕ → ℕ → Prop)
    (hl : ∀ q, (((Icc 1 Q).filter (rel q)).card : ℝ) ≤ D)
    (hr : ∀ t, (((Icc 1 Q).filter (fun q => rel q t)).card : ℝ) ≤ D)
    (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), |f q| * |f t|) ≤
      D*∑ q ∈ Icc 1 Q, f q^2 := by
  have hleft : (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), f q^2) ≤
      D*∑ q ∈ Icc 1 Q, f q^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hl q) (sq_nonneg _)
  have hright : (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), f t^2) ≤
      D*∑ q ∈ Icc 1 Q, f q^2 := by
    simp only [sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro t _
    calc
      _ = (((Icc 1 Q).filter (fun q => rel q t)).card : ℝ)*f t^2 := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr t) (sq_nonneg _)
  have hy : 2*(∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), |f q| * |f t|) ≤
      (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), f q^2)+
      (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), f t^2) := by
    calc
      _ = ∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), 2*(|f q| * |f t|) := by
        simp only [mul_sum]
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (rel q), (f q^2+f t^2) :=
        sum_le_sum (fun q _ => sum_le_sum (fun t _ => by
          nlinarith only [sq_nonneg (|f q|-|f t|),sq_abs (f q),sq_abs (f t)]))
      _ = _ := by simp only [sum_add_distrib]
  linarith only [hleft,hright,hy]

theorem unit_pair_abs (Q m H c : ℕ) (hm : 0 < m) (hc : c.Coprime m) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (fun t => closeResidue m H (c*q) (c*t)), |f q| * |f t|) ≤
      (((Q/m+1)*(2*H+1) : ℕ) : ℝ)*∑ q ∈ Icc 1 Q, f q^2 := by
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  refine degree_pair_abs Q (((Q/m+1)*(2*H+1) : ℕ) : ℝ)
    (fun q t => closeResidue m H (c*q) (c*t)) ?_ ?_ f
  · intro q
    apply Nat.cast_le.mpr
    have he : (Icc 1 Q).filter (fun t => closeResidue m H (c*q) (c*t)) =
        (Icc 1 Q).filter (fun (t : ℕ) => ((c : ZMod m)*(t : ZMod m)-((c*q : ℕ) : ZMod m)).valMinAbs.natAbs ≤ H) := by
      ext t
      simp only [mem_filter,closeResidue,Nat.cast_mul]
    rw [he]
    exact fiber_card Q m H hm (fun x => (c : ZMod m)*x-((c*q : ℕ) : ZMod m)) (by
      intro x y hxy
      have heq := congrArg (fun z : ZMod m => z+((c*q : ℕ) : ZMod m)) hxy
      simp only [sub_add_cancel] at heq
      exact hu.mul_left_cancel heq)
  · intro t
    apply Nat.cast_le.mpr
    have he : (Icc 1 Q).filter (fun q => closeResidue m H (c*q) (c*t)) =
        (Icc 1 Q).filter (fun (q : ℕ) => (((c*t : ℕ) : ZMod m)-(c : ZMod m)*(q : ZMod m)).valMinAbs.natAbs ≤ H) := by
      ext q
      simp only [mem_filter,closeResidue,Nat.cast_mul]
    rw [he]
    exact fiber_card Q m H hm (fun x => ((c*t : ℕ) : ZMod m)-(c : ZMod m)*x) (by
      intro x y hxy
      have heq := congrArg (fun z : ZMod m => ((c*t : ℕ) : ZMod m)-z) hxy
      simp only [sub_sub_cancel] at heq
      exact hu.mul_left_cancel heq)

theorem gcd_close_iff (M H j q t : ℕ) (hM : 0 < M) :
    closeResidue M H (j*q) (j*t) ↔
      closeResidue (M/j.gcd M) (H/j.gcd M) ((j/j.gcd M)*q) ((j/j.gcd M)*t) := by
  let g := j.gcd M
  let m := M/g
  let c := j/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right j hM
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right j M)) hg
  have hM' : g*m = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right j M)
  have hj' : g*c = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left j M)
  have he : ((g*c*t : ℕ) : ZMod (g*m))-((g*c*q : ℕ) : ZMod (g*m)) =
      scaledHom (g*m) m (dvd_mul_left m g)
        (((c*t : ℕ) : ZMod m)-((c*q : ℕ) : ZMod m)) := by
    rw [map_sub,scaledHom_natCast,scaledHom_natCast,Nat.mul_div_cancel g hm]
    push_cast
    ring
  change closeResidue M H (j*q) (j*t) ↔ closeResidue m (H/g) (c*q) (c*t)
  rw [←hM',←hj']
  unfold closeResidue
  rw [he,scaled_minAbs g m hg hm]
  simpa only [Nat.mul_comm] using
    (Nat.le_div_iff_mul_le hg :
      (((c*t : ℕ) : ZMod m)-((c*q : ℕ) : ZMod m)).valMinAbs.natAbs ≤ H/g ↔
        (((c*t : ℕ) : ZMod m)-((c*q : ℕ) : ZMod m)).valMinAbs.natAbs*g ≤ H).symm

theorem gcd_pair_abs (Q M H j : ℕ) (hM : 0 < M) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter (fun t => closeResidue M H (j*q) (j*t)), |f q| * |f t|) ≤
      (((Q/(M/j.gcd M)+1)*(2*(H/j.gcd M)+1) : ℕ) : ℝ)*∑ q ∈ Icc 1 Q, f q^2 := by
  have hg : 0 < j.gcd M := Nat.gcd_pos_of_pos_right j hM
  have hm : 0 < M/j.gcd M := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right j M)) hg
  simp_rw [gcd_close_iff M H j _ _ hM]
  exact unit_pair_abs Q (M/j.gcd M) (H/j.gcd M) (j/j.gcd M) hm
    (Nat.coprime_div_gcd_div_gcd hg) f

theorem masked_gcd_pair_abs (Q M H j : ℕ) (hM : 0 < M)
    (keep : ℕ → ℕ → Prop) (f : ℕ → ℝ) :
    |∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter
        (fun t => keep q t ∧ closeResidue M H (j*q) (j*t)), f q*f t| ≤
      (((Q/(M/j.gcd M)+1)*(2*(H/j.gcd M)+1) : ℕ) : ℝ)*∑ q ∈ Icc 1 Q, f q^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter
        (fun t => closeResidue M H (j*q) (j*t)), |f q| * |f t| := by
      apply sum_le_sum
      intro q _
      apply (abs_sum_le_sum_abs _ _).trans
      simp only [abs_mul]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.2⟩
      · intros
        positivity
    _ ≤ _ := gcd_pair_abs Q M H j hM f

end GoldbachCircleToolkit.CyclicResiduePairEnergy
