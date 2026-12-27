/- Copyright (c) 2026 hongwei-2026. Released under Apache-2.0. -/
import Mathlib

/-!
# Directed weighted Schur bounds

A finite relation can have very different row and column degrees. This module
keeps their bounds separate in a weighted Young inequality before passing to
the union with the transpose. If the degrees are bounded by K*C*e(i) and
K*e(j), respectively, the symmetric mass is at most
2*K*sqrt(C) times the e-weighted square energy.

The coefficient and relation are arbitrary; they need not separate into
independent parameters. The degree estimates are explicit hypotheses and
must be established for each application. Only Mathlib is imported.
-/
open Finset
open scoped Classical

namespace GoldbachCircleToolkit.DirectedWeightedSchur

noncomputable def mass {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (F i), |f i*f j|

theorem weighted_young_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f e : ι → ℝ) (A B t : ℝ)
    (hrow : ∀ i ∈ S, ((S.filter (F i)).card : ℝ) ≤ A*e i)
    (hcol : ∀ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ) ≤ B*e j) :
    2*t*mass S F f ≤ (A+t^2*B)*(∑ i ∈ S, e i*(f i)^2) := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S.filter (F i), (t*f j)^2) =
      ∑ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ)*(t*f j)^2 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _hj
    calc
      _ = ∑ _i ∈ S.filter (fun i => F i j), (t*f j)^2 := by rw [sum_filter]
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  have hy : (∑ i ∈ S, ∑ j ∈ S.filter (F i), 2*t*|f i*f j|) ≤
      ∑ i ∈ S, ∑ j ∈ S.filter (F i), ((f i)^2+(t*f j)^2) := by
    apply sum_le_sum
    intro i _hi
    apply sum_le_sum
    intro j _hj
    rw [abs_mul]
    calc
      _ ≤ |f i|^2+(t*|f j|)^2 := by nlinarith only [sq_nonneg (|f i|-t*|f j|)]
      _ = _ := by rw [sq_abs,mul_pow,mul_pow,sq_abs]
  have hf : (∑ i ∈ S, ((S.filter (F i)).card : ℝ)*(f i)^2) ≤
      A*(∑ i ∈ S, e i*(f i)^2) := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => (mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)).trans_eq (by ring))
  have hg : (∑ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ)*(t*f j)^2) ≤
      t^2*B*(∑ j ∈ S, e j*(f j)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    exact (mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)).trans_eq (by ring)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S.filter (F i), 2*t*|f i*f j| := by simp only [mass,mul_sum]
    _ ≤ _ := hy
    _ = (∑ i ∈ S, ((S.filter (F i)).card : ℝ)*(f i)^2)+
        ∑ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ)*(t*f j)^2 := by
      simp_rw [sum_add_distrib]
      rw [hswap]
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ A*(∑ i ∈ S, e i*(f i)^2)+t^2*B*(∑ i ∈ S, e i*(f i)^2) := add_le_add hf hg
    _ = _ := by ring

theorem symmetrized_le_twice {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f : ι → ℝ) :
    mass S (fun i j => F i j ∨ F j i) f ≤ 2*mass S F f := by
  have hsplit : mass S (fun i j => F i j ∨ F j i) f ≤
      mass S F f+mass S (fun i j => F j i) f := by
    unfold mass
    simp_rw [sum_filter]
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _hi
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _hj
    by_cases hij : F i j <;> by_cases hji : F j i <;> simp [hij,hji]
    positivity
  have hswap : mass S (fun i j => F j i) f = mass S F f := by
    unfold mass
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _hi
    exact sum_congr rfl (fun j _hj => by rw [mul_comm (f j) (f i)])
  simpa only [hswap,←two_mul] using hsplit

theorem symmetrized_sqrt_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f e : ι → ℝ) (K C : ℝ) (hC : 0 < C)
    (hrow : ∀ i ∈ S, ((S.filter (F i)).card : ℝ) ≤ K*C*e i)
    (hcol : ∀ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ) ≤ K*e j) :
    mass S (fun i j => F i j ∨ F j i) f ≤
      2*K*Real.sqrt C*(∑ i ∈ S, e i*(f i)^2) := by
  have ht : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hs := Real.sq_sqrt hC.le
  have hy := weighted_young_le S F f e (K*C) K (Real.sqrt C) hrow hcol
  have hd : mass S F f ≤ K*Real.sqrt C*(∑ i ∈ S, e i*(f i)^2) := by
    have he : (K*C+(Real.sqrt C)^2*K)*(∑ i ∈ S, e i*(f i)^2) =
        (2*Real.sqrt C)*(K*Real.sqrt C*(∑ i ∈ S, e i*(f i)^2)) := by
      calc
        _ = (K*(Real.sqrt C)^2+(Real.sqrt C)^2*K)*(∑ i ∈ S, e i*(f i)^2) := by rw [hs]
        _ = _ := by ring
    exact le_of_mul_le_mul_left (hy.trans_eq he) (mul_pos (by norm_num) ht)
  exact (symmetrized_le_twice S F f).trans
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

end GoldbachCircleToolkit.DirectedWeightedSchur
