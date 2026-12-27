import Mathlib

/-!
Finite interval budgets for affine congruences and weighted divisor sums.
The modulus is reduced by gcd with the slope, insoluble congruences cost
zero, and every count is capped by the actual interval length. Arbitrary
joint coefficients and moving supports are allowed.

Independently developed using finite counting and Mathlib Nat.ModEq.
Prepared for hongwei-2026 with OpenAI gpt-6.1-sol, Warp/Oz. Apache-2.0.
No third-party proof file is adapted.
-/

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.AffineDivisorMass

def hits (A B d L U : ℕ) : Finset ℕ :=
  (Ioc L U).filter (fun q => Nat.ModEq d (A*q) B)

def budget (A B d L U : ℕ) : ℕ :=
  if d.gcd A ∣ B then min (U-L) ((U-L)/(d/d.gcd A)+1) else 0

/-- A single residue class in an arbitrary interval, capped by its length. -/
theorem card_le_spacing (L U m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Ioc L U)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, Nat.ModEq m x y) :
    S.card ≤ min (U-L) ((U-L)/m+1) := by
  apply le_min
  · exact (card_le_card hS).trans_eq (Nat.card_Ioc L U)
  · have hh := card_le_card_of_injOn (s := S) (t := range ((U-L)/m+1))
      (fun q : ℕ => (q-L)/m)
      (by
        intro q hq
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Nat.sub_le_sub_right (mem_Ioc.mp (hS hq)).2 L))))
      (by
        intro x hx y hy hxy
        change (x-L)/m = (y-L)/m at hxy
        have hxL := (mem_Ioc.mp (hS hx)).1.le
        have hyL := (mem_Ioc.mp (hS hy)).1.le
        have hm : (x-L) % m = (y-L) % m :=
          Nat.ModEq.sub_right hxL hyL (hmod x hx y hy)
        have he : x-L = y-L := by
          calc
            x-L = (x-L) % m+m*((x-L)/m) := (Nat.mod_add_div _ _).symm
            _ = (y-L) % m+m*((y-L)/m) := by rw [hm,hxy]
            _ = y-L := Nat.mod_add_div _ _
        omega)
    simpa only [card_range] using hh

theorem gcd_dvd_of_mem_hits (A B d L U q : ℕ) (hq : q ∈ hits A B d L U) :
    d.gcd A ∣ B := by
  have he := ((mem_filter.mp hq).2).of_dvd (Nat.gcd_dvd_left d A)
  have hz : Nat.ModEq (d.gcd A) (A*q) 0 :=
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d A) q).modEq_zero_nat
  exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans hz)

theorem hits_eq_empty_of_not_dvd (A B d L U : ℕ) (hbad : ¬d.gcd A ∣ B) :
    hits A B d L U = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  exact hbad (gcd_dvd_of_mem_hits A B d L U q hq)

theorem hits_card_le_spacing (A B d L U : ℕ) (hd : 0 < d) :
    (hits A B d L U).card ≤ min (U-L) ((U-L)/(d/d.gcd A)+1) := by
  apply card_le_spacing L U (d/d.gcd A) _ (filter_subset _ _)
  intro x hx y hy
  exact (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm).cancel_left_div_gcd hd

theorem hits_card_le_budget (A B d L U : ℕ) (hd : 0 < d) :
    (hits A B d L U).card ≤ budget A B d L U := by
  unfold budget
  by_cases hg : d.gcd A ∣ B
  · rw [ite_eq_left hg]
    exact hits_card_le_spacing A B d L U hd
  · rw [ite_eq_right hg,hits_eq_empty_of_not_dvd A B d L U hg,card_empty]

/-- Coprimality with the target suffices; no unit-slope premise is needed. -/
theorem hits_card_le_of_coprime_target (A B d L U : ℕ) (hd : 0 < d)
    (hc : d.Coprime B) :
    (hits A B d L U).card ≤ min (U-L) ((U-L)/d+1) := by
  by_cases hP : (hits A B d L U).Nonempty
  · obtain ⟨q,hq⟩ := hP
    have hg : d.gcd A ∣ d.gcd B :=
      Nat.dvd_gcd (Nat.gcd_dvd_left d A) (gcd_dvd_of_mem_hits A B d L U q hq)
    have he : d.gcd A = 1 := Nat.dvd_one.mp (hc.gcd_eq_one ▸ hg)
    simpa only [he,Nat.div_one] using hits_card_le_spacing A B d L U hd
  · rw [not_nonempty_iff_eq_empty.mp hP,card_empty]
    exact Nat.zero_le _

variable {E : Type*} [NormedAddCommGroup E]

/-- Keep arbitrary joint coefficients; only their nonzero support is constrained. -/
theorem sum_norm_le_hit_count (A B L U : ℕ) (I D : Finset ℕ)
    (F : ℕ → ℕ → E) (w : ℕ → ℝ)
    (hI : I ⊆ Ioc L U) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hF : ∀ q ∈ I, ∀ d ∈ D, ‖F q d‖ ≤ w d)
    (hsupp : ∀ q ∈ I, ∀ d ∈ D, F q d ≠ 0 → Nat.ModEq d (A*q) B) :
    (∑ q ∈ I, ∑ d ∈ D, ‖F q d‖) ≤ ∑ d ∈ D, w d*((hits A B d L U).card : ℝ) := by
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  let S := I.filter (fun q => F q d ≠ 0)
  have hsub : S ⊆ hits A B d L U := by
    intro q hq
    exact mem_filter.mpr ⟨hI (mem_filter.mp hq).1,
      hsupp q (mem_filter.mp hq).1 d hd (mem_filter.mp hq).2⟩
  have he : (∑ q ∈ I, ‖F q d‖) = ∑ q ∈ S, ‖F q d‖ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hz : F q d = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hq,hne⟩)
    rw [hz,norm_zero]
  rw [he]
  calc
    _ ≤ ∑ _q ∈ S, w d := sum_le_sum fun q hq => hF q (mem_filter.mp hq).1 d hd
    _ = w d*(S.card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (hw d hd)

theorem sum_norm_le_budget (A B L U : ℕ) (I D : Finset ℕ)
    (F : ℕ → ℕ → E) (w : ℕ → ℝ)
    (hI : I ⊆ Ioc L U) (hD : ∀ d ∈ D, 0 < d) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hF : ∀ q ∈ I, ∀ d ∈ D, ‖F q d‖ ≤ w d)
    (hsupp : ∀ q ∈ I, ∀ d ∈ D, F q d ≠ 0 → Nat.ModEq d (A*q) B) :
    (∑ q ∈ I, ∑ d ∈ D, ‖F q d‖) ≤ ∑ d ∈ D, w d*(budget A B d L U : ℝ) := by
  apply (sum_norm_le_hit_count A B L U I D F w hI hw hF hsupp).trans
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hits_card_le_budget A B d L U (hD d hd))) (hw d hd)

theorem norm_sum_le_budget (A B L U : ℕ) (I D : Finset ℕ)
    (F : ℕ → ℕ → E) (w : ℕ → ℝ)
    (hI : I ⊆ Ioc L U) (hD : ∀ d ∈ D, 0 < d) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hF : ∀ q ∈ I, ∀ d ∈ D, ‖F q d‖ ≤ w d)
    (hsupp : ∀ q ∈ I, ∀ d ∈ D, F q d ≠ 0 → Nat.ModEq d (A*q) B) :
    ‖∑ q ∈ I, ∑ d ∈ D, F q d‖ ≤ ∑ d ∈ D, w d*(budget A B d L U : ℝ) := by
  exact ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)).trans
    (sum_norm_le_budget A B L U I D F w hI hD hw hF hsupp)

theorem sum_norm_le_unit_target (A B L U : ℕ) (I D : Finset ℕ)
    (F : ℕ → ℕ → E) (w : ℕ → ℝ)
    (hI : I ⊆ Ioc L U) (hD : ∀ d ∈ D, 0 < d) (hc : ∀ d ∈ D, d.Coprime B)
    (hw : ∀ d ∈ D, 0 ≤ w d)
    (hF : ∀ q ∈ I, ∀ d ∈ D, ‖F q d‖ ≤ w d)
    (hsupp : ∀ q ∈ I, ∀ d ∈ D, F q d ≠ 0 → Nat.ModEq d (A*q) B) :
    (∑ q ∈ I, ∑ d ∈ D, ‖F q d‖) ≤
      ∑ d ∈ D, w d*(min (U-L) ((U-L)/d+1) : ℕ) := by
  apply (sum_norm_le_hit_count A B L U I D F w hI hw hF hsupp).trans
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hits_card_le_of_coprime_target A B d L U (hD d hd) (hc d hd))) (hw d hd)

end GoldbachCircleToolkit.AffineDivisorMass
