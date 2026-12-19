import Mathlib

/-! # Sharp discrepancy for a periodic predicate on a natural interval

A period of size d containing r marked positions has absolute interval discrepancy
at most r(d-r)/d. Consecutive marks can attain this value.
-/

namespace GoldbachCircleToolkit.PeriodicInterval

open Finset

/-- Number of marked positions in the half-open interval with given start and length. -/
def countOn (P : ℕ → Prop) [DecidablePred P] (a X : ℕ) : ℕ :=
  ((Ico a (a+X)).filter P).card

private theorem countOn_add (P : ℕ → Prop) [DecidablePred P] (a m n : ℕ) :
    countOn P a (m+n) = countOn P a m + countOn P (a+m) n := by
  unfold countOn
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive a (a+m) (a+m+n))),
    ← filter_union, Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.add_assoc]

/-- Complete periods have exactly their expected count at every starting position. -/
theorem countOn_periods (P : ℕ → Prop) [DecidablePred P] {d : ℕ}
    (h : Function.Periodic P d) (a k : ℕ) :
    countOn P a (k*d) = k*Nat.count P d := by
  induction k with
  | zero => simp [countOn]
  | succ k ih =>
    rw [Nat.succ_mul, countOn_add, ih, Nat.succ_mul]
    exact congrArg (k*Nat.count P d + ·) (Nat.filter_Ico_card_eq_of_periodic _ _ _ h)

private theorem countOn_le_length (P : ℕ → Prop) [DecidablePred P] (a m : ℕ) :
    countOn P a m ≤ m := (card_filter_le ..).trans_eq (by simp)

/-- Uniform sharp bound. Both a predicate and its complement have the same discrepancy bound. -/
theorem sharp_interval_discrepancy (P : ℕ → Prop) [DecidablePred P] {d : ℕ}
    (hd : 0 < d) (h : Function.Periodic P d) (a X : ℕ) :
    |(countOn P a X : ℝ) - (X:ℝ)*Nat.count P d/d| ≤
      (Nat.count P d:ℝ)*((d:ℝ)-Nat.count P d)/d := by
  let k := X/d
  let m := Nat.mod X d
  let r := Nat.count P d
  let u := countOn P (a+k*d) m
  let v := countOn P (a+k*d+m) (d-m)
  have hm : m ≤ d := (Nat.mod_lt X hd).le
  have hx : k*d+m = X := calc
    _ = m+d*(X/d) := by dsimp only [k]; ac_rfl
    _ = X := Nat.mod_add_div X d
  have hcnt : countOn P a X = k*r+u := calc
    _ = countOn P a (k*d+m) := congrArg (countOn P a) hx.symm
    _ = _ := by rw [countOn_add, countOn_periods P h]
  have hv : r = u+v := calc
    _ = countOn P (a+k*d) d := (Nat.filter_Ico_card_eq_of_periodic _ _ _ h).symm
    _ = countOn P (a+k*d) (m+(d-m)) := by rw [Nat.add_sub_of_le hm]
    _ = _ := countOn_add ..
  have hum : u ≤ m := countOn_le_length ..
  have hvd : v ≤ d-m := countOn_le_length ..
  have hur : u ≤ r := by omega
  have hcover : m+r ≤ d+u := by omega
  have hrd : r ≤ d := Nat.count_le P
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hmr : (u:ℝ) ≤ m := by exact_mod_cast hum
  have hur' : (u:ℝ) ≤ r := by exact_mod_cast hur
  have hdr : (r:ℝ) ≤ d := by exact_mod_cast hrd
  have hc : (m:ℝ)+r ≤ d+u := by exact_mod_cast hcover
  have halg : |(d:ℝ)*u-m*r| ≤ (r:ℝ)*(d-r) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) r),
        mul_le_mul_of_nonneg_right hdr (Nat.cast_nonneg (α:=ℝ) u)]
    · nlinarith only [mul_le_mul_of_nonneg_right hmr (Nat.cast_nonneg (α:=ℝ) r),
        mul_le_mul_of_nonneg_right hur' (sub_nonneg.mpr hdr)]
  have heq : (countOn P a X : ℝ) - (X:ℝ)*r/d = ((d:ℝ)*u-m*r)/d := by
    have h₁ : (countOn P a X:ℝ) = (k:ℝ)*r+u := by exact_mod_cast hcnt
    have h₂ : (k:ℝ)*d+m = X := by exact_mod_cast hx
    rw [h₁,← h₂]
    field_simp
    ring
  change |(countOn P a X:ℝ) - X*r/d| ≤ (r:ℝ)*(d-r)/d
  rw [heq, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right halg hD.le

end GoldbachCircleToolkit.PeriodicInterval
