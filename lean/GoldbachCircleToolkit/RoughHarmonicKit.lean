import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reciprocal sums of rough numbers

Multiplication is injective on pairs of an `s`-rough integer and a positive
integer at most `s`. In `rough_mul_harmonic` we weight each pair by the
reciprocal of its product and compare with the harmonic sum up to `X * s`.
The elementary block estimate `harmonic_mul` then gives `rough_reciprocal_pow`,
a bound of `r + 1` for the reciprocal sum of rough numbers up to `s ^ r`.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.RoughHarmonic
open Finset
noncomputable section

/-- Positive integers up to `X` with all prime factors strictly greater than `s`.
This includes `1` whenever `1 ≤ X`. -/
def roughUpTo (s X : ℕ) := (Ioc 0 X).filter fun n => n = 1 ∨ s < n.minFac

/-- The real harmonic sum on the positive integers up to `a`. -/
def harmonicSum (a : ℕ) : ℝ := ∑ n ∈ Ioc 0 a, (1 : ℝ) / n

/-- The first block contributes exactly `H(a)`. Each subsequent block contributes
at most the reciprocal of its zero-based block index. -/
lemma harmonic_blocks (a b : ℕ) (ha : 0 < a) :
    harmonicSum (a * (b + 1)) ≤ harmonicSum a + harmonicSum b := by
  induction b with
  | zero => simp [harmonicSum]
  | succ b ih =>
    have hb : 0 < b + 1 := Nat.succ_pos _
    have hab : 0 < a * (b + 1) := Nat.mul_pos ha hb
    have hstep :
        ∑ n ∈ Ioc (a * (b + 1)) (a * (b + 1) + a), (1 : ℝ) / n ≤
          1 / (↑(b + 1) : ℝ) := by
      calc
        _ ≤ ∑ _n ∈ Ioc (a * (b + 1)) (a * (b + 1) + a), (1 : ℝ) / (↑(a * (b + 1)) : ℝ) := by
          refine sum_le_sum fun n hn => div_le_div_of_nonneg_left zero_le_one ?_ ?_
          · exact_mod_cast hab
          exact_mod_cast (mem_Ioc.mp hn).1.le
        _ = _ := by
          rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_mul]
          have ha' : (0 : ℝ) < a := by exact_mod_cast ha
          have hb' : (0 : ℝ) < ↑(b + 1) := by exact_mod_cast hb
          field_simp
    unfold harmonicSum at *
    rw [Nat.mul_succ, ← sum_Ioc_consecutive _ (Nat.zero_le (a * (b + 1))) (Nat.le_add_right _ _),
      sum_Ioc_succ_top (Nat.zero_le b), ← add_assoc]
    exact add_le_add ih hstep

/-- The harmonic sum is subadditive under multiplication of positive integers. -/
lemma harmonic_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    harmonicSum (a * b) ≤ harmonicSum a + harmonicSum b := by
  cases b with
  | zero => omega
  | succ b =>
    refine (harmonic_blocks a b ha).trans (add_le_add le_rfl ?_)
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.le_succ _))
      fun n _ _ => by positivity

/-- Iterating the product bound for positive powers. -/
theorem harmonic_pow_succ (s r : ℕ) (hs : 0 < s) :
    harmonicSum (s ^ (r + 1)) ≤ ((r : ℝ) + 1) * harmonicSum s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    exact (harmonic_mul (s ^ (r + 1)) s (pow_pos hs _) hs).trans
      (by rw [add_mul, one_mul]; exact add_le_add_left ih _)

/-- Every small positive integer is coprime to every rough integer. -/
lemma rough_coprime {s X k n : ℕ} (hk : k ∈ roughUpTo s X) (hn : n ∈ Ioc 0 s) :
    k.Coprime n := by
  rcases (mem_filter.mp hk).2 with rfl | h
  · exact Nat.coprime_one_left _
  refine Nat.coprime_of_dvd fun p hp hpk hpn => ?_
  have := Nat.minFac_le_of_dvd hp.two_le hpk
  exact (h.trans_le this).not_ge ((Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn).trans (mem_Ioc.mp hn).2)

/-- The product determines the rough factor and the small factor uniquely. -/
theorem rough_mul_injective (s X : ℕ) :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) ↑(roughUpTo s X ×ˢ Ioc 0 s) := by
  rintro ⟨k, n⟩ h ⟨l, m⟩ h' he
  obtain ⟨hk, hn⟩ := mem_product.mp h
  obtain ⟨hl, hm⟩ := mem_product.mp h'
  change k * n = l * m at he
  have hkl : k ∣ l := (rough_coprime hk hm).dvd_of_dvd_mul_right
    (he ▸ (dvd_mul_right k n))
  have hlk : l ∣ k := (rough_coprime hl hn).dvd_of_dvd_mul_right
    (he.symm ▸ (dvd_mul_right l m))
  have e := Nat.dvd_antisymm hkl hlk
  subst l
  have hk0 : 0 < k := (mem_Ioc.mp (mem_filter.mp hk).1).1
  exact Prod.ext rfl (Nat.mul_left_cancel hk0 he)

/-- The weighted pairs contribute a subsum of the harmonic sum up to `X * s`. -/
theorem rough_mul_harmonic (s X : ℕ) :
    (∑ k ∈ roughUpTo s X, (1 : ℝ) / k) * harmonicSum s ≤ harmonicSum (X * s) := by
  have hsub : ((roughUpTo s X ×ˢ Ioc 0 s).image fun z => z.1 * z.2) ⊆ Ioc 0 (X * s) := by
    intro m hm
    obtain ⟨⟨k, n⟩, hkn, rfl⟩ := mem_image.mp hm
    obtain ⟨hk, hn⟩ := mem_product.mp hkn
    obtain ⟨hk0, hkX⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    obtain ⟨hn0, hns⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.mul_pos hk0 hn0, Nat.mul_le_mul hkX hns⟩
  have him := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / n) hsub
    (fun n _ _ => by positivity)
  rw [sum_image (rough_mul_injective s X), sum_product] at him
  unfold harmonicSum
  rw [sum_mul_sum]
  simpa only [Nat.cast_mul, one_div_mul_one_div] using him

/-- The reciprocal sum of rough numbers up to any natural power of the cutoff.
For exponent zero the interval consists of the unit alone. -/
theorem rough_reciprocal_pow (s r : ℕ) :
    (∑ k ∈ roughUpTo s (s ^ r), (1 : ℝ) / k) ≤ (r : ℝ) + 1 := by
  by_cases hs : 0 < s
  · have hpos : 0 < harmonicSum s := by
      refine sum_pos ?_ ⟨1, mem_Ioc.mpr ⟨Nat.one_pos, hs⟩⟩
      intro n hn
      exact one_div_pos.mpr (by exact_mod_cast (mem_Ioc.mp hn).1)
    apply le_of_mul_le_mul_right _ hpos
    refine (rough_mul_harmonic s (s ^ r)).trans ?_
    rw [← pow_succ]
    exact harmonic_pow_succ s r hs
  have : s = 0 := by omega
  subst s
  cases r with
  | zero =>
    have h : Ioc (0 : ℕ) 1 = {1} := by decide
    simp [roughUpTo, h, sum_filter]
  | succ r =>
    simp [roughUpTo]
    positivity

end
end GoldbachCircleToolkit.RoughHarmonic
