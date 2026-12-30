/-
Bound a rectangular factorial ratio after subtracting a square-root exponential error.
Main results include RectangularRatio.uniform.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace RectangularRatio
open Finset

-- The weight (q+1)^x / x! is maximal at q.
private theorem weight (q x : ℕ) :
    q.factorial * (q+1)^x ≤ x.factorial * (q+1)^q := by
  rcases Nat.le_total q x with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial]
    calc
      _ = q.factorial * (q+1)^k * (q+1)^q := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial]
    calc
      _ ≤ x.factorial * (x+k+1)^k * (x+k+1)^x := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add x k).trans
          (Nat.pow_le_pow_left (Nat.le_succ _) _)))
      _ = _ := by ac_rfl

-- Retaining the weight allows the binomial recurrence at every intermediate degree.
private theorem weighted (q d r : ℕ) :
    d^r * q.factorial^d * (q+1)^r ≤ (r+1)^d * r.factorial * (q+1)^(d*q) := by
  induction d generalizing r with
  | zero => cases r <;> simp
  | succ d ih =>
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    calc
      _ ≤ ∑ _i ∈ range (r+1), (r+1)^d * r.factorial * (q+1)^((d+1)*q) := by
        apply Finset.sum_le_sum
        intro i hi
        have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
        have h : d^i * q.factorial^d * (q+1)^i ≤ (r+1)^d * i.factorial * (q+1)^(d*q) :=
          (ih i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (Nat.succ_le_succ hir) _)))
        rw [one_pow, mul_one, Nat.cast_id, pow_succ]
        calc
          _ = d^i * q.factorial^d * (q+1)^i *
              (q.factorial * (q+1)^(r-i)) * r.choose i := by
                rw [show (q+1)^r = (q+1)^i * (q+1)^(r-i) by
                  rw [← pow_add, Nat.add_sub_of_le hir]]
                simp only [mul_assoc, mul_left_comm, mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h (weight q (r-i)))
          _ = (r+1)^d * r.factorial * (q+1)^((d+1)*q) := by
            rw [Nat.succ_mul, pow_add, ← Nat.choose_mul_factorial_mul_factorial hir]
            ac_rfl
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, pow_succ]; ac_rfl

private theorem natural (b u : ℕ) (hb : 2 ≤ b) :
    b^(b*u) * (∏ a ∈ range b, Nat.factorial (u+a)) ≤
      (b*u+b)^(b+b*(b-1)/2) * (Nat.factorial (b*u) * ∏ a ∈ range b, Nat.factorial a) := by
  have hb' : 1 ≤ b := by omega
  have hu : u ≤ b*u := by simpa using Nat.mul_le_mul_right u hb'
  have h : b^(b*u) * u.factorial^b ≤ (b*u+b)^b * (b*u).factorial :=
    (Nat.le_of_mul_le_mul_right (weighted u b (b*u)) (Nat.pow_pos (Nat.succ_pos u))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left hb' _) _))
  have hz : (∏ a ∈ range b, Nat.factorial (u+a)) ≤
      u.factorial^b * (b*u+b)^(b*(b-1)/2) := by
    calc
      _ ≤ ∏ a ∈ range b, u.factorial * (b*u+b)^a := by
        apply Finset.prod_le_prod
        intro a ha
        rw [← Nat.factorial_mul_ascFactorial]
        exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add u a).trans
          (Nat.pow_le_pow_left (Nat.add_le_add hu (Nat.le_of_lt (mem_range.mp ha))) _))
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id]
  have hf : 1 ≤ ∏ a ∈ range b, a.factorial :=
    Finset.one_le_prod (fun a _ => Nat.factorial_pos a)
  calc
    _ ≤ _ := Nat.mul_le_mul_left (b^(b*u)) hz
    _ = b^(b*u) * u.factorial^b * (b*u+b)^(b*(b-1)/2) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = (b*u+b)^(b+b*(b-1)/2) * ((b*u).factorial * 1) := by rw [mul_one, pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)

theorem factorial_lower (b u : ℕ) (hb : 2 ≤ b) :
    (b : ℝ)^(b*u) / ((↑(b*u) : ℝ) + b)^(b + b*(b-1)/2) ≤
      (Nat.factorial (b*u) : ℝ) * (∏ a ∈ Finset.range b,
        (Nat.factorial a : ℝ) / (Nat.factorial (u+a) : ℝ)) := by
  have hb' : 0 < b := by omega
  have hz : 0 < ∏ a ∈ range b, (Nat.factorial (u+a) : ℝ) := by
    apply Finset.prod_pos
    intro a _
    exact_mod_cast Nat.factorial_pos (u+a)
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hz,
    mul_comm ((Nat.factorial (b*u) : ℝ) * _)]
  exact_mod_cast natural b u hb

end RectangularRatio
end

section
namespace RectangularRatio

theorem absorb_error (b e : ℕ) (hb : 2 ≤ b) :
    ∃ k M : ℕ, ∀ q : ℕ, M ≤ q → 0 < q →
      (1 ≤ ((b : ℝ)^q / (q:ℝ)^k)) ∧
      ((b : ℝ)^q / (q:ℝ)^k ≤
        ((b:ℝ)^q / ((q:ℝ) + b)^e - (q:ℝ) * Real.sqrt ((b:ℝ)^q)) / (q:ℝ)) := by
  let k := e + 2
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (k * 2) hb'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨k, max N (max b (2 * 2 ^ e)), ?_⟩
  intro q hq hpos
  obtain ⟨hn, hbq, heq⟩ := (show N ≤ q ∧ b ≤ q ∧ 2 * 2 ^ e ≤ q by simpa using hq)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hpos
  have hbq' : (b : ℝ) ≤ q := by exact_mod_cast hbq
  have heq' : (2 : ℝ) * 2 ^ e ≤ q := by exact_mod_cast heq
  have hpow : 0 < (q : ℝ)^k := by positivity
  have hbp : 0 < (b : ℝ)^q := by positivity
  have hs : (q : ℝ)^k ≤ Real.sqrt ((b : ℝ)^q) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    simpa using ((div_lt_iff₀ hbp).mp (hN q hn)).le
  let A := (b : ℝ)^q / (q : ℝ)^k
  have hA : Real.sqrt ((b : ℝ)^q) ≤ A := by
    apply (le_div_iff₀ hpow).mpr
    calc
      _ ≤ Real.sqrt ((b : ℝ)^q) * Real.sqrt ((b : ℝ)^q) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hbp.le
  have hApos : 1 ≤ A :=
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)) : 1 ≤ (q : ℝ)^k).trans (hs.trans hA)
  refine ⟨hApos, (le_div_iff₀ hq').mpr (le_sub_iff_add_le.mpr ?_)⟩
  have hden : 2 * (q : ℝ) * (q + (b : ℝ)) ^ e ≤ (q : ℝ)^k := by
    calc
      _ ≤ 2 * (q : ℝ) * (2 * (q : ℝ)) ^ e := by
        gcongr
        linarith
      _ = ((2 : ℝ) * 2 ^ e) * (q : ℝ) ^ (e + 1) := by rw [mul_pow]; ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ (e + 1) := mul_le_mul_of_nonneg_right heq' (by positivity)
      _ = _ := (pow_succ' (q : ℝ) (e+1)).symm
  calc
    _ ≤ A * q + q * A := add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hq'.le)
    _ = A * (2 * q) := by ring
    _ ≤ (b : ℝ)^q / ((q : ℝ) + b)^e := by
      apply (le_div_iff₀ (by positivity : 0 < ((q : ℝ) + b)^e)).mpr
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hden (zero_le_one.trans hApos)).trans_eq
        (div_mul_cancel₀ _ hpow.ne')

end RectangularRatio
end

namespace RectangularRatio

/-- Uniform lower bound on the corrected factorial ratio along positive multiples of b. -/
theorem uniform (b : ℕ) (hb : 2 ≤ b) :
    ∃ k M : ℕ, ∀ u : ℕ, 0 < u → M ≤ b*u →
      let q := b*u
      1 ≤ (b:ℝ)^q / (q:ℝ)^k ∧
      (b:ℝ)^q / (q:ℝ)^k ≤
        ((Nat.factorial q : ℝ) *
          (∏ a ∈ Finset.range b, (Nat.factorial a : ℝ) / (Nat.factorial (u+a) : ℝ)) -
          (q:ℝ) * Real.sqrt ((b:ℝ)^q)) / (q:ℝ) := by
  obtain ⟨k, M, hg⟩ := absorb_error b (b + b * (b - 1) / 2) hb
  refine ⟨k, M, ?_⟩
  intro u hu hM
  have hb0 : 0 < b := by omega
  obtain ⟨h, h'⟩ := hg _ hM (Nat.mul_pos hb0 hu)
  exact ⟨h, h'.trans (div_le_div_of_nonneg_right
    (sub_le_sub (factorial_lower b u hb) le_rfl) (Nat.cast_nonneg _))⟩

end RectangularRatio

end GoldbachCircleToolkit
