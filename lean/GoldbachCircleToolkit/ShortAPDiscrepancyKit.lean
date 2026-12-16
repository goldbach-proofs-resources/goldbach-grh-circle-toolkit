/-
Weighted discrepancy on short-step arithmetic progressions

`GoldbachCircleToolkit.ShortAP.exists_progression` gives a Roth-type lower bound for
arbitrary real weights on a subset of the integers from 0 to n. The step is less
than twice the successor of the integer square root of n. The length is unrestricted.
`interval_square` is the uniform-bound formulation and `exists_discrepancy` handles signs.

The proof expands a finite sum of squares in two orders and compares its diagonals.
For background see J. Matoušek and J. Spencer, Discrepancy in arithmetic progressions.
Independent formalization by REDMAY1968. Released under Apache-2.0.
-/

import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

noncomputable section
namespace GoldbachCircleToolkit.ShortAP

private def InBox (n : ℕ) (f : ℤ → ℝ) : Prop := ∀ x, x ∉ Icc 0 (n : ℤ) → f x = 0

private def energy (n : ℕ) (f : ℤ → ℝ) := ∑ x ∈ Icc 0 (n : ℤ), (f x) ^ 2

private def pad (n k : ℕ) := Icc (-(k : ℤ)) (n + k : ℤ)

private def row (f : ℤ → ℝ) (h : ℕ) (d x : ℤ) := ∑ i ∈ range h, f (x + i * d)

private def block (n : ℕ) (f : ℤ → ℝ) (h m : ℕ) (d : ℤ) :=
  ∑ x ∈ pad n (h * m), (row f h d x) ^ 2

private def grid (n : ℕ) (f : ℤ → ℝ) (h m : ℕ) :=
  ∑ q ∈ range m, ∑ r ∈ range m, block n f h m (q - r : ℤ)

private def corr (n : ℕ) (f : ℤ → ℝ) (d : ℤ) :=
  ∑ x ∈ Icc 0 (n : ℤ), f x * f (x + d)

variable {n : ℕ} {f : ℤ → ℝ}

private lemma shift (hf : InBox n f) (k : ℕ) (a b : ℤ) (ha : -(k : ℤ) ≤ a) (hb : a ≤ (k : ℤ)) :
    (∑ x ∈ pad n k, f (x + a) * f (x + b)) = corr n f (b - a) := by
  let S := (pad n k).image (fun x => x + a)
  have hs : Icc 0 (n : ℤ) ⊆ S := by
    intro y hy
    obtain ⟨hy0, hyn⟩ := mem_Icc.mp hy
    exact mem_image.mpr ⟨y - a, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  unfold corr
  rw [sum_subset hs (fun x _ hx => by rw [hf x hx, zero_mul])]
  unfold S
  rw [sum_image (fun x _ y _ hh => add_right_cancel hh)]
  apply sum_congr rfl
  intro x _
  rw [show x + a + (b - a) = x + b by ring]

private lemma limit {h m i q r : ℕ} (hi : i ∈ range h) (hq : q ∈ range m)
    (hr : r ∈ range m) :
    -(↑(h * m) : ℤ) ≤ (i : ℤ) * (q - r : ℤ) ∧ (i : ℤ) * (q - r : ℤ) ≤ (↑(h * m) : ℤ) := by
  have hu : i * q ≤ h * m := Nat.mul_le_mul (mem_range.mp hi).le (mem_range.mp hq).le
  have hv : i * r ≤ h * m := Nat.mul_le_mul (mem_range.mp hi).le (mem_range.mp hr).le
  rw [mul_sub]
  have h1 : (i : ℤ) * q ≤ (↑(h * m) : ℤ) := by exact_mod_cast hu
  have h2 : (i : ℤ) * r ≤ (↑(h * m) : ℤ) := by exact_mod_cast hv
  have h3 : 0 ≤ (i : ℤ) * q := by positivity
  have h4 : 0 ≤ (i : ℤ) * r := by positivity
  omega

private theorem expand (hf : InBox n f) (h m q r : ℕ) (hq : q ∈ range m) (hr : r ∈ range m) :
    block n f h m (q - r : ℤ) =
      ∑ i ∈ range h, ∑ j ∈ range h, corr n f ((j - i : ℤ) * (q - r : ℤ)) := by
  unfold block row
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_mul]
  conv_lhs => arg 2; ext x; rw [mul_comm]
  exact shift hf (h * m) _ _ (limit hi hq hr).1 (limit hi hq hr).2

/-- Expanding both squares leaves a correlation at the product of two differences.
Exchanging the two pairs of indices then interchanges length and step range. -/
private theorem swap (hf : InBox n f) (h m : ℕ) :
    grid n f h m = grid n f m h := by
  have reform (h m : ℕ) : grid n f h m =
      ∑ q ∈ range m, ∑ r ∈ range m,
        ∑ i ∈ range h, ∑ j ∈ range h, corr n f ((j - i : ℤ) * (q - r : ℤ)) :=
    sum_congr rfl fun q hq => sum_congr rfl fun r hr => expand hf _ _ _ _ hq hr
  rw [reform, reform]
  rw [← sum_product', sum_comm]
  simp only [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_product', sum_comm]
  simp only [sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  congr 1
  ring

private def Short (f : ℤ → ℝ) (h m : ℕ) (D : ℝ) : Prop :=
    ∀ q ∈ range m, ∀ r ∈ range m, q ≠ r → ∀ x : ℤ, |row f h (q - r : ℤ) x| ≤ D

private lemma pad_size (n k : ℕ) : (pad n k).card = n + 2 * k + 1 := by
  rw [pad, Int.card_Icc]
  omega

private lemma diagonal (hf : InBox n f) (h m : ℕ) : block n f h m 0 = (h : ℝ) ^ 2 * energy n f := by
  have he := shift hf (h * m) 0 0 (neg_nonpos.mpr (by positivity)) (by positivity)
  simp only [corr, add_zero, sub_zero, ← sq] at he
  unfold block
  simp only [row, mul_zero, add_zero, sum_const, card_range, nsmul_eq_mul, mul_pow, ← mul_sum]
  rw [he]
  rfl

private lemma lower (hf : InBox n f) (h m : ℕ) : m * ((h : ℝ) ^ 2 * energy n f) ≤ grid n f h m := by
  calc
    _ = ∑ _q ∈ range m, (h : ℝ) ^ 2 * energy n f := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun q hq => ?_
      rw [← diagonal hf h m, ← sub_self (q : ℤ)]
      exact single_le_sum (f:= fun r : ℕ => block n f h m (q - r : ℤ))
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hq

private theorem upper (hf : InBox n f) (h m : ℕ) {D : ℝ} (hd : Short f h m D) :
    grid n f h m ≤ m * ((h : ℝ) ^ 2 * energy n f) +
        m ^ 2 * ((n + 2 * (h : ℝ) * m + 1) * D ^ 2) := by
  let b := ((pad n (h * m)).card : ℝ) * D ^ 2
  have hb : 0 ≤ b := by unfold b; positivity
  have he : b = (n + 2 * (h : ℝ) * m + 1) * D ^ 2 := by
    unfold b; rw [pad_size]; push_cast; ring
  have est (q : ℕ) (hq : q ∈ range m) :
      (∑ r ∈ range m, block n f h m (q - r : ℤ)) ≤ h ^ 2 * energy n f + m * b := by
    calc
      _ ≤ ∑ r ∈ range m, ((if q = r then (h : ℝ) ^ 2 * energy n f else 0) + b) := by
        refine sum_le_sum fun r hr => ?_
        by_cases heq : q = r
        · subst r
          rw [ite_eq_left rfl, sub_self, diagonal hf]
          exact le_add_of_nonneg_right hb
        · rw [ite_eq_right heq, zero_add]
          calc
            _ ≤ ∑ _x ∈ pad n (h * m), D ^ 2 := by
              refine sum_le_sum fun x _ => ?_
              rw [← sq_abs (row ..)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd q hq r hr heq x) _
            _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by simp [sum_add_distrib, hq]
  calc
    _ ≤ ∑ _q ∈ range m, ((h : ℝ) ^ 2 * energy n f + m * b) := sum_le_sum est
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, he]; ring

/-- Compare the zero-step diagonal at length `2*h` with the full grid at length `h`. -/
private theorem balance (hf : InBox n f) (h : ℕ) (hh : 0 < h) {D : ℝ}
    (hd : Short f h (2 * h) D) :
    (h : ℝ) * energy n f ≤ 2 * ((n + 4 * (h : ℝ) ^ 2 + 1) * D ^ 2) := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  have he := lower hf (2 * h) h
  rw [swap hf] at he
  have ht := he.trans (upper hf h (2 * h) hd)
  push_cast at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (h : ℝ) ^ 2 by positivity)
  linarith only [ht]

private def length (n : ℕ) : ℕ := Nat.sqrt n + 1

private theorem estimate (hf : InBox n f) {D : ℝ} (hd : Short f (length n) (2 * length n) D) :
    energy n f ≤ 10 * (length n : ℝ) * D ^ 2 := by
  have hh : 0 < length n := Nat.succ_pos _
  have hh' : 0 < (length n : ℝ) := by exact_mod_cast hh
  have ht : n + 1 ≤ (length n) ^ 2 := Nat.lt_succ_sqrt' n
  have hl : (n : ℝ) + 1 ≤ (length n : ℝ) ^ 2 := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ hh'
  linarith only [balance hf _ hh hd, mul_le_mul_of_nonneg_right hl (sq_nonneg D)]

private theorem sqrt_bound (hf : InBox n f) (hn : 1 ≤ n) {D : ℝ}
    (hd : Short f (length n) (2 * length n) D) :
    energy n f ≤ 20 * Real.sqrt n * D ^ 2 := by
  have he : 1 ≤ Real.sqrt n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt h1
  refine (estimate hf hd).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg D))
  unfold length
  push_cast
  linarith only [he, Real.nat_sqrt_le_real_sqrt (a:=n)]

/-- Extend by zero to use translations and reversed progressions in the integers. -/
private def extend (E : Finset ℕ) (v : ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ p ∈ E, if (p : ℤ) = x then v p else 0

private def segment (h : ℕ) (d x : ℤ) := (range h).image fun i : ℕ => x + i * d

/-- The terms in the closed interval `[l, u]` with residue `r` modulo `q`. -/
def clipped (l u q r : ℕ) := (Icc l u).filter (fun p => p % q = r)

/-- A common absolute bound for the weighted sums on all clipped progressions
with positive step below `2 * (Nat.sqrt n + 1)`. -/
def Windows (n : ℕ) (E : Finset ℕ) (v : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → q < 2 * (Nat.sqrt n + 1) → r < q →
    |∑ p ∈ E ∩ clipped l u q r, v p| ≤ D

variable {n h q : ℕ} {E : Finset ℕ} {v : ℕ → ℝ} {D : ℝ}

private lemma boxed (he : E ⊆ range (n + 1)) : InBox n (extend E v) := by
  intro x hx
  apply sum_eq_zero
  intro p hp
  have h1 := mem_range.mp (he hp)
  have hh : (p : ℤ) ≠ x := by
    intro h
    apply hx
    rw [← h, mem_Icc]
    omega
  simp [hh]

private lemma sum_extend (E : Finset ℕ) (v : ℕ → ℝ) (S : Finset ℤ) :
    (∑ x ∈ S, extend E v x) = ∑ p ∈ E.filter (fun p : ℕ => (p : ℤ) ∈ S), v p := by
  unfold extend
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  exact sum_ite_eq S (p : ℤ) (fun _ => v p)

private lemma extend_on {p : ℕ} (hp : p ∈ E) (v : ℕ → ℝ) : extend E v p = v p := by
  simp [extend, hp]

private lemma extend_sq (E : Finset ℕ) (v : ℕ → ℝ) (x : ℤ) :
    (extend E v x) ^ 2 = extend E (fun p => (v p) ^ 2) x := by
  by_cases hh : ∃ p ∈ E, (p : ℤ) = x
  · obtain ⟨p, hp, rfl⟩ := hh
    rw [extend_on hp, extend_on hp]
  · have hz (w : ℕ → ℝ) : extend E w x = 0 := by
      apply sum_eq_zero
      intro p hp
      have h' : (p : ℤ) ≠ x := fun h => hh ⟨p, hp, h⟩
      simp [h']
    rw [hz, hz]; norm_num

private lemma energy_extend (he : E ⊆ range (n + 1)) (v : ℕ → ℝ) :
    energy n (extend E v) = ∑ p ∈ E, (v p) ^ 2 := by
  unfold energy
  simp_rw [extend_sq]
  rw [sum_extend, filter_true_of_mem]
  intro p hp
  have h := mem_range.mp (he hp)
  rw [mem_Icc]
  omega

private lemma mem_segment {x t : ℤ} (hq : 0 < q) :
    t ∈ segment h q x ↔ x ≤ t ∧ t < x + h * (q : ℤ) ∧ t % (q : ℤ) = x % (q : ℤ) := by
  have hd : 0 < (q : ℤ) := by exact_mod_cast hq
  constructor
  · intro hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    refine ⟨le_add_of_nonneg_right (by positivity), ?_, Int.add_mul_emod_self_right ..⟩
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (show (i : ℤ) < h by exact_mod_cast mem_range.mp hi) hd) _
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h3)
    have hk0 : 0 ≤ k := by
      by_contra! h
      have he := mul_neg_of_pos_of_neg hd h
      omega
    have hkh : k < h := (mul_lt_mul_iff_right₀ hd).mp <| by
      rw [mul_comm (q : ℤ) (h : ℤ)]
      omega
    exact mem_image.mpr ⟨k.toNat, mem_range.mpr (by omega), by
      rw [Int.toNat_of_nonneg hk0, mul_comm k]
      omega⟩

private lemma to_segment (E : Finset ℕ) (v : ℕ → ℝ) (x : ℤ) (hq : 0 < q) (h : ℕ) :
    row (extend E v) h q x = ∑ p ∈ E.filter (fun p : ℕ => (p : ℤ) ∈ segment h q x), v p := by
  rw [← sum_extend, segment, sum_image]
  · rfl
  · intro i _ j _ he
    have hc : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have ht := mul_right_cancel₀ hc (add_left_cancel he)
    exact_mod_cast ht

private lemma short_positive (he : E ⊆ range (n + 1)) (hd : 0 ≤ D) (hw : Windows n E v D)
    (x : ℤ) (hq : 0 < q) (hq'': q < 2 * length n) (h : ℕ) : |row (extend E v) h q x| ≤ D := by
  rw [to_segment E v x hq h]
  let S := E.filter (fun p : ℕ => (p : ℤ) ∈ segment h q x)
  change |∑ p ∈ S, v p| ≤ D
  by_cases hs : S.Nonempty
  · let y := x + (h : ℤ) * q - 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    let l := x.toNat
    let u := min n y.toNat
    let r := (x % (q : ℤ)).toNat
    have h1 := Int.emod_nonneg x hq'.ne'
    have h2 := Int.emod_lt_of_pos x hq'
    have hr : r < q := by unfold r; omega
    obtain ⟨a, ha⟩ := hs
    obtain ⟨ha', hi⟩ := mem_filter.mp ha
    obtain ⟨hx, hy, _⟩ := (mem_segment hq).mp hi
    have han := mem_range.mp (he ha')
    have hlu : l ≤ u := by unfold l u y; omega
    have eq : S = E ∩ clipped l u q r := by
      ext p
      simp only [S, mem_filter, mem_segment hq, mem_inter, clipped, mem_Icc]
      refine and_congr_right fun hp => ?_
      have hp' := mem_range.mp (he hp)
      have hm := Int.natCast_emod p q
      unfold l u y r
      omega
    rw [eq]
    exact hw l u q r hlu (min_le_left ..) hq hq'' hr
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, abs_zero]
    exact hd

private lemma backwards (f : ℤ → ℝ) (h : ℕ) (x d : ℤ) :
    row f h d x = row f h (-d) (x + ((h : ℤ) - 1) * d) := by
  unfold row
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show ((h - 1 - i : ℕ) : ℤ) = (h : ℤ) - 1 - i by omega]
  congr 1
  ring

private lemma short_windows (he : E ⊆ range (n + 1)) (hd : 0 ≤ D) (hw : Windows n E v D)
    (h : ℕ) : Short (extend E v) h (2 * length n) D := by
  have pos (x d : ℤ) (hd' : 0 < d) (hd'' : d < ↑(2 * length n)) : |row (extend E v) h d x| ≤ D := by
    have hu := short_positive he hd hw x (show 0 < d.toNat by omega) (by omega) h
    rwa [Int.toNat_of_nonneg hd'.le] at hu
  intro q hq r hr hne x
  rw [mem_range] at hq hr
  by_cases ht : (0 : ℤ) < q - r
  · exact pos _ _ ht (by omega)
  · rw [backwards]
    exact pos _ _ (by omega) (by omega)

/-- A uniform bound on progression sums bounds the energy of arbitrary real weights. -/
theorem interval_square (hn : 1 ≤ n) (he : E ⊆ range (n + 1)) (hd : 0 ≤ D)
    (hw : Windows n E v D) : (∑ p ∈ E, (v p) ^ 2) ≤ 20 * Real.sqrt n * D ^ 2 := by
  rw [← energy_extend he]
  exact sqrt_bound (boxed he) hn (short_windows he hd hw _)

/-- At least one short - step progression sees the stated fraction of the energy.
No assumption that entries are nonzero, indicators, or signs. -/
theorem exists_progression (hn : 1 ≤ n) (he : E ⊆ range (n + 1)) (v : ℕ → ℝ) :
    ∃ l u q r : ℕ, l ≤ u ∧ u ≤ n ∧ 0 < q ∧ q < 2 * (Nat.sqrt n + 1) ∧ r < q ∧
      (∑ p ∈ E, (v p) ^ 2) ≤
        20 * Real.sqrt n * (∑ p ∈ E ∩ clipped l u q r, v p) ^ 2 := by
  let m := 2 * length n
  let S := (range (n + 1) ×ˢ range (n + 1) ×ˢ range m ×ˢ range m).filter
    (fun t => t.1 ≤ t.2.1 ∧ 0 < t.2.2.1 ∧ t.2.2.2 < t.2.2.1)
  let A (t : ℕ × ℕ × ℕ × ℕ) :=
    |∑ p ∈ E ∩ clipped t.1 t.2.1 t.2.2.1 t.2.2.2, v p|
  have hm : 1 < m := by unfold m length; omega
  have h0 : (0, 0, 1, 0) ∈ S := by simp [S, hm, show 0 < m by omega]
  obtain ⟨⟨l, u, q, r⟩, hmem, hmax⟩ := exists_max_image S A ⟨_, h0⟩
  simp only [S, mem_filter, mem_product, mem_range] at hmem
  obtain ⟨⟨_, hu, hq, _⟩, hlu, hpos, hr⟩ := hmem
  refine ⟨l, u, q, r, hlu, by omega, hpos, hq, hr, ?_⟩
  have bound : Windows n E v (A (l, u, q, r)) := by
    intro a b w s hab hbn hw hw' hs
    apply hmax (a, b, w, s)
    simp only [S, mem_filter, mem_product, mem_range]
    change w < m at hw'
    omega
  have ht := interval_square hn he (abs_nonneg _) bound
  simpa only [A, sq_abs] using ht

/-- The signed case has the number of colored points on the left. -/
theorem exists_discrepancy (hn : 1 ≤ n) (he : E ⊆ range (n + 1))
    (hv : ∀ p ∈ E, |v p|=1) :
    ∃ l u q r : ℕ, l ≤ u ∧ u ≤ n ∧ 0 < q ∧ q < 2 * (Nat.sqrt n + 1) ∧ r < q ∧
      (E.card : ℝ) ≤ 20 * Real.sqrt n * (∑ p ∈ E ∩ clipped l u q r, v p) ^ 2 := by
  have ht : (∑ p ∈ E, (v p) ^ 2) = E.card := by
    calc
      _ = ∑ _p ∈ E, (1 : ℝ) := by
        apply sum_congr rfl
        intro p hp
        rw [← sq_abs, hv p hp, one_pow]
      _ = _ := by simp
  have e := exists_progression hn he v
  rwa [ht] at e

end GoldbachCircleToolkit.ShortAP
end
