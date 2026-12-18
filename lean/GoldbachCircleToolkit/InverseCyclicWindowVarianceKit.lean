/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia

Adapted from `goldbach-proofs` `lean/Conjectures/Goldbach/InverseCyclicWindowVariance.lean`
(commit 21c9434b4, Apache-2.0): namespace and theorem names changed, helpers exposed.
-/
import Mathlib

/-!
# InverseCyclicWindowVarianceKit

Exact cyclic-window variance identities for subsets of `Finset.range n`.

For a window length `H` with `2 * H ≤ n`, an anchor `a < n` and `y < n`, the cyclic
window condition is `(a + n - y) % n < H`.  Over a full cycle of `n` positions:

* `cyc_res` : `(a + n - y) % n + y = a ∨ (a + n - y) % n + y = a + n`
* `cyc_one` : a single window hits exactly `H` positions
* `cyc_pair` : two windows `a, b` overlap in `H - min (dist a b) (n - dist a b)` positions

The main theorem packages the resulting exact variance `V i` of the window counts `B i`
and the weighted Cauchy–Schwarz inequality

`∑ y ∈ range n, (∑ i, |B i y - M i|)^2 ≤ (∑ i, w i) * ∑ i, (V i + n * (μ i - M i)^2) / w i`.

Pure Mathlib.
-/

open Finset

namespace GoldbachCircleToolkit.InverseCyclicWindow

/-- Cyclic remainder identity: for `a, y < n`, the shifted residue either returns `a`
    or `a + n` after adding `y`. -/
theorem cyc_res {n a y : ℕ} (ha : a < n) (hy : y < n) :
    (a+n-y) % n+y = a ∨ (a+n-y) % n+y = a+n := by
  by_cases h : y ≤ a
  · left
    rw [show a+n-y = a-y+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A single cyclic window of length `H` hits exactly `H` positions. -/
theorem cyc_one {n a H : ℕ} (ha : a < n) (hh : H ≤ n) :
    ((range n).filter (fun y => (a+n-y) % n < H)).card = H := by
  conv_rhs => rw [← card_range H]
  refine card_bij' (fun y _ => (a+n-y) % n) (fun y _ => (a+n-y) % n)
    (fun _ hy => mem_range.mpr (mem_filter.mp hy).2) ?_ ?_ ?_
  · intro y hy
    have hu := mem_range.mp hy
    have he := cyc_res ha (hu.trans_le hh)
    have hr := Nat.mod_lt (a+n-y) (show 0<n by omega)
    have he' := cyc_res ha hr
    have hr' := Nat.mod_lt (a+n-(a+n-y) % n) (show 0<n by omega)
    exact mem_filter.mpr ⟨mem_range.mpr hr,by omega⟩
  · intro y hy
    have he := cyc_res ha (mem_range.mp (mem_filter.mp hy).1)
    have hr := Nat.mod_lt (a+n-y) (show 0<n by omega)
    have he' := cyc_res ha hr
    have hr' := Nat.mod_lt (a+n-(a+n-y) % n) (show 0<n by omega)
    have := mem_range.mp (mem_filter.mp hy).1
    omega
  · intro y hy
    have hu := mem_range.mp hy
    have he := cyc_res ha (hu.trans_le hh)
    have hr := Nat.mod_lt (a+n-y) (show 0<n by omega)
    have he' := cyc_res ha hr
    have hr' := Nat.mod_lt (a+n-(a+n-y) % n) (show 0<n by omega)
    omega

/-- Two cyclic windows of length `H` (with `2 * H ≤ n`) overlap in
    `H - min (Nat.dist a b) (n - Nat.dist a b)` positions. -/
theorem cyc_pair {n a b H : ℕ} (ha : a < n) (hb : b < n) (hh : 2*H ≤ n) :
    ((range n).filter (fun y => (a+n-y) % n < H ∧ (b+n-y) % n < H)).card =
      H - min (Nat.dist a b) (n-Nat.dist a b) := by
  let D := min (Nat.dist a b) (n-Nat.dist a b)
  have aux (u v : ℕ) (hu : u < n) (hv : v < n) (hd : u+D=v ∨ u+D=v+n) (hd' : 2*D≤n) :
      ((range n).filter (fun y => (u+n-y) % n < H ∧ (v+n-y) % n < H)).card = H-D := by
    rw [← cyc_one hu (show H-D ≤ n by omega)]
    congr 1
    apply filter_congr
    intro y hy
    have hy' := mem_range.mp hy
    have e := cyc_res hu hy'
    have e' := cyc_res hv hy'
    have r := Nat.mod_lt (u+n-y) (show 0 < n by omega)
    have s := Nat.mod_lt (v+n-y) (show 0 < n by omega)
    omega
  have hd : 2*D ≤ n := by unfold D Nat.dist; omega
  by_cases h : a+D=b ∨ a+D=b+n
  · exact aux a b ha hb h hd
  · have e := aux b a hb ha (by unfold D Nat.dist at *; omega) hd
    refine Eq.trans ?_ e
    congr 1
    exact filter_congr (fun _ _ => and_comm)

/-- Exact cyclic-window variance identity and the weighted positive-definiteness
    (Cauchy–Schwarz) aggregation for several window families. -/
theorem inverseCyclicWindowVariance :
    ∀ n H r : ℕ, 0 < n → 2*H ≤ n →
    ∀ A : Fin r → Finset ℕ, (∀ i, A i ⊆ Finset.range n) →
    ∀ w M : Fin r → ℝ, (∀ i, 0 < w i) →
    let B := fun (i : Fin r) (y : ℕ) =>
      (((A i).filter fun a => (a+n-y) % n < H).card : ℝ)
    let μ := fun i => (H:ℝ)*(A i).card/n
    let V := fun i => (∑ a ∈ A i, ∑ b ∈ A i,
      ((H - min (Nat.dist a b) (n-Nat.dist a b) : ℕ) : ℝ)) - (n:ℝ)*(μ i)^2
    (∀ i, (∑ y ∈ Finset.range n, (B i y-μ i)^2) = V i) ∧
    (∑ y ∈ Finset.range n, (∑ i, |B i y-M i|)^2) ≤
      (∑ i, w i) * ∑ i, (V i + n*(μ i-M i)^2)/w i := by
  classical
  intro n H r hn hh A ha w M hw B μ V
  let f (a y : ℕ) : ℝ := if (a+n-y) % n < H then 1 else 0
  have bf (i y) : B i y = ∑ a ∈ A i, f a y := by
    simp [B, f]
  have h1 (i) : ∑ y ∈ range n, B i y = n*μ i := by
    simp_rw [bf]
    rw [sum_comm]
    have e (a) (h : a ∈ A i) : ∑ y ∈ range n, f a y = (H:ℝ) := by
      simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        cyc_one (mem_range.mp (ha i h)) (show H ≤ n by omega)]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    unfold μ
    field_simp
  have h2 (i) : ∑ y ∈ range n, B i y ^ 2 =
      ∑ a ∈ A i, ∑ b ∈ A i, ((H - min (Nat.dist a b) (n-Nat.dist a b) : ℕ) : ℝ) := by
    simp only [bf, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a h => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have e (y : ℕ) : f a y * f b y =
        if (a+n-y) % n < H ∧ (b+n-y) % n < H then (1:ℝ) else 0 := by
      unfold f
      split_ifs <;> simp <;> grind
    simp_rw [show ∀ y, f b y * f a y = f a y * f b y from fun _ => mul_comm _ _]
    simp only [e, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      cyc_pair (mem_range.mp (ha i h)) (mem_range.mp (ha i hb)) hh]
  have h3 (i) (z : ℝ) : (∑ y ∈ range n, (B i y-z)^2) = V i + n*(μ i-z)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      nsmul_eq_mul, card_range, h1, h2, V]
    ring
  refine ⟨fun i => by simpa using h3 i (μ i), ?_⟩
  calc
    _ ≤ ∑ y ∈ range n, (∑ i, w i) * ∑ i, (B i y-M i)^2/w i := by
      refine sum_le_sum fun y _ => ?_
      have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i))
        (fun i => |B i y-M i| / Real.sqrt (w i))
      simpa only [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw _)).ne', div_pow,
        Real.sq_sqrt (hw _).le, sq_abs] using h
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [← sum_div, h3]

end GoldbachCircleToolkit.InverseCyclicWindow
