/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.TwoDirTriangleSamplingKit

/-!
# Worked examples for `TwoDirTriangleSamplingKit`

End-to-end instantiation of `two_dir_two_scale_gain` on the canonical uniform product
space `Ω = Bool × Fin (2 * h)` for arbitrary `0 < h`, parent slice success `a`, and
triangle grid function `g : ℕ → ℕ → ℝ` taking values in `[0, 1]`.
-/

namespace GoldbachCircleToolkitExamples

open Finset
open scoped BigOperators
open GoldbachCircleToolkit.TwoDirTriangleSampling

/-- Canonical uniform two-direction, two-scale triangle sampling on `Bool × Fin (2 * h)`
    achieves the explicit extraction gain `m + m * (1 - m)^2 / 5000 ≤ T`. -/
theorem twoDirTriangleSamplingDemo (h : ℕ) (hh : 0 < h)
    (a : Bool × Fin (2 * h) → ℝ)
    (ha0 : ∀ ω, 0 ≤ a ω) (ha1 : ∀ ω, a ω ≤ 1)
    (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ i j, i + j < 2 * h → 0 ≤ g i j)
    (hg1 : ∀ i j, i + j < 2 * h → g i j ≤ 1) :
    let S : Finset (Bool × Fin (2 * h)) := univ
    let w : Bool × Fin (2 * h) → ℝ := fun _ => 1 / (2 * ((2 * h : ℕ) : ℝ))
    let b : Bool × Fin (2 * h) → ℝ :=
      fun ω => if ω.1 then colMean h g ω.2.val else rowMean h g ω.2.val
    let q : Bool × Fin (2 * h) → ℝ :=
      fun ω => if ω.1 then colBias h g ω.2.val else rowBias h g ω.2.val
    let u : ℝ := ∑ ω ∈ S, w ω * a ω
    let u' : ℝ := ∑ ω ∈ S, w ω * b ω
    let m : ℝ := min u u'
    let T : ℝ := u + (1 / 2) * (∑ ω ∈ S, w ω * ((1 - a ω) * b ω)) +
                     (1 / 2) * (∑ ω ∈ S, w ω * ((1 - a ω) * q ω))
    min m ((1 - m) ^ 2) ≤ 4648 * (T - m) ∧ m + m * (1 - m) ^ 2 / 5000 ≤ T := by
  have hN : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : (2 * ((2 * h : ℕ) : ℝ)) ≠ 0 := by positivity
  refine two_dir_two_scale_gain (univ : Finset (Bool × Fin (2 * h)))
    (fun _ => 1 / (2 * ((2 * h : ℕ) : ℝ)))
    (fun _ _ => by positivity) ?_ h hh Prod.fst (fun ω => ω.2.val)
    a (fun ω _ => ha0 ω) (fun ω _ => ha1 ω) g hg0 hg1 ?_ (fun ω _ => ω.2.isLt)
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [h2N]
  · intro d s hs
    have hfilt : (univ : Finset (Bool × Fin (2 * h))).filter
        (fun ω => ω.1 = d ∧ ω.2.val = s) = {(d, ⟨s, hs⟩)} := by
      ext ⟨d', s'⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    rw [hfilt, sum_singleton]

end GoldbachCircleToolkitExamples
