/-
Copyright (c) 2026 Dts0 and TsumiKazu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.MeshCeilingKit

/-!
# Worked examples for `MeshCeilingKit`

The first theorem is an end-to-end call to the weighted staircase sandwich.
The second exposes the ceiling-counting identity used inside it.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.MeshCeiling

/-- A two-sided error of at most one mesh width for any nonnegative weighted
finite family whose products fit in `M` mesh cells. -/
theorem meshCeilingDemo (n M : ℕ) (S : Finset (Fin n)) (x y w : Fin n → ℝ) (h : ℝ)
    (hh : 0 < h)
    (hb : ∀ i ∈ S, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ w i ∧ x i * y i ≤ (M : ℝ) * h) :
    0 ≤ h * (∑ m ∈ Finset.range M,
          ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        - ∑ i ∈ S, w i * (x i * y i)
      ∧ h * (∑ m ∈ Finset.range M,
          ∑ i ∈ S.filter (fun i => (m : ℝ) * h < x i * y i), w i)
        - ∑ i ∈ S, w i * (x i * y i) ≤ h * ∑ i ∈ S, w i :=
  mesh_ceiling_sandwich n M S x y w h hh hb

/-- The number of exceeded mesh levels is the ceiling of `t / h`. -/
theorem meshCeilingCountingDemo (M : ℕ) (t h : ℝ) (hh : 0 < h) (ht0 : 0 ≤ t)
    (htM : t ≤ (M : ℝ) * h) :
    ((Finset.range M).filter (fun m : ℕ => (m : ℝ) * h < t)).card = Nat.ceil (t / h) :=
  card_filter_lt M t h hh ht0 htM

end GoldbachCircleToolkitExamples
