/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

open Finset

/-!
# Ramsey's theorem for triangles

A red/blue coloring of the edges of the complete graph on `Fin n` is represented by a
symmetric function `c : Fin n → Fin n → Bool`. A monochromatic triangle is a triple of
distinct vertices whose three mutual edges have the same color.

The module proves `R(3,3) = 6`: every symmetric coloring of `K₆` has a monochromatic
triangle (`exists_mono_triangle_six`), while the five-cycle coloring
(`fiveCycleColoring`, red on the cycle and blue on the diagonals) has no monochromatic
triangle (`fiveCycleColoring_no_mono`). The proof of the first statement uses the
pigeonhole principle on the five edges incident to a vertex and a short case analysis
on the triangle formed by three equally colored neighbors.

*References:*
- [Wikipedia: Ramsey's theorem](https://en.wikipedia.org/wiki/Ramsey's_theorem)
- [Wikipedia: Ramsey theory](https://en.wikipedia.org/wiki/Ramsey_theory)
-/

namespace GoldbachCircleToolkit.RamseyThreeThree

/-- A red/blue coloring of the ordered pairs of vertices, with `true` for red. -/
abbrev Coloring (n : ℕ) := Fin n → Fin n → Bool

/-- A coloring is symmetric when it does not depend on the order of the two endpoints. -/
abbrev SymmetricColoring {n : ℕ} (c : Coloring n) : Prop := ∀ i j, c i j = c j i

/-- There is a monochromatic triangle: three distinct vertices whose three mutual edges
all have the same color. -/
abbrev HasMonoTriangle {n : ℕ} (c : Coloring n) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c i j = c i k ∧ c i k = c j k

/-- Among five booleans there are three equal ones, and their indices form a
three-element set. -/
private lemma three_of_five (f : Fin 5 → Bool) :
    ∃ T : Finset (Fin 5), T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, f i = f j := by
  classical
  have hcard : (Finset.univ : Finset Bool).card • 2 < (Finset.univ : Finset (Fin 5)).card := by
    decide
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 5))) (t := (Finset.univ : Finset Bool)) (f := f)
    (by intro a _; exact Finset.mem_univ _) hcard
  have h3 : 3 ≤ (Finset.univ.filter fun x : Fin 5 => f x = y).card := Nat.succ_le_of_lt hy
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  refine ⟨T, hTcard, ?_⟩
  intro a ha b hb
  have ha' : f a = y := by simpa using hTsub ha
  have hb' : f b = y := by simpa using hTsub hb
  rw [ha', hb']

/-- Two booleans different from a third one are equal. -/
private lemma bool_eq_of_ne {a b y : Bool} (ha : a ≠ y) (hb : b ≠ y) : a = b := by
  cases a <;> cases b <;> cases y <;> simp_all

/-- Every symmetric red/blue coloring of the edges of `K₆` has a monochromatic triangle. -/
theorem exists_mono_triangle_six (c : Coloring 6) (hc : SymmetricColoring c) :
    HasMonoTriangle c := by
  classical
  let f : Fin 5 → Bool := fun j => c 0 j.succ
  obtain ⟨T, hTcard, hTcol⟩ := three_of_five f
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hTcard
  let A : Fin 6 := a.succ
  let B : Fin 6 := b.succ
  let D : Fin 6 := d.succ
  let y : Bool := f a
  have h0A : c 0 A = y := rfl
  have h0B : c 0 B = y := by
    have h := hTcol a (by simp) b (by simp)
    simpa [y, f, B] using h.symm
  have h0D : c 0 D = y := by
    have h := hTcol a (by simp) d (by simp)
    simpa [y, f, D] using h.symm
  have hABne : A ≠ B := by
    intro h
    exact hab (Fin.succ_injective 5 h)
  have hADne : A ≠ D := by
    intro h
    exact had (Fin.succ_injective 5 h)
  have hBDne : B ≠ D := by
    intro h
    exact hbd (Fin.succ_injective 5 h)
  have h0A_ne : (0 : Fin 6) ≠ A := (Fin.succ_ne_zero a).symm
  have h0B_ne : (0 : Fin 6) ≠ B := (Fin.succ_ne_zero b).symm
  have h0D_ne : (0 : Fin 6) ≠ D := (Fin.succ_ne_zero d).symm
  by_cases hABcolor : c A B = y
  · refine ⟨A, 0, B, h0A_ne.symm, hABne, h0B_ne, ?_, ?_⟩
    · simp [hc A 0, h0A, hABcolor]
    · simp [hABcolor, h0B]
  by_cases hADcolor : c A D = y
  · refine ⟨A, 0, D, h0A_ne.symm, hADne, h0D_ne, ?_, ?_⟩
    · simp [hc A 0, h0A, hADcolor]
    · simp [hADcolor, h0D]
  by_cases hBDcolor : c B D = y
  · refine ⟨B, 0, D, h0B_ne.symm, hBDne, h0D_ne, ?_, ?_⟩
    · simp [hc B 0, h0B, hBDcolor]
    · simp [hBDcolor, h0D]
  refine ⟨A, B, D, hABne, hADne, hBDne, ?_, ?_⟩
  · exact bool_eq_of_ne hABcolor hADcolor
  · exact bool_eq_of_ne hADcolor hBDcolor

/-- The edges of the 5-cycle `0-1-2-3-4-0` are red and the diagonals are blue. -/
def fiveCycleColoring : Coloring 5 := fun i j =>
  if i < j then (j.val - i.val = 1 ∨ j.val - i.val = 4)
  else if j < i then (i.val - j.val = 1 ∨ i.val - j.val = 4)
  else false

theorem fiveCycleColoring_symmetric : SymmetricColoring fiveCycleColoring := by
  decide

theorem fiveCycleColoring_no_mono : ¬ HasMonoTriangle fiveCycleColoring := by
  decide

/-- `R(3,3) = 6`: every red/blue coloring of the edges of `K₆` has a monochromatic
triangle, while `K₅` admits a coloring without one. -/
theorem ramsey_three_three :
    (∀ c : Coloring 6, SymmetricColoring c → HasMonoTriangle c) ∧
      ∃ c : Coloring 5, SymmetricColoring c ∧ ¬ HasMonoTriangle c :=
  ⟨fun c hc => exists_mono_triangle_six c hc,
    ⟨fiveCycleColoring, fiveCycleColoring_symmetric, fiveCycleColoring_no_mono⟩⟩

end GoldbachCircleToolkit.RamseyThreeThree
