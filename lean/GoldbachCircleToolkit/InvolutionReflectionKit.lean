/-
Copyright (c) 2026 StudyingFather. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StudyingFather
-/
import Mathlib

/-!
# Fixed points of an involution exchanging two generators

Suppose that a pair of involutions has only constant common invariant Boolean
colorings. If an involution exchanges the pair by conjugation, its fixed set
contains at most two points. The theorem `fixed_points_eq_pair` identifies
the entire set once two distinct fixed points are known.

The proof follows the orbit of a fixed point under the product of the
reflection and one generator. It uses no finiteness assumption.

This is an original formalization for the toolkit.
-/

namespace GoldbachCircleToolkit.InvolutionReflection

open Function

variable {V : Type*}

/-- The two maps have no nonconstant common invariant Boolean coloring. -/
def Connected (a b : V → V) : Prop :=
  ∀ c : V → Bool, (∀ x, c (a x) = c x) → (∀ x, c (b x) = c x) →
    ∀ x y, c x = c y

/-- Iterating a reversible map moves a reflection equally far in the opposite direction. -/
theorem iterate_reflection (g s : V → V) (gs : ∀ u, g (s (g u)) = s u)
    (n : ℕ) (x : V) : g^[n] (s (g^[n] x)) = s x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply' g n x, gs, ih]

/-- A first visit to a fixed point occurs no later than any positive visit
to a fixed point, provided the starting point is fixed. -/
theorem first_visit_le (g s : V → V) (gs : ∀ u, g (s (g u)) = s u)
    (gi : Injective g) (x : V) (sx : s x = x)
    (i j : ℕ) (si : s (g^[i] x) = g^[i] x) (sj : s (g^[j] x) = g^[j] x)
    (pi : 0 < i) (minj : ∀ t, g^[t] x = g^[j] x → j ≤ t) : j ≤ i := by
  have hi : g^[i+i] x = x := by
    rw [iterate_add_apply, ← si, iterate_reflection g s gs, sx]
  have hj : g^[j] (g^[j] x) = x := by
    rw [← sj, iterate_reflection g s gs, sx]
  by_cases h : i+i ≤ j
  · have ht : g^[j-(i+i)] x = g^[j] x := by
      calc
        _ = g^[j-(i+i)] (g^[i+i] x) := by rw [hi]
        _ = _ := by rw [← iterate_add_apply, Nat.sub_add_cancel h]
    have := minj _ ht
    omega
  · have ht : g^[i+i-j] x = g^[j] x := by
      apply gi.iterate j
      rw [← iterate_add_apply, Nat.add_sub_of_le (by omega : j ≤ i+i), hi, hj]
    have := minj _ ht
    omega

/-- An involution exchanging the two generators of a connected action
cannot fix three distinct points. The type may be infinite. -/
theorem not_connected_of_three_fixed (a b s : V → V) (ha : Involutive a)
    (hs : Involutive s) (hb : ∀ u, b u = s (a (s u)))
    (x y z : V) (sx : s x = x) (sy : s y = y) (sz : s z = z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ¬Connected a b := by
  classical
  intro hc
  let g := s ∘ a
  have gi : Injective g := hs.injective.comp ha.injective
  have gs (u : V) : g (s (g u)) = s u := by
    simp only [g, comp_apply, hs _, ha _]
  -- Close the forward orbit of x under reflection.
  let P := fun u => ∃ n : ℕ, g^[n] x = u ∨ g^[n] x = s u
  have px : P x := ⟨0, Or.inl rfl⟩
  have sp (u : V) (h : P u) : P (s u) := by
    obtain ⟨n, h⟩ := h
    exact ⟨n, by rw [hs u]; exact h.symm⟩
  have gp (u : V) (h : P u) : P (g u) := by
    rcases h with ⟨n,h|h⟩
    · exact ⟨n+1, Or.inl (by rw [iterate_succ_apply', h])⟩
    · have e : u = s (g^[n] x) := by rw [h, hs u]
      cases n with
      | zero =>
        have ex : u = x := by simpa only [iterate_zero, id_eq, sx] using e
        exact ⟨1, Or.inl (by rw [ex, iterate_one])⟩
      | succ n =>
        exact ⟨n, Or.inr (by rw [e, iterate_succ_apply', gs, hs _])⟩
  have ap (u : V) (h : P u) : P (a u) := by
    have m := sp _ (gp _ h)
    simpa only [g, comp_apply, hs _] using m
  have sb (u : V) : P (s u) ↔ P u :=
    ⟨fun h => by simpa only [hs u] using sp _ h, sp u⟩
  have ab (u : V) : P (a u) ↔ P u :=
    ⟨fun h => by simpa only [ha u] using ap _ h, ap u⟩
  have reach (u : V) (hu : s u = u) : ∃ n : ℕ, g^[n] x = u := by
    have eq := hc (fun v => decide (P v))
      (fun v => by simp only [ab v]) (fun v => by simp only [hb, sb, ab]) u x
    have pu : P u := of_decide_eq_true (eq.trans (decide_eq_true px))
    simpa only [P,hu,or_self] using pu
  -- The first positive visits to y and z must coincide.
  let i := Nat.find (reach y sy)
  let j := Nat.find (reach z sz)
  have ei : g^[i] x = y := Nat.find_spec (reach y sy)
  have ej : g^[j] x = z := Nat.find_spec (reach z sz)
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro e; rw [e] at ei; exact xy ei)
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro e; rw [e] at ej; exact xz ej)
  have si : s (g^[i] x) = g^[i] x := by rw [ei, sy]
  have sj : s (g^[j] x) = g^[j] x := by rw [ej, sz]
  have e1 := first_visit_le g s gs gi x sx i j si sj ip
    (fun _ h => Nat.find_min' (reach z sz) (h.trans ej))
  have e2 := first_visit_le g s gs gi x sx j i sj si jp
    (fun _ h => Nat.find_min' (reach y sy) (h.trans ei))
  rw [Nat.le_antisymm e1 e2] at ej
  exact yz (ei.symm.trans ej)


/-- Two distinct fixed points exhaust the fixed set under the connectivity hypothesis. -/
theorem fixed_points_eq_pair {a b s : V → V} (ha : Involutive a)
    (hs : Involutive s) (exchange : ∀ u, b u = s (a (s u)))
    (hc : Connected a b) {x y : V} (hx : s x = x) (hy : s y = y) (hxy : x ≠ y) :
    fixedPoints s = {x, y} := by
  ext z
  change s z = z ↔ z ∈ ({x, y} : Set V)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases zx : z = x
    · exact Or.inl zx
    by_cases zy : z = y
    · exact Or.inr zy
    exact (not_connected_of_three_fixed a b s ha hs exchange x y z hx hy hz hxy
      (Ne.symm zx) (Ne.symm zy) hc).elim
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

end GoldbachCircleToolkit.InvolutionReflection
