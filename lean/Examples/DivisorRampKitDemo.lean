/-
Copyright (c) 2026 SpCoGov. Released under Apache 2.0.
-/
import GoldbachCircleToolkit.DivisorRampKit

namespace GoldbachCircleToolkit.DivisorRamp

/-- A nonzero central value with at least three nonnegative steps requires
even length and strict inequalities against the complementary sums. -/
theorem midpointObstructionDemo (s : List ℝ) (hs : 3 ≤ s.length)
    (h : ∀ x ∈ s, 0 ≤ x) (hne : kernel s (s.sum / 2) ≠ 0) :
    Even s.length ∧ ∀ x ∈ s, 2*x < s.sum := by
  constructor
  · by_contra hn
    exact hne (kernel_odd_midpoint s (by omega) (Nat.not_even_iff_odd.mp hn))
  · intro x hx
    by_contra! hlarge
    let t := s.erase x
    have hp : s.Perm (x :: t) := List.perm_cons_erase hx
    have hsum : s.sum = x + t.sum := by rw [hp.sum_eq, List.sum_cons]
    have hlen : s.length = t.length + 1 := hp.length_eq
    have hn : ∀ a ∈ t, 0 ≤ a := by
      intro a ha
      exact h a (hp.mem_iff.mpr (List.mem_cons_of_mem _ ha))
    apply hne
    unfold kernel
    rw [diff_perm _ hp, hp.sum_eq]
    exact kernel_dominant x t (by omega) hn (by linarith)

end GoldbachCircleToolkit.DivisorRamp
