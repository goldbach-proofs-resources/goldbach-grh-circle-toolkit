/-
Explicit long-cycle data for the `Φ₃`-sigma-graph (pure Mathlib).

The `Φ₃`-sigma-graph has an edge `a → b` exactly when `b` is a prime divisor of
`Φ₃(a) = a² + a + 1`.  This module records three concrete long cycles found by exhaustive
search: the mixed 4-cycle `3 → 13 → 61 → 97 → 3` (it contains the prime `3`), the unique
pure 5-cycle below `10⁷`, `151 → 1093 → 398581 → 1621 → 9631 → 151`, and the smallest pure
6-cycle, `7 → 19 → 127 → 5419 → 1009 → 9181 → 7` (a cycle is *pure* when every vertex is a
prime `≠ 3`, which for a `Φ₃`-cycle is the same as being `≡ 1 (mod 3)`).  Together with the
data it records the two structural facts that make it usable: a one-step rotation of a cycle
is again a cycle (`rotate_mem_preserves`), and some cycle exists unconditionally
(`exists_isCycle`, a witness for the existence statements of
`GoldbachCircleToolkit.SigmaCycleKit`).

The graph vocabulary is deliberately *not* redefined here: `phi3`, `edge`, `rotate` and
`isCycle` are the definitions of `GoldbachCircleToolkit.SigmaCycleKit`, imported and reused as
they are, so this module adds only the concrete instances and the rotation/existence results.

Mathematical source: a finite exhaustive search over the primes `≡ 1 (mod 3)` below `10⁷`.
The cycle data are not taken on faith: every primality and divisibility claim in the vertex
lists is re-checked by the kernel (`norm_num` primality certificates), so the three theorems
are proved, not asserted.

Attribution: adapted (not an independent rewrite) from the workspace-local platform
formalisation of the same long-cycle data (Apache-2.0, `goldbach-proofs`; see the repository
`LICENSE`).  No platform-specific hypothesis (perfectness, Euler form, a special prime, …) is
used anywhere, and no third-party source file is copied; full attribution lives in
`docs/attribution.d/LongSigmaCycleKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.SigmaCycleKit

namespace GoldbachCircleToolkit.LongSigmaCycleKit

open GoldbachCircleToolkit

open GoldbachCircleToolkit.SigmaCycleKit

/-! ## Rotation of the consecutive-pair list

`isCycle l` constrains the pairs of `l.zip (rotate l)`.  For the rotation-preservation lemma we
need that the same pairs constrain a rotated list, so we compare the two consecutive-pair
lists explicitly. -/

/-- One-step left rotation of an arbitrary list: the generic analogue of
`SigmaCycleKit.rotate`, used only on lists of pairs. -/
private def rotateOne {α : Type*} : List α → List α
  | [] => []
  | a :: as => as ++ [a]

/-- A member of the one-step rotation of a list is a member of the list. -/
private lemma mem_rotateOne {α : Type*} {l : List α} {e : α} (h : e ∈ rotateOne l) :
    e ∈ l := by
  cases l with
  | nil => exact absurd h (by simp [rotateOne])
  | cons a as =>
      simp only [rotateOne, List.mem_append, List.mem_cons] at h ⊢
      tauto

/-- Consecutive pairs of `x :: t ++ [a]` against the rotated list `t ++ [a] ++ [y]`: dropping
the head of the first list and the last of the second list leaves the same pair pattern, with
the closing pair `(a, y)` appended at the end. -/
private lemma zip_cons_append_snoc (t : List ℕ) (a : ℕ) :
    ∀ x y : ℕ,
      (x :: (t ++ [a])).zip ((t ++ [a]) ++ [y]) = ((x :: t).zip (t ++ [a])) ++ [(a, y)] := by
  induction t with
  | nil =>
      intro x y
      simp
  | cons c t ih =>
      intro x y
      simpa only [List.cons_append, List.zip_cons_cons] using
        congrArg (List.cons (x, c)) (ih c y)

/-- The consecutive-pair list of a rotated cycle is the one-step rotation of the
consecutive-pair list of the original cycle. -/
private lemma zip_rotate_rotate (l : List ℕ) :
    (rotate l).zip (rotate (rotate l)) = rotateOne (l.zip (rotate l)) := by
  rcases l with - | ⟨a, as⟩
  · rfl
  · cases as with
    | nil => rfl
    | cons b t => exact zip_cons_append_snoc t a b b

/-! ## The explicit long cycles -/

/-- The mixed 4-cycle `3 → 13 → 61 → 97 → 3` of the `Φ₃`-sigma-graph (it contains the prime
`3`; no pure 4-cycle exists below `10⁷`). -/
theorem fourCycle_3_13_61_97 : SigmaCycleKit.isCycle [3, 13, 61, 97] := by
  unfold SigmaCycleKit.isCycle
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    simp [SigmaCycleKit.rotate] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num [SigmaCycleKit.edge, SigmaCycleKit.phi3]

/-- The unique pure 5-cycle below `10⁷`:
`151 → 1093 → 398581 → 1621 → 9631 → 151`. -/
theorem fiveCycle_151_1093_398581_1621_9631 :
    SigmaCycleKit.isCycle [151, 1093, 398581, 1621, 9631] := by
  unfold SigmaCycleKit.isCycle
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    simp [SigmaCycleKit.rotate] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SigmaCycleKit.edge, SigmaCycleKit.phi3]

/-- The smallest pure 6-cycle: `7 → 19 → 127 → 5419 → 1009 → 9181 → 7`. -/
theorem sixCycle_7_19_127_5419_1009_9181 :
    SigmaCycleKit.isCycle [7, 19, 127, 5419, 1009, 9181] := by
  unfold SigmaCycleKit.isCycle
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    simp [SigmaCycleKit.rotate] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SigmaCycleKit.edge, SigmaCycleKit.phi3]

/-! ## Rotation and existence -/

/-- A one-step rotation of a `Φ₃`-cycle is again a `Φ₃`-cycle: rotation keeps the entries,
their distinctness and primality, and cyclically shifts the consecutive pairs. -/
lemma rotate_mem_preserves {l : List ℕ} (h : SigmaCycleKit.isCycle l) :
    SigmaCycleKit.isCycle (SigmaCycleKit.rotate l) := by
  obtain ⟨hlen, hnodup, hprime, hedges⟩ := h
  have hrot : SigmaCycleKit.rotate l ~r l := by
    rcases l with - | ⟨a, as⟩
    · exact List.IsRotated.refl []
    · exact List.isRotated_concat a as
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrot.perm.length_eq]
    exact hlen
  · exact hrot.nodup_iff.mpr hnodup
  · intro x hx
    exact hprime x (hrot.mem_iff.mp hx)
  · intro e he
    rw [zip_rotate_rotate] at he
    exact hedges e (mem_rotateOne he)

/-- Some `Φ₃`-cycle exists: the explicit 4-cycle is an unconditional witness, so the
existence statements of `GoldbachCircleToolkit.SigmaCycleKit` (`exists_cycle_of_periodic`,
`closed_set_has_cycle`) are not vacuous. -/
lemma exists_isCycle : ∃ l : List ℕ, SigmaCycleKit.isCycle l :=
  ⟨[3, 13, 61, 97], fourCycle_3_13_61_97⟩

end GoldbachCircleToolkit.LongSigmaCycleKit
