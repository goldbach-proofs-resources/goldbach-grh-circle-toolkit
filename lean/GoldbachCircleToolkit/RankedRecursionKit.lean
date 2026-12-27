/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate

/-! Local finite expansions on a graph with finitely many children at each vertex.
Edge labels multiply on the left. No global bound on the ranks is required. -/
namespace GoldbachCircleToolkit.RankedRecursion

open Finset
variable {ι R : Type*} [Semiring R] (child : ι → Finset ι) (a : ι → ι → R)

/-- One weighted propagation step along directed edges. -/
def pull (v : ι → R) (x : ι) : R :=
  ∑ y ∈ child x, a x y * v y

private theorem iterate_step (f g : ι → R) (hf : ∀ x, f x = g x + pull child a f x)
    (n : ℕ) (x : ι) :
    (pull child a)^[n] f x =
      (pull child a)^[n] g x + (pull child a)^[n + 1] f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    change (∑ y ∈ child x, a x y * ((pull child a)^[n] f y)) = _
    simp_rw [ih, mul_add, sum_add_distrib]
    rfl

/-- The expansion with the exact unexpanded response at depth n. -/
theorem expand (f g : ι → R) (hf : ∀ x, f x = g x + pull child a f x)
    (n : ℕ) (x : ι) :
    f x = (∑ i ∈ range n, (pull child a)^[i] g x) + (pull child a)^[n] f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, ← iterate_step child a f g hf n x]
    exact ih

/-- A strictly descending natural rank annihilates the propagated tail at each root. -/
theorem tail_zero (r : ι → ℕ) (hr : ∀ x, ∀ y ∈ child x, r y < r x)
    (v : ι → R) (n : ℕ) (x : ι) (hx : r x < n) :
    (pull child a)^[n] v x = 0 := by
  induction n generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply', pull]
    refine sum_eq_zero fun y hy => ?_
    rw [ih y (lt_of_lt_of_le (hr x y hy) (Nat.le_of_lt_succ hx)), mul_zero]

/-- Evaluate a solution from the source and a rank function, even on infinite graphs. -/
theorem expand_rank (r : ι → ℕ) (hr : ∀ x, ∀ y ∈ child x, r y < r x)
    (f g : ι → R) (hf : ∀ x, f x = g x + pull child a f x) (x : ι) :
    f x = ∑ i ∈ range (r x + 1), (pull child a)^[i] g x := by
  have h := expand child a f g hf (r x + 1) x
  rw [tail_zero child a r hr f _ x (Nat.lt_succ_self _), add_zero] at h
  exact h

/-- At leaves the source is the terminal error. It survives even though
the propagated tail vanishes. -/
theorem expand_leaves (r : ι → ℕ) (hr : ∀ x, ∀ y ∈ child x, r y < r x)
    (f g err : ι → R) (hleaf : ∀ x, child x = ∅ → f x = err x)
    (hstep : ∀ x, child x ≠ ∅ → f x = g x + ∑ y ∈ child x, a x y * f y)
    (x : ι) :
    f x = ∑ i ∈ range (r x + 1),
      (pull child a)^[i] (fun y => if (child y).card = 0 then err y else g y) x := by
  refine expand_rank child a r hr f _ ?_ x
  intro y
  by_cases h : child y = ∅
  · simp [h, hleaf y h, pull]
  · rw [ite_eq_right (mt Finset.card_eq_zero.mp h)]
    exact hstep y h
/-- Propagate any starting approximation long enough to recover a given solution locally. -/
theorem recover (r : ι → ℕ) (hr : ∀ x, ∀ y ∈ child x, r y < r x)
    (f g v : ι → R) (hf : ∀ x, f x = g x + pull child a f x)
    (n : ℕ) (x : ι) (hx : r x < n) :
    (fun u y => g y + pull child a u y)^[n] v x = f x := by
  induction n generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine Eq.trans ?_ (hf x).symm
    exact congrArg (g x + ·) (sum_congr rfl fun y hy =>
      congrArg (a x y * ·) (ih y (lt_of_lt_of_le (hr x y hy) (Nat.le_of_lt_succ hx))))

end GoldbachCircleToolkit.RankedRecursion
