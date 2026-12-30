/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Vanishing of alternating elements along a tower

A detector fixed by a sign-changing operation must vanish on an alternating
element whenever the detector target has no two-torsion. The remaining
elements can be pulled back to an earlier level via `descend`.
`vanish_of_steps` iterates this argument. Refactored from an alternating
restriction argument for finite configurations.
-/

namespace GoldbachCircleToolkit.AlternatingTower

variable {I J D V W Z : Type*} [AddGroup V] [AddGroup W] [AddGroup Z]

/-- The prescribed transformations all act by negation on the element. -/
def Alternating (σ : I → V → V) (x : V) : Prop := ∀ i, σ i x = -x

/-- One step of a tower. The common kernel only needs to be contained
in the image of `pull`, and only the detector target needs a torsion condition. -/
structure Step (σ : I → V → V) (τ : J → W → W)
    (pull : V →+ W) (test : D → W →+ Z) : Prop where
  injective : Function.Injective pull
  lift : ∀ y, (∀ d, test d y = 0) → ∃ x, pull x = y
  fixed : ∀ d, ∃ j, ∀ y, test d (τ j y) = test d y
  intertwine : ∀ i, ∃ j, ∀ x, τ j (pull x) = pull (σ i x)
  cancel : ∀ z : Z, z = -z → z = 0

/-- Each alternating element has a unique alternating lift. -/
theorem descend {σ : I → V → V} {τ : J → W → W}
    {pull : V →+ W} {test : D → W →+ Z}
    (h : Step σ τ pull test) {y : W} (hy : Alternating τ y) :
    ∃! x, pull x = y ∧ Alternating σ x := by
  have hz (d : D) : test d y = 0 := by
    obtain ⟨j,hj⟩ := h.fixed d
    apply h.cancel
    exact (hj y).symm.trans (by rw [hy j,map_neg])
  obtain ⟨x,rfl⟩ := h.lift y hz
  refine ⟨x,⟨rfl,?_⟩,fun z hz => h.injective hz.1⟩
  intro i
  obtain ⟨j,hj⟩ := h.intertwine i
  apply h.injective
  rw [← hj,hy j,map_neg]

/-- Vanishing at any starting level propagates up a finite interval.
Neither the groups nor the sets of transformations need be finite. -/
theorem vanish_of_steps {V Z I D : ℕ → Type*} [∀ n, AddGroup (V n)] [∀ n, AddGroup (Z n)]
    (σ : ∀ n, I n → V n → V n) (pull : ∀ n, V n →+ V (n+1))
    (test : ∀ n, D n → V (n+1) →+ Z n)
    {start stop : ℕ} (hle : start ≤ stop)
    (base : ∀ x, Alternating (σ start) x → x = 0)
    (steps : ∀ n, start ≤ n → n < stop → Step (σ n) (σ (n+1)) (pull n) (test n))
    (y : V stop) (hy : Alternating (σ stop) y) : y = 0 := by
  induction hle with
  | refl => exact base y hy
  | @step n hn ih =>
    obtain ⟨x,⟨rfl,hx⟩,_⟩ := descend (steps n hn (Nat.lt_succ_self _)) hy
    rw [ih (fun i hi hi' => steps i hi (Nat.lt_succ_of_lt hi')) x hx, map_zero]

end GoldbachCircleToolkit.AlternatingTower
