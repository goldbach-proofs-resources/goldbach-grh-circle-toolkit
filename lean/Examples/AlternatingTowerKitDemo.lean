/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AlternatingTowerKit
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Reflections fixing one coordinate and negating the others -/

namespace GoldbachCircleToolkit.AlternatingTower.Demo

def reflect (n : ℕ) (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => if i = j then x j else -x j

def appendZero (n : ℕ) : (Fin n → ℤ) →+ (Fin (n+1) → ℤ) where
  toFun x := Fin.snoc (α := fun _ => ℤ) x 0
  map_zero' := by
    funext i
    cases i using Fin.lastCases <;> simp
  map_add' := by
    intro x y
    funext i
    cases i using Fin.lastCases <;> simp

def lastValue (n : ℕ) (_ : Unit) : (Fin (n+1) → ℤ) →+ ℤ where
  toFun x := x (Fin.last n)
  map_zero' := rfl
  map_add' := by intros; rfl

/-- Appending a zero gives the kernel of the last coordinate. Vanishing at
the empty tuple therefore rules out simultaneous negative eigenvectors. -/
theorem reflectionsDemo (n : ℕ) (x : Fin n → ℤ) (h : ∀ i, reflect n i x = -x) : x = 0 := by
  refine vanish_of_steps reflect appendZero lastValue (Nat.zero_le n)
    (fun _ _ => funext fun i => Fin.elim0 i) ?_ x h
  intro k _ _
  constructor
  · intro x y hxy
    funext i
    have he := congrFun hxy i.castSucc
    simpa [appendZero] using he
  · intro y hy
    have hz : y (Fin.last k) = 0 := hy ()
    refine ⟨Fin.init y,?_⟩
    change Fin.snoc (α := fun _ => ℤ) (Fin.init y) 0 = y
    rw [← hz,Fin.snoc_init_self]
  · intro _
    exact ⟨Fin.last k,fun y => by simp [lastValue,reflect]⟩
  · intro i
    refine ⟨i.castSucc,fun y => ?_⟩
    funext j
    cases j using Fin.lastCases <;> simp [reflect,appendZero]
  · intro z hz
    omega

end GoldbachCircleToolkit.AlternatingTower.Demo
