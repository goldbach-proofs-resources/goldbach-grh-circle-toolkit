import GoldbachCircleToolkit.TapeFrontierKit

/-!
# The state term in the displacement bound is sharp

Put one marker at zero and leave the rest of the tape blank. On that marker
the machine enters its largest state and moves left. Every blank decreases
the state by one until the machine stops. With n+1 states it moves exactly
n+1 cells left in n+1 steps.
-/

namespace GoldbachCircleToolkit.TapeLocality.Frontier.Example

def countdown (n : ℕ) : Machine (Fin (n+1)) Bool := fun q a =>
  if a then some (Fin.last n, false, -1)
  else if q.val = 0 then none else some (⟨q.val-1, by omega⟩, false, -1)

theorem unit_speed (n : ℕ) : Bounded (countdown n) 1 := by
  intro q a r b d h
  unfold countdown at h
  split_ifs at h <;> simp_all <;> rw [← h.2.2] <;> simp

theorem descend (n : ℕ) (q : Fin (n+1)) (x : ℤ) :
    run (countdown n) q.val q x (fun _ => false) =
      some (0,x-q.val,fun _ => false) := by
  obtain ⟨j,hj⟩ := q
  dsimp only
  induction j generalizing x with
  | zero => simp [run]
  | succ j ih =>
    have wipe : Function.update (fun _ : ℤ => false) x false = fun _ => false := by
      funext i
      by_cases h : i=x <;> simp [h]
    have lt : j < n+1 := by omega
    have go : countdown n ⟨j+1,hj⟩ false = some (⟨j,lt⟩,false,-1) := rfl
    rw [run,go]
    change run (countdown n) j ⟨j,lt⟩ (x + -1)
      (Function.update (fun _ => false) x false) = _
    rw [wipe,ih (x + -1) lt]
    rw [show x + -1 - (j:ℤ) = x - ((j+1:ℕ):ℤ) by omega]

/-- Equality in the bound for every positive number of states. -/
theorem exact_cost (n : ℕ) :
    let f : ℤ → Bool := fun i => decide (i = 0)
    let y := -(n:ℤ)-1
    run (countdown n) (n+1) 0 0 f = some (0,y,fun _ => false) ∧
    countdown n 0 false = none ∧
    3*(0-y) = (n:ℤ)+1 + 2*Fintype.card (Fin (n+1)) := by
  intro f y
  have wipe : Function.update f 0 false = fun _ => false := by
    funext i
    by_cases hi : i=0 <;> simp [hi,f]
  refine ⟨?_,by simp [countdown],by simp [y]; omega⟩
  have go : countdown n 0 (f 0) = some (Fin.last n,false,-1) := rfl
  rw [run,go]
  change run (countdown n) n (Fin.last n) (0 + -1) (Function.update f 0 false) = _
  rw [wipe]
  exact (descend n (Fin.last n) (0 + -1)).trans (by simp [y]; ring)

/-- In contrast, a four-state head that halts ten cells left of its start
must have spent at least twenty-two steps, even with arbitrary data to the right. -/
theorem ten_cells {M : Machine (Fin 4) Bool} {t : ℕ} {q r : Fin 4} {f g : ℤ → Bool}
    (speed : Bounded M 1) (h : run M t q 0 f = some (r,-10,g))
    (last : M r (g (-10)) = none) (blank : ∀ i < 0, f i = false) : 22 ≤ t := by
  have := halt_cost speed h last blank
  rw [Fintype.card_fin] at this
  omega

end GoldbachCircleToolkit.TapeLocality.Frontier.Example
