import Mathlib
import GoldbachCircleToolkit.TapeLocalityKit

/-!
# Reading a bit three cells away and returning home

The first example gives a lower bound for any unit-speed machine.
The second exhibits a read-only machine attaining it on every tape.
-/

namespace GoldbachCircleToolkit.TapeLocality

/-- Distinguishing the two values at position three and returning to zero takes
at least six steps, even if there is no restriction on the final tape. -/
theorem TapeLocalityKitDemo {Q : Type*} {M : Machine Q Bool} (hv : Bounded M 1)
    {t : ℕ} {q r s : Q} {f g g' : ℤ → Bool}
    (h : run M t q 0 f = some (r, 0, g))
    (h' : run M t q 0 (Function.update f 3 (!(f 3))) = some (s, 0, g'))
    (ne : s ≠ r) : 6 ≤ t := by
  have hc := distinguish_cost hv h (i := 3) (f' := Function.update f 3 (!(f 3)))
    (fun _ hj => Function.update_of_ne hj _ _)
    (by intro u; rw [h']; simp [ne])
  norm_num at hc
  omega

/-- The first three transitions move right. The next three move left, carrying
the bit read in state three as the parity of the control state. -/
def roundTrip : Machine ℕ Bool := fun q a =>
  some ((if q < 3 then q+1 else if q = 3 then (if a then 4 else 5) else q+2),
    a, if q < 3 then 1 else -1)

/-- The witness has unit speed on every input. -/
theorem roundTrip_bounded : Bounded roundTrip 1 := by
  intro q a r b d h
  simp only [roundTrip, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]
  split <;> norm_num

/-- The output state records the bit, with the original tape and head position restored. -/
theorem roundTrip_exact (f : ℤ → Bool) :
    run roundTrip 6 0 0 f = some ((if f 3 then 8 else 9), 0, f) := by
  cases h : f 3 <;> norm_num [run, roundTrip, Function.update_eq_self, h]

end GoldbachCircleToolkit.TapeLocality
