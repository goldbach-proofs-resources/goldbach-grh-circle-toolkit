import GoldbachCircleToolkit.PowerSumCollisionBarrierKit

/-!
# Demo for `PowerSumCollisionBarrierKit`

Two closed instances.  First the taxicab identity behind the cubic family: the
triples `(4, 6, 9)` and `(1, 2, 10)` have the same cube sum (`1009`), while their
linear sums differ (`19` against `13`).  Second the resulting defect-set
statement at `M = 100`.
-/

namespace GoldbachCircleToolkit.PowerSumCollisionBarrierDemo

open GoldbachCircleToolkit.PowerSumCollisionBarrier
open Finset

/-- The cubic family at `t = 1`: equal cube sums, linear sums differing by `6`. -/
theorem power_sum_collision_barrier_demo :
    (∑ i, ((cubA 1 i : ℕ) : ℤ) ^ 3) = ∑ i, ((cubB 1 i : ℕ) : ℤ) ^ 3 :=
  cub_eq_cube_int 1

/-- The same at `t = 1`, seen as a nonzero linear defect: `19 = 13 + 6`. -/
theorem power_sum_collision_barrier_demo_lin :
    (∑ i, ((cubA 1 i : ℕ) : ℤ)) = (∑ i, ((cubB 1 i : ℕ) : ℤ)) + 6 :=
  cub_lin_int 1

/-- At `M = 100` the cubic family realises ten distinct linear defects. -/
theorem power_sum_collision_barrier_demo_set :
    ∃ S : Finset ℤ, S.card = 10 ∧ ∀ h ∈ S,
      ∃ z : (Fin 3 → ↥(Finset.Icc 1 100)) × (Fin 3 → ↥(Finset.Icc 1 100)),
        wpow (Finset.Icc 1 100) 3 z.1 = wpow (Finset.Icc 1 100) 3 z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧
        h = wlin (Finset.Icc 1 100) z.1 - wlin (Finset.Icc 1 100) z.2 := by
  have h := cubic_defect_set 100 (by norm_num)
  simpa using h

end GoldbachCircleToolkit.PowerSumCollisionBarrierDemo