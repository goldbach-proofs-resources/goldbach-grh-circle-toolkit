import GoldbachCircleToolkit.EisensteinUnitsKit

open GoldbachCircleToolkit GoldbachCircleToolkit.EisensteinUnitsKit

/-- Both elements with real coordinate zero are units. -/
example : IsUnit (⟨0, 1⟩ : EisensteinInt) ∧ IsUnit (⟨0, -1⟩ : EisensteinInt) :=
  ⟨(mem_unitGroupFinset_iff _).mp (by decide), (mem_unitGroupFinset_iff _).mp (by decide)⟩

/-- An explicit prime of norm seven in the same coordinate basis. -/
example : Prime (⟨2, 1⟩ : EisensteinInt) :=
  prime_of_normN_prime (by decide : Nat.Prime 7) (by decide)
