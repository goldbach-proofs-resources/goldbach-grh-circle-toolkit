import GoldbachCircleToolkit.SigmaClosedEscapeKit

/-!
End-to-end demo for `SigmaClosedEscapeKit`: the forced chain membership of `3` and `13`, and
the smallest explicitly certified escape bound `no_sigmaClosed_below 3348576`.

The expensive part of the kit — the Lucas certificates for the large chain members — is paid
for once when the kit module itself is compiled; this demo only *consumes* the resulting
theorems, so it stays cheap.  The two large bounds are referenced through `#check` as type
witnesses rather than restated.
-/

namespace GoldbachCircleToolkitExamples.SigmaClosedEscape

open GoldbachCircleToolkit.SigmaClosedEscapeKit

/-- Every nonempty σ-closed set contains the chain seed `3`. -/
theorem demo_three_mem (S : Finset ℕ) (h : sigmaClosed S) : 3 ∈ S := three_mem S h

/-- Every nonempty σ-closed set contains `13` (the second chain member, forced by `3`). -/
theorem demo_thirteen_mem (S : Finset ℕ) (h : sigmaClosed S) : 13 ∈ S :=
  thirteen_mem S h

/-- The first explicit escape bound, with no Lucas certificate in its dependency closure:
a σ-closed set always has a member above `3348576`. -/
theorem demo_escape_3348576 (S : Finset ℕ) (h : sigmaClosed S) : ∃ p ∈ S, 3348576 < p := by
  by_contra hcon
  have hle : ∀ p ∈ S, p ≤ 3348576 := by
    intro p hp
    by_contra hple
    exact hcon ⟨p, hp, Nat.lt_of_not_ge hple⟩
  exact no_sigmaClosed_below_3348577 ⟨S, h, hle⟩

/-- The first escape bound as a proposition: no σ-closed set is contained in the primes
`≤ 3348576`. -/
theorem demo_bound_3348577 : no_sigmaClosed_below 3348576 := no_sigmaClosed_below_3348577

-- The large bounds are only type-checked here; their proof terms live in the kit module.
#check @no_sigmaClosed_below_3737657091169
#check @no_sigmaClosed_below_13482162740838759256170048511960598899759

end GoldbachCircleToolkitExamples.SigmaClosedEscape
