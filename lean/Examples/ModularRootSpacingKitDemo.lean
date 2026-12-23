import GoldbachCircleToolkit.ModularRootSpacingKit

/-!
# Root spacing for monic and quadratic polynomials
-/

namespace GoldbachCircleToolkit.ModularRootSpacingDemo

open Finset ModularRootSpacing

open Polynomial

/-- Among more than τ(m)^d distinct roots of a monic polynomial,
two differ by an integer whose d-th power is divisible by m. -/
theorem monicPairDemo {P : ℤ[X]} (mon : P.Monic) {m : ℕ} {A : Finset ℤ}
    (pos : m ≠ 0) (van : ∀ i ∈ A, (m : ℤ) ∣ P.eval i)
    (many : m.divisors.card ^ P.natDegree < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (m : ℤ) ∣ (i - j) ^ P.natDegree := by
  obtain ⟨B, sub, more, spaced⟩ :=
    extract (x := id) (N := 1) pos rfl van (by simpa using many)
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp more
  exact ⟨i, sub hi, j, sub hj, ne, by simpa [mon.leadingCoeff] using spaced i hi j hj⟩

theorem quadratic_class {ι : Type} {x : ι → ℤ} {A : Finset ι}
    {P : ℤ[X]} {m n : ℕ} (pos : m ≠ 0) (quad : P.natDegree=2)
    (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval (x i)) (many : m.divisors.card^2*n < A.card) :
    ∃ B ⊆ A,n < B.card ∧ ∀ i ∈ B,∀ j ∈ B,(m:ℤ) ∣ P.leadingCoeff*(x i-x j)^2 :=
  extract pos quad van many

end GoldbachCircleToolkit.ModularRootSpacingDemo
