import GoldbachCircleToolkit.ModularRootSpacingKit

/-!
# Root spacing for monic and quadratic polynomials
-/

namespace GoldbachCircleToolkit.ModularRootSpacingDemo

open Finset ModularRootSpacing

open Polynomial

theorem monic_interval {P : ℤ[X]} (mon : P.Monic) {m N : ℕ} {A : Finset ℤ}
    (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval i)
    (diam : ∀ i ∈ A,∀ j ∈ A,(i-j).natAbs ≤ N)
    (gap : N^P.natDegree < m) : A.card ≤ m.divisors.card^P.natDegree :=
  short_interval (x:=id) (N:=N) mon.ne_zero rfl van (Set.injOn_id _) diam
    (by simpa [mon.leadingCoeff] using gap)

theorem quadratic_class {ι : Type} {x : ι → ℤ} {A : Finset ι}
    {P : ℤ[X]} {m n : ℕ} (pos : m ≠ 0) (quad : P.natDegree=2)
    (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval (x i)) (many : m.divisors.card^2*n < A.card) :
    ∃ B ⊆ A,n < B.card ∧ ∀ i ∈ B,∀ j ∈ B,(m:ℤ) ∣ P.leadingCoeff*(x i-x j)^2 :=
  extract pos quad van many

end GoldbachCircleToolkit.ModularRootSpacingDemo
