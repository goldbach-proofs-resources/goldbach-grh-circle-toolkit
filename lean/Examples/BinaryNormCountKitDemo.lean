import GoldbachCircleToolkit.BinaryNormCountKit

/-!
# Examples of the uniform divisor bound

The first example attains the single-class bound of six. The remaining
ones cover a Pell equation and two affine equations of opposite discriminants.
-/

open Finset GoldbachCircleToolkit.BinaryNormCount

namespace GoldbachCircleToolkit.BinaryNormCountDemo

def hexagon : Finset Point :=
  {(2,0), (1,1), (-1,1), (-2,0), (-1,-1), (1,-1)}

theorem sharp_class :
    hexagon.card = 6 ∧ (∀ p ∈ hexagon, form (-3) p = 4) ∧
    (∀ p ∈ hexagon, ∀ q ∈ hexagon, (4:ℤ) ∣ 2*dot (-3) p q) ∧
    ∀ I : Finset Point, (∀ p ∈ I, form (-3) p = 4) →
      (∀ p ∈ I, ∀ q ∈ I, (4:ℤ) ∣ 2*dot (-3) p q) → I.card ≤ hexagon.card := by
  have six : hexagon.card = 6 := by decide
  refine ⟨six,?_,?_,?_⟩
  · simp only [hexagon,forall_mem_insert,mem_singleton,forall_eq]
    decide
  · simp only [hexagon,forall_mem_insert,mem_singleton,forall_eq]
    decide
  intro I ok cls
  rw [six]
  exact six_per_class (by decide) (by decide) ok cls

theorem pell (I : Finset Point) (H : ℕ) (ok : ∀ p ∈ I, p.1^2-5*p.2^2=1)
    (size : ∀ p ∈ I, magnitude p ≤ H) :
    I.card ≤ 4 * (Nat.log 2 (H+1) + 1) := by
  have h := indefinite (c:=5) (n:=1) (by decide) (by decide) ok size
  simpa using h

theorem translated (I : Finset Point) (n : ℤ) (nz : n ≠ 0)
    (ok : ∀ p ∈ I, p.1^2 + p.1*p.2 + p.2^2 + p.1 + 2*p.2 + 1 = n) :
    I.card ≤ 6 * (12*n).natAbs.divisors.card := by
  let Q : Equation := ⟨1,1,1,1,2,1⟩
  have eq : Q.rhs 0 n = 12*n := by
    simp only [Q,Equation.rhs,Equation.level,Equation.lead,Equation.discr]
    ring
  rw [←eq]
  apply Q.definite_count (by decide) (by decide)
  · simp only [Q,Equation.level,Equation.discr]
    intro h
    apply nz
    omega
  simpa only [Q,Equation.eval,one_mul] using ok

theorem bilinear (I : Finset Point) (n : ℤ) (nz : n ≠ 7)
    (H : ℕ) (ok : ∀ p ∈ I, p.1*p.2 + 2*p.1 + -3*p.2 + 1 = n)
    (size : ∀ p ∈ I, magnitude p ≤ H) :
    let Q : Equation := ⟨0,1,0,2,-3,1⟩
    I.card ≤ 4 * ((Nat.log 2 (Q.transformedHeight 1 H + 1) + 1) *
      (4*(7-n)).natAbs.divisors.card) := by
  intro Q
  have eq : Q.rhs 1 n = 4*(7-n) := by
    simp only [Q,Equation.rhs,Equation.level,Equation.lead,Equation.discr]
    ring
  rw [←eq]
  apply Q.indefinite_count (by decide) (by decide) _ _ size
  · simp only [Q,Equation.level,Equation.discr]
    intro h
    apply nz
    omega
  simpa [Q,Equation.eval] using ok

end GoldbachCircleToolkit.BinaryNormCountDemo
