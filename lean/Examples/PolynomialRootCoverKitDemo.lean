import GoldbachCircleToolkit.PolynomialRootCoverKit

/-!
# Examples of polynomial root covers

A sharp prime-power bound at a repeated root modulo three, followed by
a uniform bound for monic quadratics modulo 36.
Original examples by catouse, Apache-2.0.
-/

open Finset Polynomial GoldbachCircleToolkit.PolynomialRootCover

namespace GoldbachCircleToolkit.PolynomialRootCoverDemo

/-- The two roots of X(X-3) agree modulo three, but their classes
modulo nine attain the bound for roots modulo 27. -/
theorem repeatedRootDemo :
    (({0,3} : Finset ℤ).image (fun x => x % (3:ℤ)^(1+1))).card = 2 := by
  let P : ℤ[X] := X * (X - C 3)
  have deg : P.natDegree = 2 := by
    rw [show P = X * (X - C 3) from rfl,natDegree_mul X_ne_zero
      (monic_X_sub_C _).ne_zero,natDegree_X,natDegree_X_sub_C]
  have lc : P.leadingCoeff = 1 := (monic_X.mul (monic_X_sub_C 3))
  have hit (x) (hx : x ∈ ({0,3} : Finset ℤ)) : (3:ℤ)^3 ∣ P.eval x := by
    rcases mem_insert.mp hx with rfl|h
    · simp [P]
    obtain rfl := mem_singleton.mp h
    simp [P]
  have cap := prime_power_bound (P:=P) (k:=1) (by decide : Nat.Prime 3)
    (by rw [lc,deg];decide) hit
  rw [deg] at cap
  exact le_antisymm cap (by decide)

/-- Every six consecutive integers contain at most four roots modulo 36
of any monic quadratic, including quadratics with repeated roots. -/
theorem sixIntegersDemo {P : ℤ[X]} (monic : P.Monic) (deg : P.natDegree = 2)
    (L : ℤ) (S : Finset ℤ) (inside : S ⊆ Icc L (L+5))
    (roots : ∀ x ∈ S,(36:ℤ) ∣ P.eval x) : S.card ≤ 4 := by
  have cap := short_interval (P:=P) (q:=36) (W:=5) (L:=L) (by omega)
    (by rw [monic.leadingCoeff,deg];decide) inside roots
  rw [deg] at cap
  apply cap.trans
  rw [show (36:ℕ) = 2^2 * 3^2 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3)]
  decide

end GoldbachCircleToolkit.PolynomialRootCoverDemo
