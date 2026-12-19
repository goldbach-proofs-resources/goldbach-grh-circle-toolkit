import GoldbachCircleToolkit.DerivativeRootBoundKit
import Mathlib.Tactic.ComputeDegree

/-!
# Worked examples of the derivative bound

The last two examples attain the bound. One uses a prime power with
singular roots, the other two different primes.
-/

namespace GoldbachCircleToolkit.DerivativeRootBoundDemo

open Finset Polynomial GoldbachCircleToolkit.DerivativeRootBound

variable {P : ℤ[X]} {S : Finset ℤ} {d n : ℕ}

theorem simple_roots (dp : 0 < d) (deg : P.natDegree ≤ d) (nz : n ≠ 0)
    (root : ∀ x ∈ S, (n : ℤ) ∣ P.eval x)
    (unit : ∀ x ∈ S, (n : ℤ).gcd ((derivative P).eval x) = 1) :
    (S.image fun x => x % (n : ℤ)).card ≤ d ^ n.primeFactors.card := by
  have h : ∀ x ∈ S, bounded P n 1 x := fun x hx =>
    ⟨root x hx, by rw [unit x hx, Nat.cast_one]⟩
  simpa using root_residues dp deg nz h

theorem cubic (nz : n ≠ 0)
    (roots : ∀ x ∈ S, (n : ℤ) ∣ x ^ 3 - 2) :
    (S.image fun x => x % (n : ℤ)).card ≤
      3 ^ n.primeFactors.card * (n : ℤ).gcd 6 := by
  simpa using power_residues (by decide : 0 < 3) nz roots

theorem quadratic (b c : ℤ) (nz : n ≠ 0)
    (roots : ∀ x ∈ S, (n : ℤ) ∣ x ^ 2 + b * x + c) :
    (S.image fun x => x % (n : ℤ)).card ≤
      2 ^ n.primeFactors.card * (n : ℤ).gcd (b ^ 2 - 4*c) := by
  let Q : ℤ[X] := X ^ 2 + C b * X + C c
  have h : ∀ x ∈ S, bounded Q n (b ^ 2 - 4*c) x := by
    intro x hx
    apply bounded_of_identity (u := -4) (v := 2*x+b)
    · simpa [Q] using roots x hx
    simp [Q, derivative_add, derivative_mul]
    ring
  have deg : Q.natDegree ≤ 2 := by
    unfold Q
    compute_degree!
  exact root_residues (by decide : 0 < 2) deg nz h

theorem saturated :
    (({1,3,5,7} : Finset ℤ).image fun x => x % 8).card =
      2 ^ (8 : ℕ).primeFactors.card * (8 : ℤ).gcd (2*1) ∧
    ∀ x ∈ ({1,3,5,7} : Finset ℤ), (8 : ℤ) ∣ x ^ 2 - 1 := by
  have h : (8 : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two
  rw [h]
  decide

theorem distributed :
    (({1,4,11,14} : Finset ℤ).image fun x => x % 15).card =
      2 ^ (15 : ℕ).primeFactors.card * (15 : ℤ).gcd (2*1) ∧
    ∀ x ∈ ({1,4,11,14} : Finset ℤ), (15 : ℤ) ∣ x ^ 2 - 1 := by
  have h : (15 : ℕ).primeFactors = {3,5} := by
    rw [show (15:ℕ) = 3*5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  rw [h]
  decide

end GoldbachCircleToolkit.DerivativeRootBoundDemo
