import GoldbachCircleToolkit.TaylorClassBoundKit

/-!
# Two examples for the Taylor class bound

The first uses two different relations at nonroots of the same
polynomial. The second separates the condition from elementary
divisibility of the value by the modulus.
Original examples by catouse, Apache-2.0.
-/

open Finset Polynomial GoldbachCircleToolkit.TaylorClassBound

namespace GoldbachCircleToolkit.TaylorClassBoundDemo

/-- At 5 and 6, the coefficient pairs of P(x+5T) start with
(20,45) and (30,55). The two relations give distinct classes. -/
theorem varyingWeightsDemo :
    let P : ℤ[X] := X * (X-C 1)
    let S : Finset ℤ := {5,6}
    (∀ x ∈ S, Admissible P 5 x ∧ P.eval x ≠ 0) ∧
    (S.image (fun x => x % 5)).card = P.natDegree^(Nat.primeFactors 5).card := by
  intro P S
  have hit (x) (hx : x ∈ S) : Admissible P 5 x ∧ P.eval x ≠ 0 := by
    rcases mem_insert.mp hx with rfl|h
    · refine ⟨of_relation (n:=1) (w:=fun i => if i=0 then 9 else -4)
        (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) ?_,by simp [P]⟩
      simp only [sum_range_succ, Nat.reduceAdd, taylor_coeff_zero, taylor_coeff_one]
      simp [P,derivative_mul]
    obtain rfl := mem_singleton.mp h
    refine ⟨of_relation (n:=1) (w:=fun i => if i=0 then 11 else -6)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) ?_,by simp [P]⟩
    simp only [sum_range_succ, Nat.reduceAdd, taylor_coeff_zero, taylor_coeff_one]
    simp [P,derivative_mul]
  have deg : P.natDegree=2 := by
    change (X*(X-C (1:ℤ))).natDegree=2
    rw [natDegree_mul X_ne_zero (monic_X_sub_C _).ne_zero,natDegree_X,natDegree_X_sub_C]
  have upper := class_bound (P:=P) (q:=5) (by omega) (by decide) (fun x hx => (hit x hx).1)
  refine ⟨hit,le_antisymm upper ?_⟩
  have p := Nat.primeFactors_prime_pow (by decide : (1:ℕ) ≠ 0) (by decide : Nat.Prime 5)
  rw [pow_one] at p
  rw [deg,p,card_singleton,pow_one]
  decide

/-- 3 is a root of X² modulo 9. But the positive-degree coefficients of
(3 + 9T)² are divisible by 27, whereas the constant term is 9. -/
theorem ordinaryRootDemo :
    (9:ℤ) ∣ (X^2 : ℤ[X]).eval 3 ∧ ¬ Admissible (X^2) 9 3 := by
  refine ⟨by simp,fun h => ?_⟩
  have div : (3:ℤ)^3 ∣ (X^2 : ℤ[X]).eval 3 := by
    apply h 3 (by decide) (by decide)
    rintro (_|(_|i)) hi
    · omega
    · rw [taylor_coeff_one,derivative_pow]
      simp
    apply dvd_mul_of_dvd_left
    exact (show (3:ℤ)^3 ∣ ((9:ℕ):ℤ)^2 by decide).trans (pow_dvd_pow _ (by omega))
  simp at div

end GoldbachCircleToolkit.TaylorClassBoundDemo
