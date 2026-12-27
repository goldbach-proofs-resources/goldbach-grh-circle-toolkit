import GoldbachCircleToolkit.PolynomialSumMomentKit

/-! Count the coincidences of a quadratic on three points and lift to pairs of inputs. -/

namespace GoldbachCircleToolkit.PolynomialSumMomentKitDemo

open PolynomialSumMomentKit

def points : Finset ℤ := {-1, 0, 1}

def square (x : ℤ) := x ^ 2

def value (x : ℤ) := (-2) * square x + 3

/-- Opposite inputs agree. The possible input differences are 0, 2 and -2. -/
theorem counts :
    (pairs points value value).card = 5 ∧
    possible points value id = ({0, 2, -2} : Finset ℤ) ∧
    (pairs points (joint id square) (joint id square)).card = 3 := by
  decide

theorem bound : (pairs points value value).card ≤ 9 := by
  have h := linear (I := points) (f := value) (g := id) (h := square)
    (0 : ℤ →+ ℤ) (w := 3) (by decide : (-2 : ℤ) ≠ 0)
    (fun i _ => by simp [value])
  rw [counts.2.1, counts.2.2] at h
  exact h.trans (by decide)

/-- Compare sums of two quadratic values with simultaneous sums and sums of squares. -/
theorem two_inputs (I : Finset (Fin 2 → ℤ)) :
    let F := total (s := 2) (fun _ : Fin 1 => (0 : ℤ)) (-2) 3
    (pairs I F F).card ≤ (possible I F (lower 1)).card * (system I 1).card :=
  polynomial I (fun _ : Fin 1 => 0) (-2) 3 (by decide)

end GoldbachCircleToolkit.PolynomialSumMomentKitDemo
