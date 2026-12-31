import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.NormCutoffVaughan

/-- Vaughan decomposition in a commutative convolution ring. -/
theorem decomposition {R : Type*} [CommRing R]
    (mobius zeta lambda shortMu shortLambda : R) (hinv : mobius*zeta=1) :
    lambda = shortMu*(zeta*lambda) + shortLambda - shortMu*shortLambda*zeta
      + ((mobius-shortMu)*zeta)*(lambda-shortLambda) := by
  calc
    lambda = (mobius*zeta)*lambda := by rw [hinv, one_mul]
    _ = shortMu*(zeta*lambda) + (mobius*zeta)*shortLambda - shortMu*shortLambda*zeta
          + ((mobius-shortMu)*zeta)*(lambda-shortLambda) := by ring
    _ = _ := by rw [hinv, one_mul]

variable {M R : Type*} [Monoid M] [Semiring R]

def short (N : M → ℕ) (U : ℕ) (f : M → R) (a : M) : R :=
  if N a ≤ U then f a else 0

/-- Short factors in a finite divisor convolution have bounded product norm. -/
theorem short_convolution_eq_zero (N : M → ℕ)
    (hN : ∀ a b, N (a*b) = N a * N b)
    (a : M) (pairs : Finset (M × M))
    (hpairs : ∀ p ∈ pairs, p.1*p.2=a)
    (U V : ℕ) (f g : M → R) (h : U*V < N a) :
    (∑ p ∈ pairs, short N U f p.1 * short N V g p.2) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p hp
  by_cases hu : N p.1 ≤ U
  · have hv : ¬ N p.2 ≤ V := by
      intro hv
      have hle := Nat.mul_le_mul hu hv
      rw [← hN, hpairs p hp] at hle
      exact (Nat.not_le_of_lt h) hle
    simp [short, hv]
  · simp [short, hu]

end GoldbachCircleToolkit.NormCutoffVaughan
