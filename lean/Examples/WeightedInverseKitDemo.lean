/- Worked example for WeightedInverseKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.WeightedInverseKit

/-! An infinite sequence of coupled quadratic equations with arbitrary unit coefficients. -/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.WeightedInverse MvPolynomial

noncomputable def quadraticChain (A : Type*) [CommRing A] : ℕ → MvPolynomial ℕ A
  | 0 => 0
  | n + 1 => X n ^ 2

theorem quadraticChainInverseDemo {A : Type*} [CommRing A] (u : ℕ → Aˣ) :
    ∃ G : ℕ → MvPolynomial ℕ A, ∀ i,
      IsWeightedHomogeneous (fun n => 2 ^ n : ℕ → ℕ) (G i) (2 ^ i) ∧
      bind₁ (triangular u (quadraticChain A)) (G i) = X i ∧
      bind₁ G (triangular u (quadraticChain A) i) = X i := by
  let w : ℕ → ℕ := fun n => 2 ^ n
  have hR (i : ℕ) : IsWeightedHomogeneous w (quadraticChain A i) (w i) := by
    cases i with
    | zero => exact isWeightedHomogeneous_zero A w _
    | succ n =>
      have he : w (n + 1) = 2 • w n := by simp [w, pow_succ, mul_comm]
      rw [quadraticChain, he]
      exact (isWeightedHomogeneous_X A w n).pow 2
  have h : StrictlyLower w (quadraticChain A) := by
    intro i F G hfg
    cases i with
    | zero => simp [quadraticChain]
    | succ n =>
      have hlt : w n < w (n + 1) := by
        change (2 : ℕ) ^ n < 2 ^ (n + 1)
        exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self n)
      simp only [quadraticChain, map_pow, bind₁_X_right, hfg n hlt]
  exact ⟨solve w u (quadraticChain A), fun i =>
    ⟨homogeneous_solve u hR i, triangular_inverse u h i⟩⟩

end GoldbachCircleToolkitExamples
