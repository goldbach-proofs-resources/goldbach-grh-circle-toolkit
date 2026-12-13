/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.ProgressionThetaIntervalKit`.
-/
import GoldbachCircleToolkit.ProgressionThetaIntervalKit

namespace GoldbachCircleToolkit.ProgressionThetaIntervalDemo

open Finset GoldbachCircleToolkit.ProgressionThetaInterval

/-! ## Example: the primes up to `X` in a reduced residue class -/

/-- Under the hypothesis on the von Mangoldt function, the sum of `log p` over the primes
`p ≤ X` in a reduced class modulo `M ≤ X` is `X / φ(M)` up to `(18 C + 24) √X (log X) ^ 2`.
This is the interval `[1, X]` of the kit. -/
theorem progressionThetaIntervalKitDemo (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hψ : PsiProgressionBound C₀) (M r X : ℕ) (hM : 0 < M) (hr : Nat.Coprime r M)
    (hMX : M ≤ X) (hX : 2 ≤ X) :
    |(∑ q ∈ (Finset.Icc 1 X).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        (X : ℝ) / (Nat.totient M : ℝ)| ≤
      (18 * C₀ + 24) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have h := theta_Icc_of_psi C₀ hC₀ hψ M r 1 X X hM hr (by omega) le_rfl hMX hX
  rw [Nat.cast_one, add_sub_cancel_right] at h
  exact h

/-! ## Example: a dyadic interval -/

/-- The primes of `(m₀, 2 m₀]` in a reduced class modulo `M ≤ 2 m₀`: the main term is the
length `m₀` of the interval divided by `φ(M)`. -/
theorem progressionThetaDyadicDemo (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hψ : PsiProgressionBound C₀)
    (M r m₀ : ℕ) (hM : 0 < M) (hr : Nat.Coprime r M) (hMX : M ≤ 2 * m₀) (hm₀ : 1 ≤ m₀) :
    |(∑ q ∈ (Finset.Icc (m₀ + 1) (2 * m₀)).filter (fun q => q.Prime ∧ q % M = r % M),
        Real.log (q : ℝ)) - (m₀ : ℝ) / (Nat.totient M : ℝ)| ≤
      (18 * C₀ + 24) * Real.sqrt ((2 * m₀ : ℕ) : ℝ) * (Real.log ((2 * m₀ : ℕ) : ℝ)) ^ 2 := by
  have h := theta_Icc_of_psi C₀ hC₀ hψ M r (m₀ + 1) (2 * m₀) (2 * m₀) hM hr (by omega) le_rfl
    hMX (by omega)
  have hmain : ((2 * m₀ : ℕ) : ℝ) + 1 - ((m₀ + 1 : ℕ) : ℝ) = (m₀ : ℝ) := by
    push_cast
    ring
  rw [hmain] at h
  exact h

/-! ## Example: the unconditional part -/

/-- Without any hypothesis: in every residue class the von Mangoldt sum and the sum of
`log p` over the primes differ by at most `2 √x log x`. -/
theorem progressionPsiThetaClassDemo (M r x : ℕ) (hx : 1 ≤ x) :
    (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
        ArithmeticFunction.vonMangoldt k) ≤
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
        Real.log (q : ℝ)) + 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have h := (psi_sub_theta_class M r x hx).2
  linarith

end GoldbachCircleToolkit.ProgressionThetaIntervalDemo
