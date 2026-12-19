/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.PolynomialMultiplicityKit

namespace GoldbachCircleToolkit
/-! Repeated linear factors, also valid when the exponent equals the characteristic. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace PolyHits
variable {K : Type*} [Field K] {n : ℕ}

theorem mult_coordinate_pow (i : Fin n) (a : K) (d : ℕ) (x : Fin n → K) (hx : x i = a) :
    mult ((X i - C a) ^ d) x = d := by
  have he : shift x ((X i - C a) ^ d) = (X i : Poly K n) ^ d := by
    simp [hx]
  have hn : ((X i - C a : Poly K n) ^ d) ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact (pow_ne_zero d (X_ne_zero i)) he.symm
  obtain ⟨m, hm, hc⟩ := mult_attained _ hn x
  rw [he, coeff_X_pow] at hc
  have hm' : Finsupp.single i d = m := by
    by_contra h
    exact hc (ite_eq_right h)
  rw [← hm, ← hm']
  simp [Finsupp.single_apply]

/-- One and the same list covers every point of this coordinate hyperplane
at least `d` times, including positive characteristic dividing `d`. -/
theorem repeated_factor_predictor (i : Fin n) (a : K) (d : ℕ) :
    ∃ g : (j : Fin n) → Fin (degrees ((X i - C a) ^ d) j) → (Fin n → K) → Option K,
      (∀ j r x y, (∀ l, j < l → x l = y l) → g j r x = g j r y) ∧
      ∀ x, x i = a → d ≤ ∑ j, (Finset.univ.filter fun r => g j r x = some (x j)).card := by
  have hn : ((X i - C a : Poly K n) ^ d) ≠ 0 := by
    intro h
    have he := congrArg (shift (fun _ : Fin n => a)) h
    simp [pow_ne_zero d (X_ne_zero (R := K) i)] at he
  obtain ⟨g, hg, b⟩ := exists_predictor _ hn
  refine ⟨g, hg, fun x hx => ?_⟩
  simpa only [mult_coordinate_pow i a d x hx] using b x

end PolyHits
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! A double prediction at one coordinate has two hits but costs one erased coordinate. -/

namespace Replica
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical

theorem doublePrediction {K : Type*} (a : K) (X : Finset (Fin 1 → K))
    (w : (Fin 1 → K) → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) :
    ∑ x ∈ X with x 0 = a, w x ≤ projectionMass X w {0} := by
  let d : Fin 1 → ℕ := fun _ => 2
  let g : (i : Fin 1) → Fin (d i) → (Fin 1 → K) → Option K := fun _ _ _ => some a
  let ν (x : Fin 1 → K) := if x 0 = a then 2 else 0
  have hν (x : Fin 1 → K) : ν x ≤ ∑ i, (univ.filter fun r => g i r x = some (x i)).card := by
    by_cases hx : x 0 = a
    · simp [ν, g, d, hx]
    · simp [ν, hx]
  have h := labelMoment_le g (fun _ _ _ _ _ => rfl) X w ν hw (fun x _ => hν x) 2
  have hc : (univ : Finset (Label d)).card = 2 := by
    simp [Label, Fintype.card_sigma, d]
  have hi : (univ : Finset (Label d)).image Sigma.fst = {0} := by
    ext i
    have h0 : i = 0 := Subsingleton.elim _ _
    rw [h0]
    exact iff_of_true (mem_image.mpr ⟨⟨0, (0 : Fin 2)⟩, mem_univ _, rfl⟩) (mem_singleton_self _)
  have hp : (univ : Finset (Label d)).powersetCard 2 = {univ} := by
    rw [← hc, powersetCard_self]
  rw [hp, sum_singleton, hi] at h
  rw [sum_filter]
  refine le_trans (sum_le_sum ?_) h
  intro x _
  by_cases hx : x 0 = a <;> simp [ν, hx]

end Replica

namespace PolyHits
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical

/-- The quadratic example uses the actual polynomial order, with arbitrary field
and arbitrary nonnegative weights on a finite two-coordinate sample. -/
theorem squareExample {K : Type*} [Field K] (S : Finset (Fin 2 → K))
    (w : (Fin 2 → K) → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    let P : Poly K 2 := MvPolynomial.X 0 ^ 2
    ∑ x ∈ S with 2 ≤ mult P x, w x ≤
      ∑ h ∈ Replica.profiles (degrees P) 2,
        (∏ i, (degrees P i).choose (h i) : ℕ) * projectionMass S w (Replica.support h) := by
  intro P
  have hP : P ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero _)
  simpa using weightedTail_le P hP S w hw 2 2 le_rfl

end PolyHits
end GoldbachCircleToolkit
