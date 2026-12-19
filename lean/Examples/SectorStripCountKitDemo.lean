import GoldbachCircleToolkit.SectorStripCountKit

namespace GoldbachCircleToolkitExamples

open MvPolynomial
open GoldbachCircleToolkit.SectorStripCount
open GoldbachCircleToolkit.PolynomialSectorGrowth

/-- An interval of half-width `U` around a nonnegative point contains at most `2U + 3` integers. -/
theorem sectorStripIntervalDemo (x U : ℝ) (hx : 0 ≤ x) (hU : 0 ≤ U) :
    ((Finset.Icc (Nat.floor (x - U)) (Nat.ceil (x + U))).card : ℝ) ≤ 2 * U + 3 :=
  card_Icc_strip_le hx hU

/-- A polynomial is bounded on `[0, α]`. -/
theorem sectorStripBoundDemo (S : Polynomial ℝ) (α : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) α, |S.eval s| ≤ B :=
  exists_bound_Icc S α

/-- The `m ^ (d - 1)` raw expansion at a simple root of the top slice. -/
theorem sectorStripRawD1Demo (f : MvPolynomial (Fin 2) ℝ) {r : ℝ} {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) * R)
    (hd : 2 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₂ B₁ C₀ : ℝ), 0 ≤ B₂ ∧ 0 ≤ B₁ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 1)
          - (B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2 + B₁ * |(n : ℝ) - r * (m : ℝ)| + C₀)
            * (m : ℝ) ^ (f.totalDegree - 2)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f :=
  strip_raw_d1_gen f hQ hd α

/-- The `m ^ (d - 2)` raw expansion at a double root of the top slice. -/
theorem sectorStripRawD2Demo (f : MvPolynomial (Fin 2) ℝ) {r : ℝ} {R S₁ : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) ^ 2 * R)
    (hP1 : sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)
      = (Polynomial.X - Polynomial.C r) * S₁)
    (hd : 3 ≤ f.totalDegree) (α : ℝ) :
    ∃ (B₄ B₂ B₃ C₀ : ℝ), 0 ≤ B₄ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ C₀ ∧
      ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ α * (m : ℝ) →
        (R.eval r * ((n : ℝ) - r * (m : ℝ)) ^ 2 + S₁.eval r * ((n : ℝ) - r * (m : ℝ))
          + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 2) f)).eval r)
            * (m : ℝ) ^ (f.totalDegree - 2)
          - (B₄ * |(n : ℝ) - r * (m : ℝ)| ^ 3 + B₂ * ((n : ℝ) - r * (m : ℝ)) ^ 2
              + B₃ * |(n : ℝ) - r * (m : ℝ)| + C₀) * (m : ℝ) ^ (f.totalDegree - 3)
        ≤ MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f :=
  strip_raw_d2_gen f hQ hP1 hd α

/-- The fixed-width strip count at a simple root: `O(N ^ (1/(d-1)))`. -/
theorem sectorStripCardD1ConstDemo {α : ℝ} (f : MvPolynomial (Fin 2) ℝ)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : 2 ≤ f.totalDegree) {r : ℝ} (hr0 : 0 ≤ r) {R : Polynomial ℝ}
    (hQ : sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)
      = (Polynomial.X - Polynomial.C r) * R)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hφ : ∀ u : ℝ, |u| ≤ η → ε ≤ R.eval r * u
      + (sliceOne (MvPolynomial.homogeneousComponent (f.totalDegree - 1) f)).eval r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (((sectorLe f hbij N).filter (fun z : ℕ × ℕ =>
          |(z.2 : ℝ) - r * (z.1 : ℝ)| < η)).card : ℝ)
        ≤ K * (N : ℝ) ^ (1 / ((f.totalDegree - 1 : ℕ) : ℝ)) :=
  strip_card_le_d1_const f hbij hd hr0 hQ hε hη hφ

end GoldbachCircleToolkitExamples
