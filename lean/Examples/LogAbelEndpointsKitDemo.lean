import GoldbachCircleToolkit.LogAbelEndpointsKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.LogAbelEndpoints

/-- A negative logarithmic shift is admissible under the prefix hypothesis. -/
theorem negativeShiftDemo (c : ℕ → ℝ) {b u ρ E : ℝ}
    (hb : 0 < b) (hu : b ≤ u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (-3+Real.log k)*c k) -
      ((-3+Real.log u)*count c u - (-3+Real.log b)*count c b - ρ*(u-b))| ≤
      E*Real.log (u/b) :=
  weighted c hb hu h

/-- Two rows may have different endpoints, shifts, and opposite weights. -/
theorem signedPairDemo (u L : Fin 2 → ℝ) (c : Fin 2 → ℕ → ℝ) {b ρ E : ℝ}
    (hb : 0 < b) (hu : ∀ d, b ≤ u d)
    (h : ∀ d, ∀ t ∈ Set.Icc b (u d), |count (c d) t - ρ*t| ≤ E) :
    let w : Fin 2 → ℝ := fun d => if d = 0 then 1 else -1
    |(∑ d : Fin 2, w d * ∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u d⌋₊, (L d+Real.log k)*c d k) -
      (∑ d : Fin 2, w d * ((L d+Real.log (u d))*count (c d) (u d) -
        (L d+Real.log b)*count (c d) b - ρ*(u d-b)))| ≤
      ∑ d : Fin 2, |w d| * (E * Real.log (u d/b)) := by
  exact signedRows Finset.univ _ u L c hb (fun d _ => hu d) (fun d _ => h d)

end GoldbachCircleToolkitExamples
