import GoldbachCircleToolkit.PlanarRestrictionKit

/-!
# Uniform sixth moments on sparse sets

The linear coefficients, the integer labels and the finite set
may all be chosen after the constant.
-/

open Finset GoldbachCircleToolkit.PlanarRestriction

noncomputable section
namespace GoldbachCircleToolkit.PlanarRestrictionDemo

variable {ρ : ℝ}

/-- A linear perturbation does not affect the tangent remainder. -/
theorem quadratic (a b : ℝ) (A : Finset ℕ) :
    Curvature (fun x => (x:ℝ)^2+a*x+b) (fun y => 2*(y:ℝ)+a) A 1 := by
  intro x _ y _
  constructor <;> exact le_of_eq (by ring)

/-- Any integer within a unit of the parabola works. Ties can be
resolved independently at each point. -/
theorem nearest_parabola (p : 0 < ρ) :
    ∃ C : ℝ,0 < C ∧ ∀ (a b : ℝ) (A : Finset ℕ) (k : ℕ → ℤ),
    (∀ x ∈ A,|(k x:ℝ)-((x:ℝ)^2+a*x+b)| ≤ 1) →
      sixthEnergy (graph k) A ≤ C*width A^ρ*(A.card:ℝ)^3 := by
  obtain ⟨C,cp,go⟩ := rounded zero_le_one p
  exact ⟨C,cp,fun a b A k h => go A _ _ k (quadratic a b A) h A (Subset.refl _)⟩

/-- Take u in [0, 1/H] and any subset of [0,H]. -/
theorem cubic_family (p : 0 < ρ) :
    ∃ C : ℝ,0 < C ∧ ∀ (H : ℕ) (u : ℝ),0 ≤ u → u*H ≤ 1 →
      ∀ A ⊆ Icc 0 H,
      sixthEnergy (graph (fun x => ⌊(x:ℝ)^2+u*(x:ℝ)^3⌋)) A ≤ C*width A^ρ*(A.card:ℝ)^3 := by
  obtain ⟨C,cp,go⟩ := cubic_six p
  refine ⟨C,cp,?_⟩
  intro H u hn h A sub
  exact go A u hn (fun x hx =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp (sub hx)).2) hn).trans h)

end GoldbachCircleToolkit.PlanarRestrictionDemo
