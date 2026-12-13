import GoldbachCircleToolkit.CrossSchurKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CrossSchurKit
open Finset
open scoped ComplexConjugate

/-- Use the absolute Gram entries themselves instead of an auxiliary bound. -/
theorem crossSchurDemo {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (B : κ → ι → ℂ) (f g : ι → ℂ) :
    (∑ h ∈ t, ‖∑ i ∈ s, f i * g i * B h i‖ ^ 2) ≤
      ∑ i ∈ s, ‖f i‖ ^ 2 * ∑ j ∈ s, ‖∑ h ∈ t, B h i * conj (B h j)‖ * ‖g j‖ ^ 2 := by
  apply cross_gram s t B f g (fun i j => ‖∑ h ∈ t, B h i * conj (B h j)‖)
  · intro i _ j _
    rw [← Complex.norm_conj (∑ h ∈ t, B h i * conj (B h j))]
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  · exact fun _ _ _ _ => le_rfl

end GoldbachCircleToolkitExamples
