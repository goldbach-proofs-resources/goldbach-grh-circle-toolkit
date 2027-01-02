import GoldbachCircleToolkit.SynchronizedGramWeightsKit

/-! Halved Gram weights with nonnegative features keep a `2 ^ (-(m + 1))` share
of all pairs off any triangle-free relation. Any kernel with nonnegative form
keeps a third of its mass inside the classes of a three-colouring. Signed tests
with bounded profiles keep half of their halved-product mass off a triangle-free
relation. -/

open Finset GoldbachCircleToolkit.SynchronizedGram GoldbachCircleToolkit.SynchronizedGramWeights

namespace GoldbachCircleToolkit.Examples

theorem synchronizedGramWeightsOffDemo {I J : Type*} [Fintype I] [Fintype J]
    (V : List (I → J → ℝ)) (hV : ∀ v ∈ V, ∀ i x, 0 ≤ v i x)
    (D : I → I → Prop) [DecidableRel D] (hsym : ∀ i j, D i j → D j i)
    (hfree : ∀ i j k, D i j → D j k → ¬ D k i) :
    (Fintype.card I : ℝ) ^ 2 ≤
      2 ^ (V.length + 1) * ∑ i, ∑ j, (if D i j then 0 else halfWeight V i j) := by
  have h1 := card_sq_le_mass_halfWeight V
  have h2 := mass_le_two_mul_off_of_completelyPositive
    (completelyPositive_halfWeight V hV) D hsym hfree
  have hp : (0 : ℝ) < 2 ^ V.length := by positivity
  calc (Fintype.card I : ℝ) ^ 2 ≤ 2 ^ V.length * mass (halfWeight V) := h1
    _ ≤ 2 ^ V.length * (2 * ∑ i, ∑ j, (if D i j then 0 else halfWeight V i j)) :=
        mul_le_mul_of_nonneg_left h2 hp.le
    _ = _ := by rw [pow_succ]; ring

theorem synchronizedGramWeightsColourDemo {I : Type*} [Fintype I] {W : I → I → ℝ}
    (h : QuadNonneg W) (χ : I → Fin 3) :
    mass W ≤ 3 * ∑ i, ∑ j, (if χ i = χ j then W i j else 0) := by
  simpa using mass_le_card_mul_monochromatic h χ

theorem synchronizedGramWeightsSignedDemo {I J : Type*} [Fintype I] [Fintype J]
    (V : List (I → J → ℝ)) (hV : ∀ v ∈ V, BoundedProfile v)
    (D : I → I → Prop) [DecidableRel D] (hsym : ∀ i j, D i j → D j i)
    (hfree : ∀ i j k, D i j → D j k → ¬ D k i) :
    mass (halfWeight V) ≤ 2 * ∑ i, ∑ j, (if D i j then 0 else halfWeight V i j) :=
  mass_le_two_mul_off_of_completelyPositive
    (completelyPositive_halfWeight_of_bounded_profiles V fun v hv => Or.inr (hV v hv))
    D hsym hfree

end GoldbachCircleToolkit.Examples
