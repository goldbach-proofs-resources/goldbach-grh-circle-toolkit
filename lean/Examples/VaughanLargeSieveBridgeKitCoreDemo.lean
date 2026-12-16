import GoldbachCircleToolkit.VaughanLargeSieveBridgeKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.VaughanLargeSieveBridgeKitCore`

Concrete finite instantiations of the Type I norm bounds, the Type II bilinear
regrouping, the dispersion and dyadic dispersion bounds, and the
Halász–Montgomery large-values interface. The file ends with `#print axioms`
for every public theorem of the module.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkitExamples.VaughanLargeSieveBridgeKitCoreDemo

open GoldbachCircleToolkit.VaughanLargeSieveBridge

/-- Type I outer norm bound at `U = 3`, `N = 10` for arbitrary `F`. -/
theorem demo_typeI_norm_bound (F : Nat → ℂ) :
    ‖vaughanTypeIComplex 3 10 F‖ ≤
      ∑ d ∈ Finset.Ioc 0 (min 3 10),
        ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ *
          ‖∑ m ∈ Finset.Ioc 0 (10 / d),
            (ArithmeticFunction.log m : ℂ) * F (d * m)‖ :=
  vaughan_typeI_norm_bound 3 10 F

/-- Expanded Type I norm bound at `U = 2`, `N = 6`. -/
theorem demo_typeI_norm_bound_expanded (F : Nat → ℂ) :
    ‖vaughanTypeIComplex 2 6 F‖ ≤
      ∑ d ∈ Finset.Ioc 0 (min 2 6),
        ∑ m ∈ Finset.Ioc 0 (6 / d),
          ‖(ArithmeticFunction.log m : ℂ) * F (d * m)‖ :=
  vaughan_typeI_norm_bound_expanded 2 6 F

/-- The inner-bound wrapper with `B d = ‖inner d‖` at `U = 2`, `N = 6`. -/
theorem demo_typeI_bound_of_inner_bound (F : Nat → ℂ) :
    ‖vaughanTypeIComplex 2 6 F‖ ≤
      ∑ d ∈ Finset.Ioc 0 (min 2 6),
        ‖∑ m ∈ Finset.Ioc 0 (6 / d),
          (ArithmeticFunction.log m : ℂ) * F (d * m)‖ := by
  refine vaughan_typeI_bound_of_inner_bound 2 6 F
    (fun d => ‖∑ m ∈ Finset.Ioc 0 (6 / d),
      (ArithmeticFunction.log m : ℂ) * F (d * m)‖) ?_
  intro d _hd
  rfl

/-- Real-to-complex Type I bridge at `U = 2`, `N = 5`, matching the double sum
of `VaughanHeathBrownKitCore.vaughan_typeI_double_sum`. -/
theorem demo_typeI_ofReal (F : Nat → ℝ) :
    vaughanTypeIComplex 2 5 (fun n => (F n : ℂ)) =
      (GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughanTypeISum 2 5 F : ℂ) :=
  vaughan_typeI_ofReal 2 5 F

/-- Type II triple sum equals the bilinear sum at `U = 2`, `V = 2`, `N = 6`. -/
theorem demo_typeII_bilinear_regroup (F : Nat → ℂ) :
    vaughanTypeIITriple 2 2 6 F = vaughanTypeIIBilinear 2 2 6 F :=
  vaughan_typeII_bilinear_regroup 2 2 6 F

/-- Real-to-complex Type II bridge at `U = 2`, `V = 2`, `N = 6`, matching the
triple sum of `VaughanHeathBrownKitCore.vaughan_typeII_double_sum`. -/
theorem demo_typeII_ofReal (F : Nat → ℝ) :
    vaughanTypeIITriple 2 2 6 (fun n => (F n : ℂ)) =
      (GoldbachCircleToolkit.VaughanHeathBrownKitCore.vaughanTypeIISum 2 2 6 F : ℂ) :=
  vaughan_typeII_ofReal 2 2 6 F

/-- Gram-form Type II dispersion bound at `U = 2`, `V = 2`, `N = 6`,
specializing to the coefficient square mass and the rectangle kernel. -/
theorem demo_typeII_dispersion_bound (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear 2 2 6 F‖ ^ 2 ≤
      (∑ u ∈ Finset.Ioc 2 6,
          ‖((ArithmeticFunction.moebius u : ℝ) : ℂ)‖ ^ 2) *
        (∑ v1 ∈ Finset.Ioc 2 6, ∑ v2 ∈ Finset.Ioc 2 6,
          vaughanTypeIIDivisorCoeff 2 v1 * star (vaughanTypeIIDivisorCoeff 2 v2) *
            ∑ u ∈ Finset.Ioc 2 6,
              vaughanTypeIIKernel 6 F u v1 * star (vaughanTypeIIKernel 6 F u v2)).re :=
  vaughan_typeII_dispersion_bound 2 2 6 F

/-- Cardinality form of the Gram dispersion bound at `U = 2`, `V = 2`, `N = 6`. -/
theorem demo_typeII_dispersion_bound_card (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear 2 2 6 F‖ ^ 2 ≤
      ((Finset.Ioc 2 6).card : ℝ) *
        (∑ v1 ∈ Finset.Ioc 2 6, ∑ v2 ∈ Finset.Ioc 2 6,
          vaughanTypeIIDivisorCoeff 2 v1 * star (vaughanTypeIIDivisorCoeff 2 v2) *
            ∑ u ∈ Finset.Ioc 2 6,
              vaughanTypeIIKernel 6 F u v1 * star (vaughanTypeIIKernel 6 F u v2)).re :=
  vaughan_typeII_dispersion_bound_card 2 2 6 F

/-- Row-energy form of dispersion at `U = 2`, `V = 2`, `N = 6`, keeping the
Moebius square mass in front. -/
theorem demo_typeII_energy_bound (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear 2 2 6 F‖ ^ 2 ≤
      (∑ u ∈ Finset.Ioc 2 6,
          ‖((ArithmeticFunction.moebius u : ℝ) : ℂ)‖ ^ 2) *
        ∑ u ∈ Finset.Ioc 2 6,
          ‖∑ v ∈ Finset.Ioc 2 (6 / u),
            vaughanTypeIIDivisorCoeff 2 v * F (u * v)‖ ^ 2 :=
  vaughan_typeII_energy_bound 2 2 6 F

/-- Cardinality form of the row-energy bound at `U = 2`, `V = 2`, `N = 6`. -/
theorem demo_typeII_energy_bound_card (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear 2 2 6 F‖ ^ 2 ≤
      ((Finset.Ioc 2 6).card : ℝ) *
        ∑ u ∈ Finset.Ioc 2 6,
          ‖∑ v ∈ Finset.Ioc 2 (6 / u),
            vaughanTypeIIDivisorCoeff 2 v * F (u * v)‖ ^ 2 :=
  vaughan_typeII_energy_bound_card 2 2 6 F

/-- The first two dyadic blocks are `{2, 3}` and `{4, 5, 6, 7}`. -/
theorem demo_dyadicBlock_one : vaughanDyadicBlock 1 = {2, 3} := by decide

/-- The second dyadic block has four elements. -/
theorem demo_dyadicBlock_two : vaughanDyadicBlock 2 = {4, 5, 6, 7} := by decide

/-- Exact dyadic decomposition of the Type II bilinear sum at `U = 2`, `V = 2`,
`N = 8`. -/
theorem demo_typeII_dyadic_decomposition (F : Nat → ℂ) :
    vaughanTypeIIBilinear 2 2 8 F =
      ∑ i ∈ Finset.range (Nat.log 2 8 + 1), vaughanTypeIIDyadicBlock 2 2 8 F i :=
  vaughan_typeII_dyadic_decomposition 2 2 8 F

/-- Dyadic dispersion bound at `U = 2`, `V = 2`, `N = 8`:
`‖Type II‖ ^ 2 ≤ (Nat.log 2 8 + 1) * ∑ u ∈ (2, 8], u * ‖row u‖ ^ 2`. -/
theorem demo_typeII_dyadic_dispersion_bound (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear 2 2 8 F‖ ^ 2 ≤
      ((Nat.log 2 8 + 1 : ℕ) : ℝ) *
        ∑ u ∈ Finset.Ioc 2 8, ((u : Nat) : ℝ) *
          ‖∑ v ∈ Finset.Ioc 2 (8 / u),
              vaughanTypeIIDivisorCoeff 2 v * F (u * v)‖ ^ 2 :=
  vaughan_typeII_dyadic_dispersion_bound 2 2 8 F

/-- For the zero family the Type II large-value set at threshold `1` is empty. -/
theorem demo_largeValueSet_zero :
    vaughanTypeIILargeValueSet 2 2 8 (fun (_ : Unit) (_ : Nat) => (0 : ℂ)) 1 = ∅ := by
  ext r
  rw [mem_vaughanTypeIILargeValueSet]
  simp [vaughanTypeIIBilinear]

/-- Halász–Montgomery large-values bound for a one-frequency family at
`U = 2`, `V = 2`, `N = 8`, `V₀ = 1`. -/
theorem demo_typeII_large_values_bound (F : Unit → Nat → ℂ) :
    (1 : ℝ) ^ 2 * ((vaughanTypeIILargeValueSet 2 2 8 F 1).card : ℝ) ^ 2 ≤
      (∑ u : {u : Nat // u ∈ Finset.Ioc 2 8},
          ‖((ArithmeticFunction.moebius u.1 : ℝ) : ℂ)‖ ^ 2) *
        ∑ r1 ∈ vaughanTypeIILargeValueSet 2 2 8 F 1,
          ∑ r2 ∈ vaughanTypeIILargeValueSet 2 2 8 F 1,
            ‖GoldbachCircleToolkit.LargeSieveDispersion.gramEntry
              (vaughanTypeIIFrequencyMatrix 2 2 8 F) r1 r2‖ :=
  vaughan_typeII_large_values_bound 2 2 8 F (by norm_num)

/-- Cardinality form of the Type II large-values bound at `U = 2`, `V = 2`,
`N = 8`, `V₀ = 1`. -/
theorem demo_typeII_large_values_bound_card (F : Unit → Nat → ℂ) :
    (1 : ℝ) ^ 2 * ((vaughanTypeIILargeValueSet 2 2 8 F 1).card : ℝ) ^ 2 ≤
      ((Finset.Ioc 2 8).card : ℝ) *
        ∑ r1 ∈ vaughanTypeIILargeValueSet 2 2 8 F 1,
          ∑ r2 ∈ vaughanTypeIILargeValueSet 2 2 8 F 1,
            ‖GoldbachCircleToolkit.LargeSieveDispersion.gramEntry
              (vaughanTypeIIFrequencyMatrix 2 2 8 F) r1 r2‖ :=
  vaughan_typeII_large_values_bound_card 2 2 8 F (by norm_num)

end GoldbachCircleToolkitExamples.VaughanLargeSieveBridgeKitCoreDemo

#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeI_norm_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeI_norm_bound_expanded
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeI_bound_of_inner_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeI_ofReal
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_ofReal
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_bilinear_regroup
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_dispersion_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_dispersion_bound_card
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_energy_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_energy_bound_card
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_dyadic_decomposition
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_dyadic_dispersion_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.mem_vaughanTypeIILargeValueSet
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_large_values_bound
#print axioms GoldbachCircleToolkit.VaughanLargeSieveBridge.vaughan_typeII_large_values_bound_card
