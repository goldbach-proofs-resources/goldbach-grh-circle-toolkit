import GoldbachCircleToolkit.LargeSieveDispersionKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.LargeSieveDispersionKitCore`

Concrete finite-dimensional instantiations of the four engines:

* `fourC` is the `2 × 2` kernel `[[1, 3], [2, 4]]` with row sums `4, 6` and column
  sums `3, 7`; `schur_test_l2` gives a bound with `R = 6`, `S = 7`.
* `duality_principle_l2` transfers the Schur bound to the conjugate-transpose kernel.
* `diagC` is `diag(1, 2)` and `diagA = (2, 0)`; the large-value set at `V = 1` is `{0}`.
  The Halász–Montgomery main inequality, its diagonal/off-diagonal split, and both scalar
  corollaries are instantiated on this data.
* The bilinear dispersion identity and bound are instantiated on the same `2 × 2` kernels.
-/

noncomputable section

open scoped BigOperators

namespace GoldbachCircleToolkitExamples.LargeSieveDispersionKitCoreDemo

open GoldbachCircleToolkit.LargeSieveDispersion

/-- The `2 × 2` kernel `[[1, 3], [2, 4]]` with row sums `4, 6` and column sums `3, 7`. -/
def fourC : Fin 2 → Fin 2 → ℂ := fun i j => ((i.val + 2 * j.val + 1 : ℕ) : ℂ)

/-- Diagonal kernel `diag(1, 2)` on `Fin 2`. -/
def diagC : Fin 2 → Fin 2 → ℂ := fun i j => if i = j then ((i.val + 1 : ℕ) : ℂ) else 0

/-- Vector `(2, 0)` used to produce a one-point large-value set in `diagC`. -/
def diagA : Fin 2 → ℂ := fun i => if i = 0 then 2 else 0

/-- The diagonal kernel `diag(1, 2)` has norms `1` and `2` on the two diagonal entries. -/
theorem demo_gramEntry_diag :
    gramEntry diagC 0 0 = 1 ∧ gramEntry diagC 0 1 = 0 := by
  constructor <;> simp [gramEntry, diagC]

/-- The large-value set of `diagC` at `a = (2, 0)` and threshold `V = 1` is `{0}`. -/
theorem demo_largeValueSet_diag : largeValueSet diagC diagA 1 = {0} := by
  ext i
  fin_cases i <;> simp [largeValueSet, diagC, diagA]

/-- Row and column bounds for `fourC` at `R = 6`, `S = 7`. -/
theorem demo_schur_four (a : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖∑ j : Fin 2, fourC i j * a j‖ ^ 2 ≤
      6 * 7 * ∑ j : Fin 2, ‖a j‖ ^ 2 := by
  refine schur_test_l2 fourC a (R := 6) (S := 7) (by norm_num) ?_ ?_
  · intro i
    fin_cases i <;> simp [fourC, Fin.sum_univ_two] <;> norm_num
  · intro j
    fin_cases j <;> simp [fourC, Fin.sum_univ_two] <;> norm_num

/-- First direction of finite `L²` duality for `fourC` with `Δ = 42`. -/
theorem demo_duality_four (a : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖∑ j : Fin 2, fourC i j * a j‖ ^ 2 ≤
      42 * ∑ j : Fin 2, ‖a j‖ ^ 2 := by
  have h := demo_schur_four a
  norm_num at h
  simpa using h

/-- Both directions of finite `L²` duality packaged for `fourC` and `Δ = 42`. -/
theorem demo_duality_iff :
    (∀ a : Fin 2 → ℂ, ∑ i : Fin 2, ‖∑ j : Fin 2, fourC i j * a j‖ ^ 2 ≤
        42 * ∑ j : Fin 2, ‖a j‖ ^ 2) ↔
      (∀ b : Fin 2 → ℂ, ∑ j : Fin 2, ‖∑ i : Fin 2, star (fourC i j) * b i‖ ^ 2 ≤
        42 * ∑ i : Fin 2, ‖b i‖ ^ 2) :=
  duality_principle_l2 fourC (by norm_num)

/-- The conjugate-transpose bound obtained from the Schur estimate via duality. -/
theorem demo_duality_adjoint_bound (b : Fin 2 → ℂ) :
    ∑ j : Fin 2, ‖∑ i : Fin 2, star (fourC i j) * b i‖ ^ 2 ≤
      42 * ∑ i : Fin 2, ‖b i‖ ^ 2 :=
  (duality_principle_l2 fourC (Δ := 42) (by norm_num)).mp demo_duality_four b

/-- Halász–Montgomery large-values inequality on `diagC`, `diagA`, `V = 1`. -/
theorem demo_halasz_montgomery :
    (1 : ℝ) ^ 2 * ((largeValueSet diagC diagA 1).card : ℝ) ^ 2 ≤
      (∑ j : Fin 2, ‖diagA j‖ ^ 2) *
        ∑ i1 ∈ largeValueSet diagC diagA 1,
          ∑ i2 ∈ largeValueSet diagC diagA 1, ‖gramEntry diagC i1 i2‖ :=
  halasz_montgomery_large_values diagC diagA (by norm_num)

/-- Diagonal/off-diagonal split on `diagC`, `diagA`, `V = 1`. -/
theorem demo_halasz_offdiag_split :
    (1 : ℝ) ^ 2 * ((largeValueSet diagC diagA 1).card : ℝ) ^ 2 ≤
      (∑ j : Fin 2, ‖diagA j‖ ^ 2) *
        ((∑ i1 ∈ largeValueSet diagC diagA 1, ∑ j : Fin 2, ‖diagC i1 j‖ ^ 2) +
          ∑ i1 ∈ largeValueSet diagC diagA 1,
            ∑ i2 ∈ (largeValueSet diagC diagA 1).erase i1, ‖gramEntry diagC i1 i2‖) :=
  halasz_montgomery_offdiag_split diagC diagA (by norm_num)

/-- Scalar row-max corollary on `diagC`, `diagA`, `V = 1` with `M = 1`. -/
theorem demo_halasz_row_max :
    (1 : ℝ) ^ 2 * ((largeValueSet diagC diagA 1).card : ℝ) ^ 2 ≤
      (∑ j : Fin 2, ‖diagA j‖ ^ 2) * (((largeValueSet diagC diagA 1).card : ℝ) * 1) := by
  refine halasz_montgomery_row_max diagC diagA (V := 1) (M := 1) (by norm_num) ?_
  intro i1 hi1
  rw [demo_largeValueSet_diag] at hi1 ⊢
  simp at hi1
  subst i1
  simp [gramEntry, diagC]

/-- Scalar diagonal/off-diagonal corollary on `diagC`, `diagA`, `V = 1` with `D = 1`, `δ = 0`. -/
theorem demo_halasz_diag_offdiag :
    (1 : ℝ) ^ 2 * ((largeValueSet diagC diagA 1).card : ℝ) ^ 2 ≤
      (∑ j : Fin 2, ‖diagA j‖ ^ 2) *
        (((largeValueSet diagC diagA 1).card : ℝ) * 1 +
          ((largeValueSet diagC diagA 1).card : ℝ) *
            (((largeValueSet diagC diagA 1).card : ℝ) - 1) * 0) := by
  refine halasz_montgomery_diag_offdiag diagC diagA (V := 1) (D := 1) (δ := 0)
    (by norm_num) ?_ ?_
  · intro i hi
    rw [demo_largeValueSet_diag] at hi
    simp at hi
    subst i
    simp [diagC, Fin.sum_univ_two]
  · intro i1 hi1 i2 hi2 hne
    rw [demo_largeValueSet_diag] at hi1 hi2
    simp at hi1 hi2
    subst i1
    subst i2
    exact absurd rfl hne

/-- The complex dispersion double sum of `diagC` is the real row energy. -/
theorem demo_bilinear_energy_eq (b : Fin 2 → ℂ) :
    (∑ n1 : Fin 2, ∑ n2 : Fin 2, b n1 * star (b n2) *
        ∑ m : Fin 2, diagC m n1 * star (diagC m n2)) =
      ((∑ m : Fin 2, ‖∑ n : Fin 2, b n * diagC m n‖ ^ 2 : ℝ) : ℂ) := by
  simpa using bilinear_dispersion_energy_eq (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) b diagC

/-- Bilinear dispersion bound on `diagC` for arbitrary weights `a, b` on `Fin 2`. -/
theorem demo_bilinear_dispersion (a b : Fin 2 → ℂ) :
    ‖∑ m : Fin 2, a m * ∑ n : Fin 2, b n * diagC m n‖ ^ 2 ≤
      (∑ m : Fin 2, ‖a m‖ ^ 2) *
        (∑ n1 : Fin 2, ∑ n2 : Fin 2, b n1 * star (b n2) *
          ∑ m : Fin 2, diagC m n1 * star (diagC m n2)).re := by
  simpa using bilinear_dispersion_bound (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) a b diagC

end GoldbachCircleToolkitExamples.LargeSieveDispersionKitCoreDemo

#print axioms GoldbachCircleToolkit.LargeSieveDispersion.duality_principle_l2
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.schur_test_l2
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.halasz_montgomery_large_values
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.halasz_montgomery_offdiag_split
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.halasz_montgomery_row_max
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.halasz_montgomery_diag_offdiag
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq
#print axioms GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound
