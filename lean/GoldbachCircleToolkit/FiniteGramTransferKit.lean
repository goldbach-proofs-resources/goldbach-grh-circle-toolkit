/-
Copyright (c) 2026 YueNing0327. Released under Apache-2.0.

Adapted from the contributor's FiniteGramTransfer.lean. For a finite family
in any real inner product space, one symmetric matrix J represents both
the Gram form and the difference from the coefficient dot product.
Main interfaces: realize_family, realize_linear_images and realize_rows.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.NoncommRing

namespace GoldbachCircleToolkit.FiniteGramTransfer

open Matrix
open scoped MatrixOrder InnerProductSpace

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Complement of the square root of the full finite Gram matrix.
The proxy need not be a projection or positive semidefinite. -/
def proxy (G : Matrix I I ℝ) : Matrix I I ℝ := 1 - CFC.sqrt G

theorem proxy_symmetric (G : Matrix I I ℝ) : (proxy G).IsSymm :=
  Matrix.isSymm_one.sub (CFC.sqrt_nonneg G).posSemidef.1.isSymm

/-- The squared residual recovers the original form. -/
theorem high_gram (G : Matrix I I ℝ) (hg : G.PosSemidef) :
    (1 - proxy G)ᵀ * (1 - proxy G) = G := by
  have hs : (CFC.sqrt G).IsSymm := (CFC.sqrt_nonneg G).posSemidef.1.isSymm
  unfold proxy
  rw [sub_sub_cancel, hs.eq, CFC.sqrt_mul_sqrt_self G hg.nonneg]

/-- The same matrix also represents the signed defect from the identity. -/
theorem low_gram (G : Matrix I I ℝ) (hg : G.PosSemidef) :
    2 * proxy G - proxy G ^ 2 = 1 - G := by
  have h := CFC.sq_sqrt G hg.nonneg
  unfold proxy
  calc
    _ = 1 - (CFC.sqrt G)^2 := by noncomm_ring
    _ = 1 - G := by rw [h]

/-- Dot product of residuals as a Gram pairing. -/
theorem high_bilinear (G : Matrix I I ℝ) (hg : G.PosSemidef) (x y : I → ℝ) :
    (x - proxy G *ᵥ x) ⬝ᵥ (y - proxy G *ᵥ y) = x ⬝ᵥ G *ᵥ y := by
  have h := congrArg (fun A : Matrix I I ℝ => x ⬝ᵥ A *ᵥ y) (high_gram G hg)
  change x ⬝ᵥ ((1 - proxy G)ᵀ * (1 - proxy G)) *ᵥ y = x ⬝ᵥ G *ᵥ y at h
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h
  simpa only [sub_mulVec, one_mulVec] using h

/-- The difference between the coefficient dot product and the Gram pairing. -/
theorem low_bilinear (G : Matrix I I ℝ) (hg : G.PosSemidef) (x y : I → ℝ) :
    ((2 * proxy G - proxy G ^ 2) *ᵥ x) ⬝ᵥ y = x ⬝ᵥ y - x ⬝ᵥ G *ᵥ y := by
  rw [low_gram G hg, sub_mulVec, one_mulVec, sub_dotProduct]
  have hs := hg.1.isSymm
  rw [dotProduct_mulVec, ← vecMul_transpose G x, hs.eq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The matrix works simultaneously for all coefficient pairs. The family
need not be independent and the ambient space need not be finite dimensional. -/
theorem realize_family (v : I → E) :
    ∃ J : Matrix I I ℝ, J.IsSymm ∧
      (1 - J)ᵀ * (1 - J) = gram ℝ v ∧ 2 * J - J ^ 2 = 1 - gram ℝ v ∧
      ∀ x y : I → ℝ,
        (x - J *ᵥ x) ⬝ᵥ (y - J *ᵥ y) =
          ⟪∑ i, x i • v i, ∑ i, y i • v i⟫_ℝ ∧
        ((2 * J - J ^ 2) *ᵥ x) ⬝ᵥ y = x ⬝ᵥ y -
          ⟪∑ i, x i • v i, ∑ i, y i • v i⟫_ℝ := by
  have hg := Matrix.posSemidef_gram ℝ v
  refine ⟨proxy (gram ℝ v), proxy_symmetric _, high_gram _ hg, low_gram _ hg, ?_⟩
  intro x y
  have h : x ⬝ᵥ (gram ℝ v) *ᵥ y = ⟪∑ i, x i • v i, ∑ i, y i • v i⟫_ℝ := by
    simpa using (Matrix.star_dotProduct_gram_mulVec v x y)
  rw [high_bilinear _ hg, low_bilinear _ hg, h]
  exact ⟨rfl, rfl⟩

/-- Transfer pairings of linear images without a continuity assumption on
the map or a basis assumption on the input vectors. -/
theorem realize_linear_images {D : Type*} [AddCommGroup D] [Module ℝ D]
    (A : D →ₗ[ℝ] E) (e : I → D) :
    ∃ J : Matrix I I ℝ, J.IsSymm ∧ ∀ x y : I → ℝ,
      (x - J *ᵥ x) ⬝ᵥ (y - J *ᵥ y) =
        ⟪A (∑ i, x i • e i), A (∑ i, y i • e i)⟫_ℝ ∧
      ((2 * J - J ^ 2) *ᵥ x) ⬝ᵥ y = x ⬝ᵥ y -
        ⟪A (∑ i, x i • e i), A (∑ i, y i • e i)⟫_ℝ := by
  obtain ⟨J, hJ, _, _, h⟩ := realize_family (fun i => A (e i))
  refine ⟨J, hJ, fun x y => ?_⟩
  simpa only [map_sum, map_smul] using h x y

/-- Action on coefficients indexed by a finite set of natural numbers. -/
def rowAct (s : Finset ℕ) (J : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ s, J i j * x j

/-- A single symmetric array on the fixed set of indices represents both
forms. The coefficients may vary, for example by a shift of the input. -/
theorem realize_rows (s : Finset ℕ) (v : ℕ → E) :
    ∃ J : ℕ → ℕ → ℝ, (∀ i ∈ s, ∀ j ∈ s, J i j = J j i) ∧
      ∀ x y : ℕ → ℝ,
       (∑ i ∈ s, (x i - rowAct s J x i) * (y i - rowAct s J y i)) =
         ⟪∑ i ∈ s, x i • v i, ∑ i ∈ s, y i • v i⟫_ℝ ∧
       (∑ i ∈ s, (2 * rowAct s J x i - rowAct s J (rowAct s J x) i) * y i) =
         (∑ i ∈ s, x i * y i) - ⟪∑ i ∈ s, x i • v i, ∑ i ∈ s, y i • v i⟫_ℝ := by
  obtain ⟨B, hB, _, _, h⟩ := realize_family (fun i : s => v i.val)
  let J : ℕ → ℕ → ℝ := fun i j =>
    if hi : i ∈ s then (if hj : j ∈ s then B ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0
  have hsub (i j : s) : J i j = B i j := by simp [J, i.property, j.property]
  refine ⟨J, ?_, ?_⟩
  · intro i hi j hj
    rw [hsub ⟨i, hi⟩ ⟨j, hj⟩, hsub ⟨j, hj⟩ ⟨i, hi⟩]
    exact hB.apply _ _
  intro x y
  let restrict (f : ℕ → ℝ) : s → ℝ := fun i => f i.val
  have hact (f : ℕ → ℝ) : B *ᵥ restrict f = restrict (rowAct s J f) := by
    funext i
    simp only [restrict, rowAct, mulVec, dotProduct]
    rw [← Finset.sum_coe_sort s (fun j => J i.val j * f j)]
    exact Finset.sum_congr rfl (fun j _ => by rw [hsub i j])
  have hlow : (2 * B - B ^ 2) *ᵥ restrict x = restrict
      (fun i => 2 * rowAct s J x i - rowAct s J (rowAct s J x) i) := by
    rw [sub_mulVec, two_mul, add_mulVec, sq, ← mulVec_mulVec, hact, hact]
    funext i
    simp [restrict, two_mul]
  have hh := h (restrict x) (restrict y)
  rw [hlow, hact, hact] at hh
  rw [← Finset.sum_coe_sort s (fun i => (x i - rowAct s J x i) * (y i - rowAct s J y i)),
      ← Finset.sum_coe_sort s (fun i => x i • v i),
      ← Finset.sum_coe_sort s (fun i => y i • v i),
      ← Finset.sum_coe_sort s (fun i =>
        (2 * rowAct s J x i - rowAct s J (rowAct s J x) i) * y i),
      ← Finset.sum_coe_sort s (fun i => x i * y i)]
  exact hh

end
end GoldbachCircleToolkit.FiniteGramTransfer
