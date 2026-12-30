/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Simple tensors in a span of blocks

For independent left vectors, the right factor of a nonzero simple tensor
determines exactly which left coordinates are allowed. The right subspaces
may intersect and the index set need not be finite.
-/

namespace GoldbachCircleToolkit.PairedTensorSpan

open TensorProduct Submodule

variable {k I U V : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

/-- The span of the tensors whose left factor is a distinguished vector and whose
right factor belongs to the corresponding subspace. -/
def blockSpan (y : I → U) (H : I → Submodule k V) : Submodule k (U ⊗[k] V) :=
  span k {t | ∃ i w, w ∈ H i ∧ y i ⊗ₜ[k] w = t}

variable {y : I → U} {H : I → Submodule k V} {u : U} {v : V}

private theorem left_mem (hv : v ≠ 0) (hm : u ⊗ₜ[k] v ∈ blockSpan y H) :
    u ∈ span k (Set.range y) := by
  have hv' : v ∉ (⊥ : Submodule k V) := by simpa using hv
  obtain ⟨g, _, hg⟩ := LinearMap.exists_extend_of_notMem (K := k) 0 hv' (1 : k)
  let L := (TensorProduct.rid k U).toLinearMap.comp (g.lTensor U)
  have hL : blockSpan y H ≤ (span k (Set.range y)).comap L := by
    apply span_le.mpr
    rintro _ ⟨i, w, _, rfl⟩
    change g w • y i ∈ span k (Set.range y)
    exact smul_mem _ _ (subset_span (Set.mem_range_self i))
  have hu : g v • u ∈ span k (Set.range y) := hL hm
  rwa [hg, one_smul] at hu

private theorem mem_of_coordinate (hy : LinearIndependent k y)
    (hm : u ⊗ₜ[k] v ∈ blockSpan y H) (c : I →₀ k)
    (hc : (c.sum fun i a => a • y i) = u) (i : I) (hi : i ∈ c.support) : v ∈ H i := by
  classical
  let P := span k (y '' {j : I | j ≠ i})
  have hi' : y i ∉ P := hy.notMem_span_image (s := {j : I | j ≠ i}) (by simp)
  obtain ⟨f, hf, hfi⟩ := LinearMap.exists_extend_of_notMem (0 : P →ₗ[k] k) hi' 1
  have hz (j : I) (hj : j ≠ i) : f (y j) = 0 :=
    LinearMap.congr_fun hf ⟨y j, subset_span ⟨j, hj, rfl⟩⟩
  let L := (TensorProduct.lid k V).toLinearMap.comp (f.rTensor V)
  have hL : blockSpan y H ≤ (H i).comap L := by
    apply span_le.mpr
    rintro _ ⟨j, w, hw, rfl⟩
    change f (y j) • w ∈ H i
    by_cases hji : j = i
    · subst j
      exact smul_mem _ _ hw
    · simp [hz j hji]
  have hfu : f u = c i := by
    rw [← hc, Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem i hi]
    · simp [hfi]
    · intro j _ hji
      simp [hz j hji]
  have hfv : f u • v ∈ H i := hL hm
  rw [hfu] at hfv
  exact (H i).smul_mem_iff (Finsupp.mem_support_iff.mp hi) |>.mp hfv

/-- Given the left coordinates, the possible right factors form the intersection
of the subspaces indexed by their support. This also covers empty support. -/
theorem tmul_sum_mem_block_span_iff (hy : LinearIndependent k y) (c : I →₀ k) :
    (c.sum fun i a => a • y i) ⊗ₜ[k] v ∈ blockSpan y H ↔
      ∀ i ∈ c.support, v ∈ H i := by
  refine ⟨fun hm => mem_of_coordinate hy hm c rfl, fun hv => ?_⟩
  change (TensorProduct.mk k U V).flip v (c.sum fun i a => a • y i) ∈ blockSpan y H
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul]
  exact smul_mem _ _ (subset_span ⟨i, v, hv i hi, rfl⟩)

/-- A nonzero right factor selects all and only the blocks that contain it.
Only finitely many left coordinates participate in each individual tensor. -/
theorem tmul_mem_block_span_iff (hy : LinearIndependent k y) (hv : v ≠ 0) :
    u ⊗ₜ[k] v ∈ blockSpan y H ↔ u ∈ span k (y '' {i | v ∈ H i}) := by
  constructor
  · intro hm
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (left_mem hv hm)
    rw [← hc, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => smul_mem _ _ (subset_span ?_)
    exact ⟨i, mem_of_coordinate hy hm c hc i hi, rfl⟩
  · intro hu
    have hL : span k (y '' {i | v ∈ H i}) ≤
        (blockSpan y H).comap ((TensorProduct.mk k U V).flip v) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, v, hi, rfl⟩
    exact hL hu

/-- For paired generators, equal right lines permit arbitrary mixing of the
corresponding left vectors. Zero right generators contribute nothing. -/
theorem tmul_mem_paired_span_iff (hy : LinearIndependent k y) (h : I → V) (hv : v ≠ 0) :
    u ⊗ₜ[k] v ∈ span k (Set.range fun i => y i ⊗ₜ[k] h i) ↔
      u ∈ span k (y '' {i | v ∈ span k ({h i} : Set V)}) := by
  let L := fun i => span k ({h i} : Set V)
  have he : span k (Set.range fun i => y i ⊗ₜ[k] h i) = blockSpan y L := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨i, h i, mem_span_singleton_self _, rfl⟩
    · apply span_le.mpr
      rintro _ ⟨i, w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
      rw [tmul_smul]
      exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  rw [he]
  exact tmul_mem_block_span_iff hy hv

/-- When distinct right subspaces meet only at zero, every nonzero simple
tensor in the span belongs to a unique block. -/
theorem exists_unique_block (hy : LinearIndependent k y)
    (hd : Pairwise fun i j => Disjoint (H i) (H j))
    (hu : u ≠ 0) (hv : v ≠ 0) (hm : u ⊗ₜ[k] v ∈ blockSpan y H) :
    ∃! i, u ∈ span k ({y i} : Set U) ∧ v ∈ H i := by
  have hm' := (tmul_mem_block_span_iff hy hv).mp hm
  obtain ⟨i, hi⟩ : ∃ i, v ∈ H i := by
    by_contra! he
    exact hu (by simpa [he] using hm')
  have uniq (j : I) (hj : v ∈ H j) : j = i := by
    by_contra hji
    exact hv (Submodule.disjoint_def.mp (hd hji) v hj hi)
  refine ⟨i, ⟨span_mono ?_ hm', hi⟩, fun j hj => uniq j hj.2⟩
  rintro _ ⟨j, hj, rfl⟩
  exact Set.mem_singleton_iff.mpr (congrArg y (uniq j hj))

end GoldbachCircleToolkit.PairedTensorSpan
