/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.PairedTensorSpanKit
import Mathlib.LinearAlgebra.StdBasis

/-!
# Mixing two coordinates on a repeated right line

Use the standard coordinate vectors of an infinite product. The first two
right vectors lie on the horizontal axis, and all later ones on the vertical
axis. The sum of the first two left vectors pairs exactly with horizontal
vectors, although it lies on no single coordinate line.
-/

namespace GoldbachCircleToolkitExamples.PairedTensorSpanKit

open GoldbachCircleToolkit.PairedTensorSpan TensorProduct Submodule

/-- The horizontal test is unchanged by any nonzero rescaling of the second
right vector. -/
theorem repeated_lineDemo {k : Type*} [Field k] (d x b : k) (hd : d ≠ 0) :
    let e : ℕ → ℕ → k := fun i => Pi.single i 1
    let h := fun i : ℕ => if i = 0 then ((1 : k), (0 : k)) else
      if i = 1 then (d, 0) else (0, 1)
    let u := e 0 + e 1
    (u ⊗ₜ[k] (x, b) ∈ span k (Set.range fun i => e i ⊗ₜ[k] h i) ↔ b = 0) ∧
      ∀ i, u ∉ span k ({e i} : Set (ℕ → k)) := by
  intro e h u
  have he : LinearIndependent k e := Pi.linearIndependent_single_one ℕ k
  constructor
  · by_cases hv : (x, b) = (0 : k × k)
    · have hb : b = 0 := congrArg Prod.snd hv
      rw [hv, TensorProduct.tmul_zero]
      simp [hb]
    rw [tmul_mem_paired_span_iff he h hv]
    constructor
    · intro hu
      by_contra hb
      have hsub : {i | (x, b) ∈ span k ({h i} : Set (k × k))} ⊆ {i : ℕ | i ≠ 0} := by
        rintro i hi rfl
        obtain ⟨a, ha⟩ := mem_span_singleton.mp hi
        exact hb (by simpa [h] using congrArg Prod.snd ha.symm)
      have hu' := span_mono (Set.image_mono hsub) hu
      apply he.notMem_span_image (s := {i | i ≠ 0}) (x := 0) (by simp)
      have h1 : e 1 ∈ span k (e '' {i | i ≠ 0}) := subset_span ⟨1, one_ne_zero, rfl⟩
      simpa [u] using Submodule.sub_mem _ hu' h1
    · rintro rfl
      unfold u
      refine Submodule.add_mem _ (subset_span ?_) (subset_span ?_)
      · refine ⟨0, ?_, rfl⟩
        exact mem_span_singleton.mpr ⟨x, by simp [h]⟩
      · refine ⟨1, ?_, rfl⟩
        exact mem_span_singleton.mpr ⟨x / d, by simp [h, hd]⟩
  · intro i hi
    obtain ⟨a, ha⟩ := mem_span_singleton.mp hi
    by_cases hi0 : i = 0
    · simpa [u, e, hi0, Pi.single_apply] using congrFun ha 1
    · simpa [u, e, hi0, Ne.symm hi0, Pi.single_apply] using congrFun ha 0

end GoldbachCircleToolkitExamples.PairedTensorSpanKit
