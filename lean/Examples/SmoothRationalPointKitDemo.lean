import GoldbachCircleToolkit.SmoothRationalPointKit

/-!
Applications by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.SmoothRationalPointKit

variable (k : Type*) {B : Type*} [Field k] [IsSepClosed k] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B]

/-- Descend simultaneous nonvanishing from a single point over any extension field. -/
theorem descendDemo {K : Type*} [Field K] [Algebra k K] {ι : Type*}
    (s : Finset ι) (f : ι → B) (y : B →ₐ[k] K) (hy : ∀ i ∈ s, y (f i) ≠ 0) :
    ∃ x : B →ₐ[k] k, ∀ i ∈ s, x (f i) ≠ 0 := by
  apply (exists_simultaneous_iff k s f).mpr
  intro h
  exact Finset.prod_ne_zero_iff.mpr hy (by rw [← map_prod, h, map_zero])

/-- With no constraints, recover a rational point on any nonempty smooth affine scheme. -/
theorem emptyFamilyDemo [Nontrivial B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨x, _⟩ := (exists_simultaneous_iff k (∅ : Finset Unit) (fun _ => (0 : B))).mpr
    (by simp)
  exact ⟨x⟩

/-- Two maps into a smooth algebra agree if all rational evaluations agree. -/
theorem mapsDemo {R : Type*} [CommRing R] [Algebra k R] (g h : R →ₐ[k] B)
    (he : ∀ x : B →ₐ[k] k, x.comp g = x.comp h) : g = h := by
  apply AlgHom.ext
  intro a
  exact eq_of_eval_eq k (fun x => DFunLike.congr_fun (he x) a)

end GoldbachCircleToolkit.SmoothRationalPointKit
