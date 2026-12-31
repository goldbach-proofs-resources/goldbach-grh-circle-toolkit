/- Worked example for IdealComparisonKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.IdealComparisonKit

/-! A perturbation of generators by quadratic terms does not change
the generated ideal inside the Jacobson radical. -/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.IdealComparison

theorem generatorsModuloSquareDemo {R ι : Type*} [CommRing R] [Finite ι]
    (s t : ι → R) (hs : Ideal.span (Set.range s) ≤ Ring.jacobson R)
    (ht : ∀ i, t i - s i ∈ Ideal.span (Set.range s) ^ 2) :
    Ideal.span (Set.range s) = Ideal.span (Set.range t) := by
  let I := Ideal.span (Set.range s)
  let J := Ideal.span (Set.range t)
  have h : I ≤ J ⊔ I ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : t i - (t i - s i) ∈ J ⊔ I ^ 2 :=
      Ideal.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
        (Submodule.mem_sup_right (ht i))
    rwa [sub_sub_cancel] at hi
  apply le_antisymm
  · have fg : I.FG := Submodule.fg_span (Set.finite_range s)
    simpa only [Ideal.map_id] using
      (le_sup_sq_iff_map_le fg).mp h R (RingHom.id R) (fun _ hx => hs hx)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hd : t i - s i ∈ I := Ideal.pow_le_self two_ne_zero (ht i)
    change t i ∈ I
    simpa only [sub_add_cancel] using I.add_mem hd (Ideal.subset_span ⟨i, rfl⟩)

end GoldbachCircleToolkitExamples
