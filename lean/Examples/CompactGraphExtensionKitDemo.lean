/- Worked example for CompactGraphExtensionKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CompactGraphExtensionKit

namespace GoldbachCircleToolkitExamples.CompactGraphExtensionKit
open GoldbachCircleToolkit.CompactGraphExtension

/-- A finite quotient of a dense group extends across the ambient group
when its kernel contains the inverse image of an open subgroup.
The extension still kills that subgroup and remains surjective. -/
theorem finiteQuotientDemo {D G H : Type*} [Group D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [Finite H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (ι : D →* G) (hd : DenseRange ι) (σ : D →* H) (hs : Function.Surjective σ)
    (N : Subgroup G) (ho : IsOpen (N : Set G)) (hk : ∀ d, ι d ∈ N → σ d = 1) :
    ∃ f : G →* H, Continuous f ∧ (∀ d, f (ι d) = σ d) ∧ Function.Surjective f ∧ N ≤ f.ker := by
  obtain ⟨f,⟨hf,he⟩,_⟩ := existsUnique_extension_of_finite_range ι σ hd
    (Set.toFinite _) (ho.mem_nhds N.one_mem) hk
  refine ⟨f,hf,he,?_,?_⟩
  · intro h
    obtain ⟨d,rfl⟩ := hs h
    exact ⟨ι d,he d⟩
  intro g hg
  change f g = 1
  by_contra h
  have hv := (ho.inter (isClosed_singleton.isOpen_compl.preimage hf)).mem_nhds
    (show g ∈ (N : Set G) ∩ f ⁻¹' ({1} : Set H)ᶜ from ⟨hg,h⟩)
  obtain ⟨_,⟨ha,hb⟩,d,rfl⟩ := (mem_closure_iff_nhds.mp (hd g)) _ hv
  exact hb ((he d).trans (hk d ha))

end GoldbachCircleToolkitExamples.CompactGraphExtensionKit
