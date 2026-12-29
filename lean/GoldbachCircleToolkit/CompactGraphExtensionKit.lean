/-
Extend a homomorphism uniquely along a dense homomorphism by closing its graph.
Main results include CompactGraphExtension.isClosedMap_fst_on, CompactGraphExtension.existsUnique_extension, CompactGraphExtension.existsUnique_extension_of_finite_range.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
/-
Compact graph extension for group homomorphisms.

The main theorem extends a homomorphism along any dense homomorphism.
Only the image in the target must lie in a compact set. The source need
not be compact, and the dense homomorphism need not be injective.

Original toolkit generalization of the contributors' closed graph and
open-kernel arguments. The implementation uses only Mathlib.
-/

import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Maps.Proper.Basic

namespace GoldbachCircleToolkit.CompactGraphExtension

open Topology

/-- A closed relation with relatively compact second projection has a
closed first projection, also on every relatively closed subset. -/
theorem isClosedMap_fst_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (X × Y)} (hs : IsClosed S) {K : Set Y} (hk : IsCompact K)
    (hsub : ∀ x ∈ S, x.2 ∈ K) :
    IsClosedMap (fun x : S => x.val.1) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let j : X × K → X × Y := fun p => (p.1,p.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  intro C hc
  have he : (fun x : S => x.val.1) '' C =
      Prod.fst '' (j ⁻¹' (Subtype.val '' C)) := by
    ext x
    constructor
    · rintro ⟨s,hsc,rfl⟩
      exact ⟨(s.val.1,⟨s.val.2,hsub s.val s.property⟩),⟨s,hsc,rfl⟩,rfl⟩
    rintro ⟨p,⟨s,hsc,hs'⟩,rfl⟩
    exact ⟨s,hsc,congrArg Prod.fst hs'⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((hs.isClosedEmbedding_subtypeVal.isClosedMap _ hc).preimage hj)

variable {D G H : Type*} [Group D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- If small source values force small target values, the closure of the
joint image of the two homomorphisms is the graph of the unique extension.
No topology on the parameter group is required. -/
theorem existsUnique_extension (ι : D →* G) (σ : D →* H) (hd : DenseRange ι)
    (hb : ∃ K : Set H, IsCompact K ∧ ∀ d, σ d ∈ K)
    (hsmall : ∀ V ∈ 𝓝 (1 : H), ∃ U ∈ 𝓝 (1 : G), ∀ d, ι d ∈ U → σ d ∈ V) :
    ∃! f : G →* H, Continuous f ∧ ∀ d, f (ι d) = σ d := by
  let γ := ι.prod σ
  let S := γ.range.topologicalClosure
  obtain ⟨K,hK,hσ⟩ := hb
  have hsub : (S : Set (G × H)) ⊆ Prod.snd ⁻¹' K := by
    apply closure_minimal _ (hK.isClosed.preimage continuous_snd)
    rintro _ ⟨d,rfl⟩
    exact hσ d
  let p := (MonoidHom.fst G H).comp S.subtype
  let q := (MonoidHom.snd G H).comp S.subtype
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hp : IsClosedMap p :=
    isClosedMap_fst_on γ.range.isClosed_topologicalClosure hK (fun _ hx => hsub hx)
  let point (d : D) : S := ⟨γ d,subset_closure (show γ d ∈ γ.range from ⟨d,rfl⟩)⟩
  have ps : Function.Surjective p := by
    have hr : Set.range ι ⊆ Set.range p := by
      rintro _ ⟨d,rfl⟩
      exact ⟨point d,rfl⟩
    exact fun x => closure_minimal hr hp.isClosed_range (hd x)
  have pi : Function.Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    apply eq_bot_iff.mpr
    intro x hx
    change x.val.1 = 1 at hx
    change x = 1
    apply Subtype.ext
    apply Prod.ext hx
    change x.val.2 = 1
    by_contra hne
    obtain ⟨V,J,ho,hj,hv,hxj,hdis⟩ := t2_separation (Ne.symm hne)
    obtain ⟨U,hu,hw⟩ := hsmall V (ho.mem_nhds hv)
    have huj : U ×ˢ J ∈ 𝓝 x.val :=
      prod_mem_nhds (hx.symm ▸ hu) (hj.mem_nhds hxj)
    have hm : x.val ∈ closure (γ.range : Set (G × H)) := x.property
    obtain ⟨y,hy,hy'⟩ := (mem_closure_iff_nhds.mp hm) _ huj
    obtain ⟨d,rfl⟩ := MonoidHom.mem_range.mp hy'
    exact Set.disjoint_left.mp hdis (hw d hy.1) hy.2
  let E := MulEquiv.ofBijective p ⟨pi,ps⟩
  have hc : Continuous E.symm := (E.toEquiv.toHomeomorphOfContinuousClosed cp hp).symm.continuous
  let f := q.comp E.symm.toMonoidHom
  have hf : Continuous f := cq.comp hc
  have he (d : D) : f (ι d) = σ d := by
    change q (E.symm (E (point d))) = σ d
    rw [E.symm_apply_apply]
    rfl
  refine ⟨f,⟨hf,he⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  exact DFunLike.coe_injective (hd.equalizer hg hf (funext fun d => (hg' d).trans (he d).symm))

/-- For a finite image, a single identity neighborhood suffices.
The target group itself can be infinite. -/
theorem existsUnique_extension_of_finite_range (ι : D →* G) (σ : D →* H) (hd : DenseRange ι)
    (hf : (Set.range σ).Finite) {U : Set G} (hu : U ∈ 𝓝 1)
    (hk : ∀ d, ι d ∈ U → σ d = 1) :
    ∃! f : G →* H, Continuous f ∧ ∀ d, f (ι d) = σ d := by
  apply existsUnique_extension ι σ hd ⟨_,hf.isCompact,Set.mem_range_self⟩
  exact fun _ hv => ⟨U,hu,fun d h => (hk d h).symm ▸ mem_of_mem_nhds hv⟩

end GoldbachCircleToolkit.CompactGraphExtension
