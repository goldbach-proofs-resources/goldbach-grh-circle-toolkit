/-
Construct an intertwining equivalence between completely reducible representations with equal traces.
Main results include TraceRigidity.brauer.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace TraceRigidity
variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]

/-- A subspace preserved by every element of the group. -/
def stable (a : H →* (V ≃ₗ[K] V)) (P : Submodule K V) :=
  ∀ g : H, ∀ x ∈ P, a g x ∈ P

/-- Complete reducibility expressed through stable complements. Compare
`IsSemisimpleModule` for the module over the group algebra. -/
def cr (a : H →* (V ≃ₗ[K] V)) :=
  ∀ P, stable a P → ∃ Q, stable a Q ∧ IsCompl P Q

/-- Apply Mathlib’s `LinearMap.trace` to the underlying linear map of an automorphism. -/
noncomputable def tr [FiniteDimensional K V] (u : V ≃ₗ[K] V) := LinearMap.trace K V u.toLinearMap

/-- The induced group action on a stable subspace. -/
def restrict (a : H →* (V ≃ₗ[K] V)) (P : Submodule K V) (h : stable a P) :
    H →* (P ≃ₗ[K] P) where
  toFun g :=
    { toFun := fun x => ⟨a g x,h g _ x.property⟩
      invFun := fun x => ⟨a g⁻¹ x,h g⁻¹ _ x.property⟩
      left_inv := fun x => Subtype.ext (by
        change a g⁻¹ (a g x.val) = x.val
        rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self])
      right_inv := fun x => Subtype.ext (by
        change a g (a g⁻¹ x.val) = x.val
        rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self])
      map_add' := fun x y => Subtype.ext (map_add (a g) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (a g) c x.val) }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (show a 1 x.val = x.val from by rw [map_one,one_apply_eq_self])
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (show a (g*h) x.val = a g (a h x.val) from by rw [map_mul,mul_apply_eq_comp])

end TraceRigidity
end

section
namespace TraceRigidity

variable {K V U H : Type} [Field K] [Group H] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U]

/-- A maximal stable subspace disjoint from S absorbs every additional summand
coming from a completely reducible representation, modulo S. -/
private theorem tuple_absorb {X : Type} [AddCommGroup X] [Module K X]
    (D : H → X → X) (hadd : ∀ g x y, D g (x+y) = D g x + D g y)
    (S Y : Submodule K X)
    (hS : ∀ g x, x ∈ S → D g x ∈ S) (hY : ∀ g x, x ∈ Y → D g x ∈ Y)
    (hd : Disjoint S Y)
    (hm : ∀ Z : Submodule K X, (∀ g x, x ∈ Z → D g x ∈ Z) →
      Disjoint S Z → Y ≤ Z → Z ≤ Y)
    (a : H →* (V ≃ₗ[K] V)) (ha : cr a)
    (f : V →ₗ[K] X) (hf : ∀ g x, f (a g x) = D g (f x)) (x : V) : f x ∈ S ⊔ Y := by
  let P := (S ⊔ Y).comap f
  have hp : stable a P := by
    intro g v hv
    change f (a g v) ∈ S ⊔ Y
    rw [hf]
    obtain ⟨s, hs, y, hy, he⟩ := Submodule.mem_sup.mp (show f v ∈ S ⊔ Y from hv)
    rw [← he, hadd]
    exact Submodule.add_mem_sup (hS _ _ hs) (hY _ _ hy)
  obtain ⟨Q,hQ,hc⟩ := ha P hp
  have hsub : Y ⊔ Q.map f ≤ Y := by
    refine hm _ ?_ ?_ le_sup_left
    · intro g z hz
      obtain ⟨y,hy,w,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      rw [hadd]
      exact Submodule.add_mem_sup (hY _ _ hy) ⟨a g q, hQ g q hq, hf g q⟩
    · apply Submodule.disjoint_def.mpr
      intro z hz hz'
      obtain ⟨y,hy,w,⟨q,hq,rfl⟩,he⟩ := Submodule.mem_sup.mp hz'
      have hqP : q ∈ P := by
        change f q ∈ S ⊔ Y
        rw [eq_sub_of_add_eq' he, sub_eq_add_neg]
        exact Submodule.add_mem_sup hz (Y.neg_mem hy)
      have hq0 := Submodule.disjoint_def.mp hc.disjoint q hqP hq
      rw [hq0, map_zero, add_zero] at he
      exact Submodule.disjoint_def.mp hd z hz (he ▸ hy)
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp (show x ∈ P ⊔ Q by rw [hc.sup_eq_top]; trivial)
  rw [map_add]
  have hfy : f q ∈ Y := hsub (Submodule.mem_sup_right (show f q ∈ Q.map f from ⟨q,hq,rfl⟩))
  exact (S ⊔ Y).add_mem hp (Submodule.mem_sup_right hfy)

private theorem column_sum [FiniteDimensional K V] (f : Module.End K V) :
    let b := Module.finBasis K V
    ∑ i, LinearMap.smulRightₗ (b.coord i) (f (b i)) = f := by
  intro b
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smulRightₗ_apply_apply, Module.Basis.coord_apply]
  simpa only [map_sum, map_smul] using congrArg f (b.sum_repr x)

set_option maxHeartbeats 800000 in
theorem tuple_project [FiniteDimensional K V] [FiniteDimensional K U]
    (a : H →* (V ≃ₗ[K] V)) (b : H →* (U ≃ₗ[K] U)) (ha : cr a) (hb : cr b) :
    let X := Module.End K V × Module.End K U
    let D := fun (g:H) (z:X) => ((a g).toLinearMap.comp z.1,(b g).toLinearMap.comp z.2)
    ∀ S : Submodule K X, (∀ g x, x ∈ S → D g x ∈ S) →
      ∃ P : X →ₗ[K] X, (∀ x, P x ∈ S) ∧ (∀ x ∈ S, P x = x) ∧
        ∀ g x, P (D g x) = D g (P x) := by
  classical
  intro X D S hS
  have hadd (g : H) (x y : X) : D g (x+y) = D g x + D g y := by
    apply Prod.ext
    · exact LinearMap.comp_add x.1 y.1 (a g).toLinearMap
    · exact LinearMap.comp_add x.2 y.2 (b g).toLinearMap
  let good := fun Z : Submodule K X => (∀ g x, x ∈ Z → D g x ∈ Z) ∧ Disjoint S Z
  have hbot : good ⊥ := by
    refine ⟨?_, disjoint_bot_right⟩
    intro g x hx
    rw [Submodule.mem_bot] at hx
    simp [hx, D]
  obtain ⟨Y,⟨hY,hd⟩,hm⟩ := exists_maximal_of_wellFoundedGT good ⟨⊥,hbot⟩
  have hm' (Z : Submodule K X) (hZ : ∀ g x, x ∈ Z → D g x ∈ Z)
      (hdZ : Disjoint S Z) (hle : Y ≤ Z) : Z ≤ Y := hm ⟨hZ,hdZ⟩ hle
  have hleft (f : Module.End K V) : (f, (0 : Module.End K U)) ∈ S ⊔ Y := by
    let e := LinearMap.inl K (Module.End K V) (Module.End K U)
    have hc (φ : V →ₗ[K] K) (v : V) : e (LinearMap.smulRightₗ φ v) ∈ S ⊔ Y := by
      refine tuple_absorb D hadd S Y hS hY hd hm' a ha (e.comp (LinearMap.smulRightₗ φ)) ?_ v
      intro g x
      apply Prod.ext
      · apply LinearMap.ext
        intro y
        exact (map_smul (a g) (φ y) x).symm
      · exact (LinearMap.comp_zero _).symm
    change e f ∈ S ⊔ Y
    rw [← column_sum f, map_sum]
    exact (S ⊔ Y).sum_mem fun _ _ => hc _ _
  have hright (f : Module.End K U) : ((0 : Module.End K V), f) ∈ S ⊔ Y := by
    let e := LinearMap.inr K (Module.End K V) (Module.End K U)
    have hc (φ : U →ₗ[K] K) (v : U) : e (LinearMap.smulRightₗ φ v) ∈ S ⊔ Y := by
      refine tuple_absorb D hadd S Y hS hY hd hm' b hb (e.comp (LinearMap.smulRightₗ φ)) ?_ v
      intro g x
      apply Prod.ext
      · exact (LinearMap.comp_zero _).symm
      · apply LinearMap.ext
        intro y
        exact (map_smul (b g) (φ y) x).symm
    change e f ∈ S ⊔ Y
    rw [← column_sum f, map_sum]
    exact (S ⊔ Y).sum_mem fun _ _ => hc _ _
  have htop : S ⊔ Y = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨x,y⟩ _
    have he : (x, (0 : Module.End K U)) + (0, y) = (x,y) :=
      Prod.ext (add_zero x) (zero_add y)
    rw [← he]
    exact (S ⊔ Y).add_mem (hleft x) (hright y)
  have hc : IsCompl S Y := ⟨hd, codisjoint_iff.mpr htop⟩
  refine ⟨S.projection Y hc, Submodule.projection_apply_mem hc,
    fun _ hx => Submodule.projection_apply_of_mem_left hc hx, ?_⟩
  intro g x
  obtain ⟨s,hs,y,hy,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ Y by rw [htop]; trivial)
  rw [hadd, map_add, map_add, Submodule.projection_apply_of_mem_left hc hs,
    Submodule.projection_apply_of_mem_right hc hy, add_zero,
    Submodule.projection_apply_of_mem_left hc (hS g s hs),
    Submodule.projection_apply_of_mem_right hc (hY g y hy), add_zero]

end TraceRigidity
end

section
namespace TraceRigidity

variable {K V H : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]

theorem cr_sub (a : H →* (V ≃ₗ[K] V)) (ha : cr a)
    (P : Submodule K V) (hp : stable a P) : cr (restrict a P hp) := by
  intro S hS
  have hstable : stable a (S.map P.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hS g x hx,rfl⟩
  obtain ⟨Q,hQ,hc⟩ := ha _ hstable
  refine ⟨Q.comap P.subtype,fun g x hx => hQ g x.val hx,?_,?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hqx
    exact Subtype.ext ((Submodule.disjoint_def.mp hc.disjoint) x.val ⟨x,hx,rfl⟩ hqx)
  · rw [codisjoint_iff,Submodule.eq_top_iff']
    intro x
    have hx : x.val ∈ S.map P.subtype ⊔ Q := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,?_,add_sub_cancel _ _⟩
    change x.val - y.val ∈ Q
    rw [← he]
    simpa using hz

private theorem tr_split [FiniteDimensional K V] (a : H →* (V ≃ₗ[K] V)) (P Q : Submodule K V)
    (hp : stable a P) (hq : stable a Q) (hc : IsCompl P Q) (g : H) :
    tr (a g) = tr ((restrict a P hp) g) + tr ((restrict a Q hq) g) := by
  let e := Submodule.prodEquivOfIsCompl P Q hc
  let u := ((restrict a P hp) g).toLinearMap
  let v := ((restrict a Q hq) g).toLinearMap
  have hconj : (a g).toLinearMap = e.conj (u.prodMap v) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
    change a g (e (y,z)) = e ((u.prodMap v) (e.symm (e (y,z))))
    rw [e.symm_apply_apply]
    exact map_add (a g) y.val z.val
  unfold tr
  rw [hconj,LinearMap.trace_conj']
  exact LinearMap.congr_fun (LinearMap.trace_prodMap K P Q) (u,v)

end TraceRigidity
end

section
namespace TraceRigidity

variable {K V H : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem residual_trace (a b : H →* (V ≃ₗ[K] V)) (ha : cr a)
    (ht : ∀ g, tr (a g) = tr (b g)) (f : V →ₗ[K] V)
    (hf : ∀ g x, f (a g x) = b g (f x)) (hk : stable a (LinearMap.ker f))
    (hr : stable b (LinearMap.range f)) (Q : Submodule K V) (hq : stable b Q)
    (hc : IsCompl (LinearMap.range f) Q) :
    ∀ g, tr (restrict a (LinearMap.ker f) hk g) = tr (restrict b Q hq g) := by
  obtain ⟨P, hp, hP⟩ := ha _ hk
  let u : P →ₗ[K] LinearMap.range f := f.rangeRestrict.comp P.subtype
  have hu : Function.Bijective u := by
    constructor
    · intro x y hxy
      have he : f x.val = f y.val := congrArg Subtype.val hxy
      refine Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hP.disjoint
        (x.val - y.val) ?_ (P.sub_mem x.property y.property)))
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    · rintro ⟨_, x, rfl⟩
      have hx : x ∈ LinearMap.ker f ⊔ P := by
        rw [hP.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
      change f z = f (y + z)
      rw [map_add, LinearMap.mem_ker.mp hy, zero_add]
  let e := LinearEquiv.ofBijective u hu
  intro g
  have hconj : (restrict b (LinearMap.range f) hr g).toLinearMap =
      e.conj (restrict a P hp g).toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change restrict b (LinearMap.range f) hr g (e x) = e (restrict a P hp g (e.symm (e x)))
    rw [e.symm_apply_apply]
    exact Subtype.ext (hf g x.val).symm
  have heq : tr (restrict b (LinearMap.range f) hr g) = tr (restrict a P hp g) := by
    unfold tr
    rw [hconj, LinearMap.trace_conj']
  have h := ht g
  rw [tr_split a _ P hk hp hP g, tr_split b _ Q hr hq hc g, heq, add_comm] at h
  exact add_left_cancel h

end TraceRigidity
end

section
namespace TraceRigidity

theorem raise_rank {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    [FiniteDimensional K V] (a b : H →* (V ≃ₗ[K] V)) (ha : cr a)
    (f : V →ₗ[K] V) (hf : ∀ g x, f (a g x) = b g (f x))
    (hk : stable a (LinearMap.ker f)) (Q : Submodule K V) (hq : stable b Q)
    (hc : IsCompl (LinearMap.range f) Q) (u : (LinearMap.ker f) →ₗ[K] Q)
    (hu : ∀ g x, u (restrict a (LinearMap.ker f) hk g x) = restrict b Q hq g (u x))
    (hn : u ≠ 0) :
    ∃ f' : V →ₗ[K] V, (∀ g x, f' (a g x) = b g (f' x)) ∧
      Module.finrank K (LinearMap.range f) < Module.finrank K (LinearMap.range f') := by

  obtain ⟨Y,hy,hcY⟩ := ha _ hk
  let p := (LinearMap.ker f).projectionOnto Y hcY
  have hp (g : H) (x : V) : p (a g x) = restrict a (LinearMap.ker f) hk g (p x) := by
    have hx : x ∈ LinearMap.ker f ⊔ Y := by rw [hcY.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y,hfy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    unfold p
    rw [map_add, map_add, map_add, Submodule.projectionOnto_apply_of_mem_right hcY hz,
      Submodule.projectionOnto_apply_of_mem_right hcY (hy g z hz),
      Submodule.projectionOnto_apply_of_mem_left hcY hfy,
      Submodule.projectionOnto_apply_of_mem_left hcY (hk g y hfy), add_zero, add_zero]
    rfl
  let f' := f + Q.subtype.comp (u.comp p)
  have hf' (x : V) : f' x = f x + (u (p x)).val := rfl
  refine ⟨f', ?_, ?_⟩
  · intro g x
    rw [hf', hf', hf, hp, hu, map_add]
    rfl
  · have hlt : LinearMap.ker f' < LinearMap.ker f := by
      constructor
      · intro x hx
        rw [LinearMap.mem_ker, hf'] at hx
        apply LinearMap.mem_ker.mpr
        apply Submodule.disjoint_def.mp hc.disjoint (f x) (show f x ∈ LinearMap.range f from ⟨x,rfl⟩)
        rw [eq_neg_of_add_eq_zero_left hx]
        exact Q.neg_mem (u (p x)).property
      · intro hle
        apply hn
        apply LinearMap.ext
        intro x
        have hx := LinearMap.mem_ker.mp (hle x.property)
        rw [hf', LinearMap.mem_ker.mp x.property, zero_add] at hx
        have hpx : p x.val = x := Submodule.projectionOnto_apply_left hcY x
        rw [hpx] at hx
        exact Subtype.ext hx
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    have h₁ := f.finrank_range_add_finrank_ker
    have h₂ := f'.finrank_range_add_finrank_ker
    omega

end TraceRigidity
end

section
namespace TraceRigidity

theorem reverse_zero {K V U H : Type} [Field K] [Group H]
    [AddCommGroup V] [AddCommGroup U] [Module K V] [Module K U]
    [FiniteDimensional K V] [FiniteDimensional K U]
    (a : H →* (V ≃ₗ[K] V)) (b : H →* (U ≃ₗ[K] U)) (ha : cr a) (hb : cr b)
    (h : ∀ f : V →ₗ[K] U, (∀ g x, f (a g x) = b g (f x)) → f = 0)
    (u : U →ₗ[K] V) (hu : ∀ g x, u (b g x) = a g (u x)) : u = 0 := by
  classical
  have hr : stable a (LinearMap.range u) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,hu g x⟩
  have hk : stable b (LinearMap.ker u) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hu,hx,map_zero]
  obtain ⟨P,hP,hc⟩ := ha _ hr
  obtain ⟨Q,hQ,hd⟩ := hb _ hk
  let t := u.rangeRestrict.domRestrict Q
  have ht : Function.Bijective t := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hx' : u x.val = 0 := congrArg Subtype.val hx
      exact Subtype.ext (Submodule.disjoint_def.mp hd.disjoint x.val
        (LinearMap.mem_ker.mpr hx') x.property)
    · rintro ⟨_,x,rfl⟩
      have hx : x ∈ LinearMap.ker u ⊔ Q := by rw [hd.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
      change u z = u (y+z)
      rw [map_add,LinearMap.mem_ker.mp hy,zero_add]
  let e := LinearEquiv.ofBijective t ht
  let π := (LinearMap.range u).projectionOnto P hc
  let f := e.symm.toLinearMap.comp π
  have hf (x : V) : u (f x).val = ((LinearMap.range u).projection P hc) x :=
    congrArg Subtype.val (e.apply_symm_apply (π x))
  have hp (x : V) : x - u (f x).val ∈ P := by
    rw [hf]
    exact Submodule.sub_projection_mem hc _
  have he (g : H) (x : V) : (f (a g x)).val = b g (f x).val := by
    have haux : u (f (a g x)).val - u (b g (f x).val) ∈ P := by
      rw [hu]
      have hm := hP g _ (hp x)
      rw [map_sub] at hm
      simpa only [sub_sub_sub_cancel_left] using P.sub_mem hm (hp (a g x))
    have hz : u ((f (a g x)).val - b g (f x).val) = 0 :=
      Submodule.disjoint_def.mp hc.disjoint _ (LinearMap.mem_range_self u _)
        (by rw [map_sub]; exact haux)
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hd.disjoint _
      (LinearMap.mem_ker.mpr hz) (Q.sub_mem (f _).property (hQ g _ (f x).property)))
  have hzero := h (Q.subtype.comp f) he
  ext x
  have hz : (f (u x)).val = 0 := LinearMap.congr_fun hzero (u x)
  have hx := hf (u x)
  rw [hz, map_zero] at hx
  exact (hx.trans (Submodule.projection_apply_left hc (u.rangeRestrict x))).symm

end TraceRigidity
end

section
namespace TraceRigidity
variable {K V U H : Type} [Field K] [Group H] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U] [FiniteDimensional K V]

theorem off_zero (a : H →* (V ≃ₗ[K] V)) (b : H →* (U ≃ₗ[K] U))
    (h : ∀ f : V →ₗ[K] U, (∀ g x, f (a g x) = b g (f x)) → f = 0)
    (P : Module.End K V →ₗ[K] Module.End K U)
    (hp : ∀ g X, P ((a g).toLinearMap.comp X) = (b g).toLinearMap.comp (P X)) :
    P 1 = 0 := by
  classical
  let B := Module.finBasis K V
  let J i : V →ₗ[K] Module.End K V := LinearMap.smulRightₗ (B.coord i)
  have he : (1 : Module.End K V) = ∑ i, J i (B i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact (B.sum_repr v).symm
  rw [he,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  apply LinearMap.ext
  intro y
  let f : V →ₗ[K] U := (LinearMap.applyₗ y).comp (P.comp (J i))
  have heq (g : H) (x : V) : J i (a g x) = (a g).toLinearMap.comp (J i x) := by
    apply LinearMap.ext
    intro v
    exact (map_smul (a g) (B.coord i v) x).symm
  have hf : f = 0 := h f (fun g x => by
    change P (J i (a g x)) y = b g (P (J i x) y)
    rw [heq,hp]
    rfl)
  exact DFunLike.congr_fun hf (B i)

end TraceRigidity
end

section
namespace TraceRigidity

variable {K V U H : Type} [Field K] [CharZero K] [Group H]
  [AddCommGroup V] [AddCommGroup U] [Module K V] [Module K U]
  [FiniteDimensional K V] [FiniteDimensional K U]

theorem common_map (a : H →* (V ≃ₗ[K] V)) (b : H →* (U ≃ₗ[K] U))
    (ha : cr a) (hb : cr b) (ht : ∀ g, tr (a g) = tr (b g)) [Nontrivial V] :
    ∃ f : V →ₗ[K] U, (∀ g x, f (a g x) = b g (f x)) ∧ f ≠ 0 := by
  classical
  by_contra! h
  let X := Module.End K V × Module.End K U
  let d (g : H) : X := ((a g).toLinearMap,(b g).toLinearMap)
  let S := Submodule.span K (Set.range d)
  have hs (g : H) (x : X) (hx : x ∈ S) : d g * x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,rfl⟩ := hz
      have e : d g * d w = d (g*w) := by unfold d; rw [map_mul,map_mul]; rfl
      exact Submodule.subset_span ⟨_,e.symm⟩
    | zero => rw [mul_zero]; exact S.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact S.add_mem h₁ h₂
    | smul t _ _ h₁ => rw [mul_smul_comm]; exact S.smul_mem _ h₁
  obtain ⟨P,hP,hPS,hPe⟩ := tuple_project a b ha hb S hs
  let U₁ : Module.End K V →ₗ[K] Module.End K U :=
    (LinearMap.snd K _ _).comp (P.comp (LinearMap.inl K _ _))
  let U₂ : Module.End K U →ₗ[K] Module.End K V :=
    (LinearMap.fst K _ _).comp (P.comp (LinearMap.inr K _ _))
  have ho : (P (1,0)).2 = 0 := by
    refine off_zero a b h U₁ ?_
    intro g Y
    have he := congrArg Prod.snd (hPe g (Y,0))
    simp only [LinearMap.comp_zero] at he
    exact he
  have hp : (P (0,1)).1 = 0 := by
    refine off_zero b a (reverse_zero a b ha hb h) U₂ ?_
    intro g Y
    have he := congrArg Prod.fst (hPe g (0,Y))
    simp only [LinearMap.comp_zero] at he
    exact he
  have h11 : (1,1) ∈ S := by
    exact Submodule.subset_span ⟨1,by unfold d; rw [map_one,map_one]; rfl⟩
  have hi : (P (1,0)).1 = 1 := by
    have he := congrArg Prod.fst (hPS (1,1) h11)
    rw [show ((1,1) : X) = (1,0) + (0,1) by simp, map_add,Prod.fst_add,hp,add_zero] at he
    simpa only [Prod.fst_add,add_zero] using he
  have htS (x : X) (hx : x ∈ S) : LinearMap.trace K V x.1 = LinearMap.trace K U x.2 := by
    induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨w,rfl⟩ := hz; exact ht w
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      change LinearMap.trace K V (x.1+y.1) = LinearMap.trace K U (x.2+y.2)
      rw [map_add,map_add,h₁,h₂]
    | smul c x _ h₁ =>
      change LinearMap.trace K V (c • x.1) = LinearMap.trace K U (c • x.2)
      rw [map_smul,map_smul,h₁]
  have ht0 := htS _ (hP (1,0))
  rw [ho,hi,LinearMap.trace_one,map_zero] at ht0
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne') ht0

end TraceRigidity

namespace TraceRigidity

open Module
theorem brauer {K V H : Type} [Field K] [CharZero K] [Group H] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (a b : H →* (V ≃ₗ[K] V))
    (ha : cr a) (hb : cr b) (ht : ∀ g, tr (a g) = tr (b g)) :
    ∃ u : V ≃ₗ[K] V, ∀ g x, u (a g x) = b g (u x) := by
  classical
  let S : Set ℕ := {d | ∃ f : V →ₗ[K] V, (∀ g x, f (a g x) = b g (f x)) ∧
    finrank K (LinearMap.range f) = d}
  have hbd : BddAbove S := by
    refine ⟨finrank K V, ?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact Submodule.finrank_le _
  have hn : S.Nonempty := ⟨_,0,by simp,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hmax⟩ := hbd.exists_isGreatest_of_nonempty hn
  have hk : stable a (LinearMap.ker f) := by
    intro g x hx
    rw [LinearMap.mem_ker,hf,LinearMap.mem_ker.mp hx,map_zero]
  have hr : stable b (LinearMap.range f) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,hf g x⟩
  obtain ⟨Q,hq,hc⟩ := hb _ hr
  have hker : LinearMap.ker f = ⊥ := by
    by_contra h
    have : Nontrivial ↥(LinearMap.ker f) := Submodule.nontrivial_iff_ne_bot.mpr h
    obtain ⟨u,hu,hu0⟩ := common_map _ _ (cr_sub a ha _ hk) (cr_sub b hb Q hq)
      (residual_trace a b ha ht f hf hk hr Q hq hc)
    obtain ⟨f',hf',hgt⟩ := raise_rank a b ha f hf hk Q hq hc u hu hu0
    exact hgt.not_ge (hmax (show finrank K (LinearMap.range f') ∈ S from ⟨f',hf',rfl⟩))
  have hfi := LinearMap.ker_eq_bot.mp hker
  exact ⟨LinearEquiv.ofBijective f ⟨hfi, LinearMap.injective_iff_surjective.mp hfi⟩,hf⟩

end TraceRigidity
end

end GoldbachCircleToolkit
