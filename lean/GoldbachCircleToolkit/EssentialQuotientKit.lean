/-
Preserve a vector in every nonzero submodule of a quotient and detect nilpotent endomorphisms there.
Main results include EssentialQuotient.exists_essential_image, EssentialQuotient.nilpotent_of_kill, EssentialQuotient.mem_radical_annihilator, EssentialQuotient.finite_thickening.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Essential vectors and nilpotent endomorphisms

For a nonzero vector in a Noetherian module, take a quotient in which
its image belongs to every nonzero submodule. Endomorphisms killing that
image are nilpotent. A separate lemma treats thickenings of closed points
of finite type algebras over a field.
-/

namespace GoldbachCircleToolkit.EssentialQuotient

section

variable (A : Type*) [Ring A] {M : Type*} [AddCommGroup M] [Module A M]
  [IsNoetherian A M]

/-- Pass to a quotient in which the given vector survives and belongs to
every nonzero submodule. -/
theorem exists_essential_image (v : M) (hv : v ≠ 0) :
    ∃ L : Submodule A M, L.mkQ v ≠ 0 ∧
      ∀ S : Submodule A (M ⧸ L), S ≠ ⊥ → L.mkQ v ∈ S := by
  obtain ⟨L,hl,hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian A M) {N | v ∉ N} ⟨⊥,hv⟩
  refine ⟨L,fun h => hl ((Submodule.Quotient.mk_eq_zero L).mp h),?_⟩
  intro S hs
  by_contra hn
  apply hm (S.comap L.mkQ) hn
  refine lt_of_le_of_ne (fun x hx => ?_) ?_
  · change L.mkQ x ∈ S
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact S.zero_mem
  · intro he
    apply hs
    apply (Submodule.eq_bot_iff S).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := L.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero L).mpr (he.ge hx)

/-- If the distinguished vector is killed, a sufficiently high power has
zero range by disjointness of the stabilized kernel and the range. -/
theorem nilpotent_of_kill (v : M) (hv : v ≠ 0)
    (hess : ∀ S : Submodule A M, S ≠ ⊥ → v ∈ S)
    (f : Module.End A M) (hf : f v = 0) : IsNilpotent f := by
  obtain ⟨n,hn,hd⟩ := ((Filter.eventually_ge_atTop 1).and
    f.eventually_disjoint_ker_pow_range_pow).exists
  have hk : v ∈ LinearMap.ker (f ^ n) := by
    change (f ^ n) v = 0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ,mul_apply_eq_comp,hf,map_zero]
  have hr : LinearMap.range (f ^ n) = ⊥ := by
    by_contra h
    exact hv (Submodule.disjoint_def.mp hd v hk (hess _ h))
  exact ⟨n,LinearMap.range_eq_bot.mp hr⟩

/-- Central parameters that vanish on the essential vector lie in the
radical of the annihilator of the entire module. -/
theorem mem_radical_annihilator {B : Type*} [CommRing B] [Algebra B A]
    [Module B M] [IsScalarTower B A M] (v : M) (hv : v ≠ 0)
    (hess : ∀ S : Submodule A M, S ≠ ⊥ → v ∈ S) (b : B) (hb : b • v = 0) :
    b ∈ (Module.annihilator B M).radical := by
  let : SMulCommClass A B M := ⟨fun a t x => by
    rw [← IsScalarTower.algebraMap_smul A t x,
      ← IsScalarTower.algebraMap_smul A t (a • x),← mul_smul,← mul_smul,Algebra.commutes]⟩
  obtain ⟨n,hn⟩ := nilpotent_of_kill A v hv hess (algebraMap B (Module.End A M) b) hb
  refine ⟨n,Module.mem_annihilator.mpr fun x => ?_⟩
  rw [← Module.algebraMap_end_apply B A M,map_pow,hn]
  rfl

end

/-- A finite type algebra supported at a single closed point is finite
dimensional, even in the presence of nilpotents. -/
theorem finite_thickening (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (J : Ideal B) (hJ : J.radical.IsMaximal) :
    FiniteDimensional K (B ⧸ J) := by
  let I := J.radical
  have hle : J ≤ I := Ideal.le_radical
  let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing K (B ⧸ I)
  let := Algebra.FiniteType.isNoetherianRing K (B ⧸ J)
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ K hle)
    (Ideal.Quotient.factor_surjective hle) ?_ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : b ∈ J.radical := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨n,hn⟩ := hb
  refine mem_nilradical.mpr ⟨n,?_⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact hn

end GoldbachCircleToolkit.EssentialQuotient
