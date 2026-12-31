/-
Construct a central character on a simple module under a strict rank bound and detect a nonzero specialization.
Main results include CentralCharacter.scalar_surjective, CentralCharacter.scalar_center, CentralCharacter.exists_character, CentralCharacter.nonzero_specialization.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Central characters in small rank

Over an algebraically closed field, an extension whose rank is strictly below
the cardinality of the field has no new elements. Applied to the center of
the endomorphism ring of a simple module, this gives a scalar character
for every compatible action of a commutative algebra.
-/

namespace GoldbachCircleToolkit.CentralCharacter

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- A transcendental element would give a linearly independent family of
reciprocals indexed by the entire base field. -/
theorem scalar_surjective (E : Type u) [Field E] [Algebra K E]
    (hr : Module.rank K E < Cardinal.mk K) :
    Function.Surjective (algebraMap K E) := by
  have : Algebra.IsIntegral K E := by
    constructor
    intro x
    apply IsAlgebraic.isIntegral
    by_contra hx
    exact hr.not_ge (Transcendental.linearIndependent_sub_inv hx).cardinal_le_rank
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

variable (A : Type u) [Ring A] [Algebra K A]
  (V : Type u) [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- Evaluate central endomorphisms on a nonzero vector to bound the rank
of their field by the rank of the module. -/
theorem scalar_center [IsSimpleModule A V] (hr : Module.rank K V < Cardinal.mk K) :
    Function.Bijective (algebraMap K (Subalgebra.center K (Module.End A V))) := by
  classical
  let C := Subalgebra.center K (Module.End A V)
  let _ : Field (Subalgebra.center K (Module.End A V)) :=
    inferInstanceAs (Field (Subring.center (Module.End A V)))
  have := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let ev : C →ₗ[K] V :=
    { toFun := fun c => c.val v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro c hc
    by_contra h
    have hn : c.val ≠ 0 := fun h0 => h (Subtype.ext h0)
    exact hv (LinearMap.injective_of_ne_zero hn (hc.trans (map_zero c.val).symm))
  exact ⟨(algebraMap K C).injective,
    scalar_surjective K C ((ev.rank_le_of_injective inj).trans_lt hr)⟩

variable (B : Type u) [CommRing B] [Algebra K B] [Algebra B A]
  [Module B V] [IsScalarTower K B V] [IsScalarTower B A V]

/-- Produce a character with values in the original field. The acting
algebra need not be finite dimensional or finitely generated. -/
theorem exists_character [IsSimpleModule A V] (hr : Module.rank K V < Cardinal.mk K) :
    ∃ χ : B →ₐ[K] K, ∀ b : B, ∀ x : V, b • x = χ b • x := by
  let C := Subalgebra.center K (Module.End A V)
  let e : K ≃ₐ[K] C := AlgEquiv.ofBijective (Algebra.ofId K C) (scalar_center K A V hr)
  let f : B →+* C := (algebraMap B (Module.End A V)).codRestrict C.toSubring
    (fun b => Set.algebraMap_mem_center b)
  let χ : B →ₐ[K] K :=
    { e.symm.toRingEquiv.toRingHom.comp f with
      commutes' := by
        intro z
        change e.symm (f (algebraMap K B z)) = z
        apply e.injective
        rw [e.apply_symm_apply]
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact IsScalarTower.algebraMap_smul B z x }
  refine ⟨χ,fun b x => ?_⟩
  exact congrArg (fun c : C => c.val x) (e.apply_symm_apply (f b)).symm

/-- A nonzero Noetherian module of small rank has a nonzero specialization
at a maximal ideal of the central parameter algebra. -/
theorem nonzero_specialization [IsNoetherian A V] [Nontrivial V]
    (hr : Module.rank K V < Cardinal.mk K) :
    ∃ I : Ideal B, I.IsMaximal ∧ I • (⊤ : Submodule B V) ≠ ⊤ := by
  obtain ⟨S,hS⟩ := IsCoatomic.exists_coatom (Submodule A V)
  have : IsSimpleModule A (V ⧸ S) := isSimpleModule_iff_isCoatom.mpr hS
  have hq : Module.rank K (V ⧸ S) < Cardinal.mk K :=
    ((S.mkQ.restrictScalars K).rank_le_of_surjective S.mkQ_surjective).trans_lt hr
  obtain ⟨χ,hχ⟩ := exists_character K A (V ⧸ S) B hq
  have hs : Function.Surjective χ := fun z => ⟨algebraMap K B z,χ.commutes z⟩
  refine ⟨RingHom.ker χ,RingHom.ker_isMaximal_of_surjective χ.toRingHom hs,?_⟩
  have hle : RingHom.ker χ • (⊤ : Submodule B V) ≤ S.restrictScalars B := by
    apply Submodule.smul_le.mpr
    intro b hb x _
    change b • x ∈ S
    rw [← Submodule.Quotient.mk_eq_zero]
    change b • S.mkQ x = 0
    rw [hχ,RingHom.mem_ker.mp hb,zero_smul]
  intro he
  rw [he] at hle
  exact hS.1 (top_unique fun x _ => hle (Submodule.mem_top (R := B) (x := x)))

end

end GoldbachCircleToolkit.CentralCharacter
