/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Characters from integer degrees and vanishing of finite images.
The parameter homomorphism degreeCharacter packages a finite collection
of degrees into a family over any commutative group. Theorems compact_le_ker
and torus_eq_one_of_finite_range give complementary vanishing criteria.
Generalization of the contributors' integer-degree twisting arguments.
-/

import Mathlib.Algebra.Group.Torsion
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic

namespace GoldbachCircleToolkit.DegreeCharacter

variable {G A ι : Type*} [Group G] [CommGroup A]

section Degrees
variable [Fintype ι]

/-- Evaluate finitely many integer degrees by a tuple of group elements.
The resulting character is itself multiplicative in the tuple. -/
def degreeCharacter (deg : ι → G →* Multiplicative ℤ) : (ι → A) →* (G →* A) where
  toFun a := {
    toFun := fun x => ∏ j, a j ^ (deg j x).toAdd
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [map_mul]
      exact zpow_add _ _ _ }
  map_one' := by ext x; simp
  map_mul' := by
    intro a b
    ext x
    simp [mul_zpow,Finset.prod_mul_distrib]

theorem degreeCharacter_apply (deg : ι → G →* Multiplicative ℤ) (a : ι → A) (x : G) :
    degreeCharacter deg a x = ∏ j, a j ^ (deg j x).toAdd := rfl

/-- Any subgroup on which all degrees vanish lies in the common kernel. -/
theorem le_ker_of_degree_eq_one (deg : ι → G →* Multiplicative ℤ) (a : ι → A)
    {P : Subgroup G} (h : ∀ j, P ≤ (deg j).ker) :
    P ≤ (degreeCharacter deg a).ker := by
  intro x hx
  have he : ∀ j, deg j x = 1 := fun j => h j hx
  rw [MonoidHom.mem_ker,degreeCharacter_apply]
  simp [he]

end Degrees

section Topology
variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- A compact subgroup maps trivially to a torsion-free group whenever
the homomorphism has open kernel. No topology on the target is needed. -/
theorem compact_le_ker_of_torsionFree {B : Type*} [Group B] [IsMulTorsionFree B]
    (d : G →* B) (ho : IsOpen (d.ker : Set G)) (P : Subgroup G) (hp : IsCompact (P : Set G)) :
    P ≤ d.ker := by
  have hl : IsLocallyConstant d := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro x
    have he : d ⁻¹' {d x} = (fun y => x⁻¹ * y) ⁻¹' (d.ker : Set G) := by
      ext y
      change d y = d x ↔ d (x⁻¹ * y) = 1
      rw [map_mul,map_inv,inv_mul_eq_one,eq_comm]
    rw [he]
    exact ho.preimage (continuous_const_mul x⁻¹)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let b := d.comp P.subtype
  have : Finite b.range := (hl.comp_continuous
    (continuous_subtype_val (p := fun x => x ∈ P))).range_finite
  intro x hx
  apply (pow_eq_one_iff_left (Nat.card_pos (α := b.range)).ne').mp
  exact congrArg Subtype.val (pow_card_eq_one' (x := b.rangeRestrict ⟨x,hx⟩))

variable [Fintype ι]

/-- Openness of the degree kernels gives an open kernel for every tuple. -/
theorem isOpen_ker (deg : ι → G →* Multiplicative ℤ) (a : ι → A)
    (ho : ∀ j, IsOpen ((deg j).ker : Set G)) :
    IsOpen ((degreeCharacter deg a).ker : Set G) := by
  apply (degreeCharacter deg a).ker.isOpen_of_mem_nhds (g := 1)
  have h := isOpen_iInter_of_finite ho
  refine Filter.mem_of_superset (h.mem_nhds (Set.mem_iInter.mpr fun j => (deg j).ker.one_mem)) ?_
  intro x hx
  have he : ∀ j, deg j x = 1 := Set.mem_iInter.mp hx
  rw [SetLike.mem_coe,MonoidHom.mem_ker,degreeCharacter_apply]
  simp [he]

/-- All characters of the family restrict trivially to every compact subgroup. -/
theorem compact_le_ker (deg : ι → G →* Multiplicative ℤ) (a : ι → A)
    (ho : ∀ j, IsOpen ((deg j).ker : Set G)) (P : Subgroup G) (hp : IsCompact (P : Set G)) :
    P ≤ (degreeCharacter deg a).ker :=
  le_ker_of_degree_eq_one deg a (fun j => compact_le_ker_of_torsionFree (deg j) (ho j) P hp)

end Topology

section FiniteRange
variable {H : Type*} [Group H]

/-- A homomorphism out of a group with surjective positive power maps
cannot have nontrivial finite image. Neither group need be commutative. -/
theorem eq_one_of_finite_range_of_surjective_pow (b : G →* H) (hf : (Set.range b).Finite)
    (hs : ∀ n : ℕ, 0 < n → Function.Surjective fun z : G => z ^ n) : b = 1 := by
  have : Finite b.range := hf
  ext x
  obtain ⟨z,rfl⟩ := hs (Nat.card b.range) Nat.card_pos x
  change b (z ^ Nat.card b.range) = 1
  rw [map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (x := b.rangeRestrict z))

/-- A finite-image homomorphism on a product of unit groups of an
algebraically closed field is trivial. The index type may be infinite. -/
theorem torus_eq_one_of_finite_range {k : Type*} [Field k] [IsAlgClosed k]
    (b : (ι → kˣ) →* H) (hf : (Set.range b).Finite) : b = 1 := by
  apply eq_one_of_finite_range_of_surjective_pow b hf
  intro d hd a
  have hroot (i : ι) : ∃ z : kˣ, z ^ d = a i := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a i : k) hd
    have hn : z ≠ 0 := by
      intro h
      rw [h,zero_pow hd.ne'] at hz
      exact (a i).ne_zero hz.symm
    exact ⟨Units.mk0 z hn,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩
  choose z hz using hroot
  exact ⟨z,funext hz⟩

end FiniteRange
end GoldbachCircleToolkit.DegreeCharacter
