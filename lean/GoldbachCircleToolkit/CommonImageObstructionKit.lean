/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Common codimension of rank-one tables

The common zero spaces of a family of rank-one forms are precisely the
subspaces of an annihilator. The same table works for every test subspace.
Independent coordinates realize sums of restriction ranks, with repetitions
allowed and no assumption on the characteristic.

Main entry points: least_codim_restrictions, least_codim_top.
See docs/attribution.d/CommonImageObstructionKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.CommonImageObstruction

open Module Submodule

variable {K U V ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

/-- The form at input t pairs evaluation at f(t) with evaluation at v. -/
def row (f : U →ₗ[K] V) (v : V) :
    U →ₗ[K] Dual K V →ₗ[K] Dual K V →ₗ[K] K where
  toFun t := (Dual.eval K V (f t)).smulRight (Dual.eval K V v)
  map_add' x y := by ext u w; change u (f (x + y)) * w v = _; simp [add_mul]
  map_smul' a x := by ext u w; change u (f (a • x)) * w v = _; simp [mul_assoc]

/-- Evaluation of an individual row as a product of two scalars. -/
theorem row_apply (f : U →ₗ[K] V) (v : V) (t : U) (u w : Dual K V) :
    row f v t u w = u (f t) * w v := rfl

variable (f : ι → U →ₗ[K] V) (R : Submodule K U) (s : Set V)

/-- One subspace must annihilate every row and every input from R. -/
def VanishesOn (Y : Submodule K (Dual K V)) : Prop :=
  ∀ i, ∀ t ∈ R, ∀ v ∈ s, ∀ u ∈ Y, ∀ w ∈ Y, row (f i) v t u w = 0

/-- All attainable common codimensions in the ambient dual space. -/
def codimensions : Set ℕ :=
  {d | ∃ Y : Submodule K (Dual K V), VanishesOn f R s Y ∧
    finrank K (Dual K V) - finrank K Y = d}

variable {s}

/-- A spanning set in the second slot detects the full common image.
The forward implication only uses diagonal evaluations. -/
theorem vanishesOn_iff (hs : span K s = ⊤) (Y : Submodule K (Dual K V)) :
    VanishesOn f R s Y ↔ Y ≤ (⨆ i, R.map (f i)).dualAnnihilator := by
  constructor
  · intro h u hu
    rw [mem_dualAnnihilator]
    suffices hle : (⨆ i, R.map (f i)) ≤ LinearMap.ker u from
      fun _ hx => LinearMap.mem_ker.mp (hle hx)
    refine iSup_le fun i => ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [LinearMap.mem_ker]
    by_contra hn
    have hk : span K s ≤ LinearMap.ker u := by
      refine span_le.mpr fun v hv => LinearMap.mem_ker.mpr ?_
      exact (mul_eq_zero.mp (show u (f i t) * u v = 0 from
        h i t ht v hv u hu u hu)).resolve_left hn
    rw [hs] at hk
    exact hn (LinearMap.mem_ker.mp (hk (mem_top : f i t ∈ (⊤ : Submodule K V))))
  · intro h i t ht v _ u hu w _
    have hx : f i t ∈ ⨆ j, R.map (f j) :=
      (le_iSup (fun j => R.map (f j)) i) (mem_map_of_mem ht)
    rw [row_apply, (mem_dualAnnihilator u).mp (h hu) _ hx, zero_mul]

/-- In finite dimension the annihilator attains the minimum codimension,
which equals the dimension of the sum of images, including all overlaps. -/
theorem least_codim [FiniteDimensional K V] (hs : span K s = ⊤) :
    IsLeast (codimensions f R s) (finrank K ↥(⨆ i, R.map (f i))) := by
  let A := ⨆ i, R.map (f i)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have he : finrank K (Dual K V) - finrank K A.dualAnnihilator = finrank K A := by
    rw [Subspace.dual_finrank_eq, ← hd, Nat.add_sub_cancel]
  refine ⟨⟨A.dualAnnihilator, (vanishesOn_iff f R hs _).mpr le_rfl, he⟩, ?_⟩
  rintro _ ⟨Z, hz, rfl⟩
  exact he.ge.trans (Nat.sub_le_sub_left (finrank_mono ((vanishesOn_iff f R hs Z).mp hz)) _)

section Coordinates

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [DecidableEq ι] (g : (i : ι) → U →ₗ[K] W i)

/-- Place the output of the i-th map in its own coordinate. -/
def block (i : ι) : U →ₗ[K] ((j : ι) → W j) :=
  (LinearMap.single K W i).comp (g i)

/-- The sum of the separated images is their full Cartesian product. -/
theorem block_image [Finite ι] :
    (⨆ i, R.map (block g i)) = Submodule.pi Set.univ (fun i => R.map (g i)) := by
  simp only [block, Submodule.map_comp]
  exact iSup_map_single

/-- Independent output coordinates add their dimensions for every test R. -/
theorem block_finrank [Fintype ι] [∀ i, FiniteDimensional K (W i)] :
    finrank K ↥(⨆ i, R.map (block g i)) = ∑ i, finrank K (R.map (g i)) := by
  rw [block_image]
  let P := fun i => R.map (g i)
  let e : Submodule.pi Set.univ P ≃ₗ[K] ((i : ι) → P i) :=
    { toFun := fun x i => ⟨x.val i, x.property i trivial⟩
      invFun := fun y => ⟨fun i => (y i).val, fun i _ => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (finrank_pi_fintype K)

/-- The table built from separate blocks has exactly additive cost. -/
theorem least_codim_block [Fintype ι] [∀ i, FiniteDimensional K (W i)]
    {b : Set ((i : ι) → W i)} (hb : span K b = ⊤) :
    IsLeast (codimensions (block g) R b) (∑ i, finrank K (R.map (g i))) := by
  rw [← block_finrank R g]
  exact least_codim (block g) R hb

end Coordinates

/-- Two maps paired by evaluation have the same rank. -/
theorem transpose_rank [FiniteDimensional K V] (a : U →ₗ[K] Dual K V)
    (b : V →ₗ[K] Dual K U) (h : ∀ x y, b x y = a y x) :
    finrank K (LinearMap.range b) = finrank K (LinearMap.range a) := by
  have he : b = a.dualMap.comp (Dual.eval K V) := by ext x y; exact h x y
  have hs : LinearMap.range (Dual.eval K V) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalEquiv K V).surjective
  rw [he, LinearMap.range_comp_of_range_eq_top _ hs]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range a

/-- Evaluation on a subspace of functionals. -/
def evaluateOn (X : Submodule K (Dual K U)) : U →ₗ[K] Dual K X :=
  X.dualRestrict.comp (Dual.eval K U)

/-- The rank of evaluation on R is the rank of restricting the functionals to R. -/
theorem evaluateOn_rank [FiniteDimensional K U] (X : Submodule K (Dual K U)) :
    finrank K (R.map (evaluateOn X)) = finrank K (X.map R.dualRestrict) := by
  have h := transpose_rank (K := K) (U := ↥X) (V := ↥R)
    (R.dualRestrict.comp X.subtype) ((evaluateOn X).comp R.subtype) (fun _ _ => rfl)
  rw [LinearMap.range_comp, LinearMap.range_comp, range_subtype, range_subtype] at h
  exact h

variable [Fintype ι] [DecidableEq ι]
    (X : ι → Submodule K (Dual K U))

/-- One table simultaneously realizes the sum of restriction ranks for every R. -/
theorem least_codim_restrictions [FiniteDimensional K U] {b : Set ((i : ι) → Dual K (X i))}
    (hb : span K b = ⊤) :
    IsLeast (codimensions (block (fun i => evaluateOn (X i))) R b)
      (∑ i, finrank K ((X i).map R.dualRestrict)) := by
  have : ∀ i, FiniteDimensional K (Dual K (X i)) := fun i =>
    Subspace.instModuleDualFiniteDimensional (K := K) (V := ↥(X i))
  have h := least_codim_block R (W := fun i => Dual K (X i)) (fun i => evaluateOn (X i)) hb
  simp only [evaluateOn_rank] at h
  exact h

/-- Globally each evaluation fills its coordinate, so the same table
attains the entire dimension sum. -/
theorem least_codim_top [FiniteDimensional K U] {b : Set ((i : ι) → Dual K (X i))}
    (hb : span K b = ⊤) :
    IsLeast (codimensions (block (fun i => evaluateOn (X i))) ⊤ b)
      (∑ i, finrank K (X i)) := by
  have h := least_codim_restrictions ⊤ X hb
  have he (i : ι) : finrank K ((X i).map (⊤ : Submodule K U).dualRestrict) =
      finrank K (X i) := by
    have hs : Function.Surjective (evaluateOn (X i)) :=
      Subspace.dualRestrict_surjective.comp (evalEquiv K U).surjective
    rw [← evaluateOn_rank, Submodule.map_top, LinearMap.range_eq_top.mpr hs, finrank_top]
    exact Subspace.dual_finrank_eq (K := K) (V := ↥(X i))
  simp only [he] at h
  exact h

end GoldbachCircleToolkit.CommonImageObstruction
