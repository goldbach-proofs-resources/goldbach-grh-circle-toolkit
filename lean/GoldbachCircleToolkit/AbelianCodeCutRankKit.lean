import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cut ranks of finite abelian group codes

For a cut, group the coordinates on each side into alphabets `A` and `B`.
The matrix of an affine code has one all-ones block per state. We count these
blocks by exhibiting an identity submatrix and a spanning family of columns.

Independent formulation and proofs based on G. D. Forney, Jr. and M. D. Trott,
*The Dynamics of Group Codes: Dual Abelian Group Codes and Systems* (2004),
§V-A, p. 12, display before Theorem 5.1, and OpenAI, *Arithmetic tensor geometry*
(December 2026), Theorem A.1, pp. 92, 96, equation (A.7).
-/

namespace GoldbachCircleToolkit.AbelianCodeCutRank

variable {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
variable (K : Type*) [CommRing K] [Nontrivial K]

/-- The zero-one flattening of the affine code `t + C` across the cut `A | B`.
Each word is counted once, even when a parametrization has a nontrivial kernel. -/
noncomputable def cutMatrix (C : AddSubgroup (A × B)) (t : A × B) : Matrix A B K := by
  classical
  exact Matrix.of fun a b => if (a, b) - t ∈ C then 1 else 0

private theorem compatible_iff (f : G →+ A) (g : G →+ B) (x y : G) :
    (f x, g y) ∈ (f.prod g).range ↔
      (x : G ⧸ (f.ker ⊔ g.ker)) = (y : G ⧸ (f.ker ⊔ g.ker)) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨z, hz⟩
    change (f z, g z) = (f x, g y) at hz
    obtain ⟨hx, hy⟩ := Prod.mk.inj hz
    exact ⟨x - z, by simp [AddMonoidHom.mem_ker, hx],
      z - y, by simp [AddMonoidHom.mem_ker, hy], sub_add_sub_cancel ..⟩
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨x - u, Prod.ext ?_ ?_⟩
    · change f (x - u) = f x
      rw [map_sub, AddMonoidHom.mem_ker.mp hu, sub_zero]
    · change g (x - u) = g y
      have he : x - u = v + y := by
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add.mp h.symm]
        ac_rfl
      rw [he, map_add, AddMonoidHom.mem_ker.mp hv, zero_add]

variable [Fintype B]

/-- Independent cut-rank interpretation of the quotient before Forney–Trott
Theorem 5.1 (arXiv:cs/0408038v1, §V-A, p. 12). The two reading maps need not be
jointly injective. The proof works over any nontrivial commutative ring,
even when the characteristic divides the size of the code. -/
theorem rank_cutMatrix_range [Finite G] (f : G →+ A) (g : G →+ B) :
    (cutMatrix K (f.prod g).range 0).rank = Nat.card (G ⧸ (f.ker ⊔ g.ker)) := by
  classical
  let S := G ⧸ (f.ker ⊔ g.ker)
  let _ := Fintype.ofFinite S
  let M := cutMatrix K (f.prod g).range 0
  let r : S → A := fun s => f (Quotient.out s)
  let c : S → B := fun s => g (Quotient.out s)
  have entry (x y : G) : M (f x) (g y) =
      if (x : S) = (y : S) then 1 else 0 := by
    simp only [M, cutMatrix, Matrix.of_apply, sub_zero, compatible_iff]
  change M.rank = Nat.card S
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · -- Every column outside the image vanishes. Inside it, the state determines the column.
    rw [Matrix.rank_eq_finrank_span_cols]
    have : Module.Finite K (Submodule.span K (Set.range (fun s => M.col (c s)))) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    refine le_trans (Submodule.finrank_mono ?_)
      (finrank_range_le_card (R := K) (fun s => M.col (c s)))
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    by_cases hb : b ∈ g.range
    · obtain ⟨y, rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨(y : S), ?_⟩
      funext a
      by_cases ha : a ∈ f.range
      · obtain ⟨x, rfl⟩ := ha
        simp only [Matrix.col_apply, c, entry, QuotientAddGroup.out_eq']
      · have hz (b' : B) : (a, b') ∉ (f.prod g).range :=
          fun ⟨z, hz⟩ => ha ⟨z, congrArg Prod.fst hz⟩
        simp only [M, Matrix.col_apply, cutMatrix, Matrix.of_apply, sub_zero, ite_eq_right (hz _)]
    · have hz (a : A) : (a, b) ∉ (f.prod g).range :=
        fun ⟨z, hz⟩ => hb ⟨z, congrArg Prod.snd hz⟩
      have hzero : M.col b = 0 := by
        funext a
        simp only [M, Matrix.col_apply, cutMatrix, Matrix.of_apply, sub_zero, ite_eq_right (hz _),
          Pi.zero_apply]
      rw [hzero]
      exact Submodule.zero_mem _
  · -- Representatives give a unit minor, with no averaging over a fibre.
    have hid : M.submatrix r c = 1 := by
      ext s t
      simp only [Matrix.submatrix_apply, r, c, entry, QuotientAddGroup.out_eq', Matrix.one_apply]
    simpa only [hid, Matrix.rank_one] using M.rank_submatrix_le r c

/-- Independent multiplicative form of OpenAI, *Arithmetic tensor geometry*,
Theorem A.1, equation (A.7), p. 96. Translation by `t` only permutes the bases.
All cardinalities and products are in the natural numbers. -/
theorem rank_cutMatrix_mul_card [Finite A] (C : AddSubgroup (A × B)) (t : A × B) :
    (cutMatrix K C t).rank * Nat.card C =
      Nat.card (C.map (AddMonoidHom.fst A B)) * Nat.card (C.map (AddMonoidHom.snd A B)) := by
  let f := (AddMonoidHom.fst A B).comp C.subtype
  let g := (AddMonoidHom.snd A B).comp C.subtype
  have hfg : (f.prod g).range = C := C.range_subtype
  have hshift : cutMatrix K C t =
      (cutMatrix K C 0).submatrix (Equiv.subRight t.1) (Equiv.subRight t.2) := by
    classical
    ext a b
    simp only [Matrix.submatrix_apply, cutMatrix, Matrix.of_apply, sub_zero]
    rfl
  have h : (cutMatrix K C 0).rank * Nat.card C =
      Nat.card f.range * Nat.card g.range := by
    have hr := rank_cutMatrix_range K f g
    rw [hfg, ← AddSubgroup.index_eq_card] at hr
    have hc : Nat.card C = (f.ker ⊓ g.ker).index := by
      rw [← AddMonoidHom.ker_prod, AddSubgroup.index_ker, hfg]
    -- [C : H ⊔ L] · [C : H ⊓ L] = [C : H] · [C : L] for the two kernels.
    rw [hr, hc, ← AddSubgroup.index_ker, ← AddSubgroup.index_ker, AddSubgroup.index_inf,
      ← AddSubgroup.relIndex_sup_left g.ker f.ker, ← mul_assoc, mul_comm _ (f.ker.relIndex _),
      AddSubgroup.relIndex_mul_index (le_sup_left : f.ker ≤ f.ker ⊔ g.ker)]
  rw [hshift, Matrix.rank_submatrix, h]
  simp only [f, g, AddMonoidHom.range_comp, AddSubgroup.range_subtype]

end GoldbachCircleToolkit.AbelianCodeCutRank
