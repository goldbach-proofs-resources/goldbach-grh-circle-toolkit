/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Rank of a bilinear pairing after independent changes of variables.
Generalization of the contributors' rank-loss and full-rank tests.
Only the spaces carrying the original pairing must be finite-dimensional.
The pullback uses Mathlib's LinearMap.compl₁₂.
-/

import Mathlib.LinearAlgebra.Dual.Lemmas

namespace GoldbachCircleToolkit.BilinearRank

open Module

variable {K V W X Y : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Composition loses exactly the dimension of the part of the first
image killed by the second map. Only the middle space needs finite dimension. -/
private theorem rankCompAdd (f : X →ₗ[K] V) (h : V →ₗ[K] W) :
    finrank K (h.comp f).range + finrank K ↥(f.range ⊓ h.ker) = finrank K f.range := by
  rw [LinearMap.range_comp]
  have he := (h.comp f.range.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq f.range, Submodule.map_comap_subtype] at he
  exact he

variable [FiniteDimensional K W] (B : V →ₗ[K] W →ₗ[K] K) (f : X →ₗ[K] V) (g : Y →ₗ[K] W)

/-- The first change of variables misses a quotient modulo the left radical.
The second kills the functionals in the remaining image that vanish on the
right image. These two dimensions account for the entire rank loss. -/
theorem rankLossExact :
    finrank K (B.compl₁₂ f g).range +
        finrank K (V ⧸ (f.range ⊔ B.ker)) +
        finrank K ↥((B.comp f).range ⊓ g.dualMap.ker) =
      finrank K B.range := by
  change finrank K (g.dualMap.comp (B.comp f)).range + _ + _ = _
  have left := rankCompAdd f B
  have right := rankCompAdd (B.comp f) g.dualMap
  have total := B.finrank_range_add_finrank_ker
  have dim := Submodule.finrank_sup_add_finrank_inf_eq f.range B.ker
  have codim := (f.range ⊔ B.ker : Submodule K V).finrank_quotient_add_finrank
  omega

/-- The pullback loses at most the sum of the two image codimensions. -/
theorem rankLoss :
    finrank K B.range ≤ finrank K (B.compl₁₂ f g).range +
      finrank K (V ⧸ f.range) + finrank K (W ⧸ g.range) := by
  have total := rankLossExact B f g
  have sup := Submodule.finrank_mono
    (show f.range ≤ (f.range ⊔ B.ker : Submodule K V) from le_sup_left)
  have inf := Submodule.finrank_mono
    (show (B.comp f).range ⊓ g.dualMap.ker ≤ g.dualMap.ker from inf_le_right)
  have dual := g.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at dual
  have c := (f.range ⊔ B.ker : Submodule K V).finrank_quotient_add_finrank
  have cf := f.range.finrank_quotient_add_finrank
  have cg := g.range.finrank_quotient_add_finrank
  have hr : finrank K g.dualMap.ker = finrank K (W ⧸ g.range) := by
    exact Nat.add_left_cancel (dual.trans ((Nat.add_comm _ _).trans cg).symm)
  rw [← total]
  exact Nat.add_le_add (Nat.add_le_add_left (by omega) _) (inf.trans_eq hr)

/-- Pullback rank cannot exceed any of the three input ranks. -/
theorem rankUpper :
    finrank K (B.compl₁₂ f g).range ≤
      min (finrank K B.range) (min (finrank K f.range) (finrank K g.range)) := by
  have total := rankLossExact B f g
  have left := rankCompAdd f B
  have right := rankCompAdd (B.comp f) g.dualMap
  have bound := Submodule.finrank_mono (LinearMap.range_comp_le_range (B.comp f) g.dualMap)
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at bound
  change finrank K (g.dualMap.comp (B.comp f)).range + _ + _ = _ at total
  change finrank K (g.dualMap.comp (B.comp f)).range ≤ _
  omega

/-- For a perfect pairing, full rank detects simultaneous surjectivity.
Equal dimensions and injectivity on the left suffice for perfectness. -/
theorem fullRank_iff (hi : Function.Injective B) (hd : finrank K V = finrank K W) :
    finrank K (B.compl₁₂ f g).range = finrank K V ↔
      Function.Surjective f ∧ Function.Surjective g := by
  have upper := rankUpper B f g
  have hf := f.range.finrank_quotient_add_finrank
  have hg := g.range.finrank_quotient_add_finrank
  constructor
  · intro h
    exact ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega)),
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))⟩
  · rintro ⟨sf, sg⟩
    have loss := rankLoss B f g
    have hr := LinearMap.finrank_range_of_inj hi
    have ef : finrank K f.range = finrank K V := by
      rw [LinearMap.range_eq_top.mpr sf, finrank_top]
    have eg : finrank K g.range = finrank K W := by
      rw [LinearMap.range_eq_top.mpr sg, finrank_top]
    omega

end GoldbachCircleToolkit.BilinearRank
