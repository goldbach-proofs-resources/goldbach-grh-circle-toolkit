/- Copyright (c) 2026 YiMing-N8S. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SignedRankCoverKit

/-!
# Two independent copies of one operator

With two identical terms, opposite signs cancel. This gives a matching on two
vertices that attains the rank inequality, and a loop that forces equality in
the cover bound.
-/

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace GoldbachCircleToolkit.SignedRankCover

/-- Of the four sign pairs, exactly two give zero and two preserve the rank. -/
theorem duplicateRankDemo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    (𝔼 ε, (Module.finrank ℝ (signedSum (fun _ : Bool => T) ε).range : ℝ)) =
      (Module.finrank ℝ T.range : ℝ) / 2 := by
  have h (ε : Bool → Bool) :
      (Module.finrank ℝ (signedSum (fun _ : Bool => T) ε).range : ℝ) =
        if ε true = ε false then (Module.finrank ℝ T.range : ℝ) else 0 := by
    rw [signedSum, Fintype.sum_bool, ← add_smul]
    cases ht : ε true <;> cases hf : ε false <;> norm_num
    all_goals rw [LinearMap.range_smul _ _ (by norm_num)]
  simp_rw [h]
  rw [Fintype.expect_eq_sum_div_card, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, Equiv.boolArrowEquivProd, Fintype.card_fun]
  ring

/-- Flip the two basis vectors. The one-edge matching has size one, exactly
the average rank. Both endpoints cost at most two in total. -/
theorem swapDemo :
    let b := EuclideanSpace.basisFun Bool ℝ
    let A := fun _ : Bool => (b.equiv b (Equiv.swap false true)).toLinearEquiv.toLinearMap
    let r := 𝔼 ε, (Module.finrank ℝ (signedSum A ε).range : ℝ)
    r = 1 ∧ ∃ C : Finset Bool, (false ∈ C ∨ true ∈ C) ∧ (C.card : ℝ) ≤ 2 * r := by
  intro b A r
  let e := b.equiv b (Equiv.swap false true)
  have hs (s : Bool) : (A s).IsSymmetric := by
    intro x y
    change ⟪e x, y⟫ = ⟪x, e y⟫
    have he : e.symm = e := by simp [e]
    have h := e.inner_map_map x (e.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply, he] at h
    exact h
  have hc (s : Bool) (x) : ‖A s x‖ ≤ ‖x‖ := (e.norm_map x).le
  have edge : A false (b false) = b true := by
    change b.equiv b (Equiv.swap false true) (b false) = _
    simp
  let v : Unit ⊕ Unit ↪ Bool := Equiv.boolEquivPUnitSumPUnit.symm.toEmbedding
  have matching := matching_le_mean_rank b A hs hc v (by
    intro m
    cases m
    exact ⟨false, by simpa [v, Equiv.boolEquivPUnitSumPUnit] using edge⟩)
  obtain ⟨C, hC, hcost⟩ := exists_cover b A hs hc
  refine ⟨le_antisymm ?_ (by simpa only [Fintype.card_unit, Nat.cast_one] using matching),
    C, hC false false true edge, hcost⟩
  have hd : Module.finrank ℝ (A false).range ≤ 2 := by
    simpa only [finrank_euclideanSpace, Fintype.card_bool] using (A false).range.finrank_le
  unfold r
  rw [show A = fun _ : Bool => A false from rfl, duplicateRankDemo]
  have hd' : (Module.finrank ℝ (A false).range : ℝ) ≤ 2 := by exact_mod_cast hd
  linarith only [hd']

/-- The identity in dimension one represents a loop. Every valid cover
must contain the vertex. The rank average is 1/2, so the factor two is sharp
for the statement allowing loops. -/
theorem loopDemo :
    let A := fun _ : Bool => (LinearMap.id : EuclideanSpace ℝ Unit →ₗ[ℝ] EuclideanSpace ℝ Unit)
    let r := 𝔼 ε, (Module.finrank ℝ (signedSum A ε).range : ℝ)
    r = 1 / 2 ∧ ∃ C : Finset Unit, () ∈ C ∧ (C.card : ℝ) = 2 * r := by
  intro A r
  have hr : r = 1 / 2 := by
    unfold r A
    have full : (LinearMap.id : EuclideanSpace ℝ Unit →ₗ[ℝ] EuclideanSpace ℝ Unit).range = ⊤ :=
      LinearMap.range_eq_top.mpr fun y => ⟨y, rfl⟩
    rw [duplicateRankDemo, full]
    norm_num [finrank_euclideanSpace]
  obtain ⟨C, h, hcost⟩ := exists_cover (EuclideanSpace.basisFun Unit ℝ) A
    (fun _ => LinearMap.IsSymmetric.id) (fun _ _ => le_rfl)
  have mem : () ∈ C := or_self_iff.mp (h false () () rfl)
  refine ⟨hr, C, mem, le_antisymm hcost ?_⟩
  have hpos : (1 : ℝ) ≤ C.card := by exact_mod_cast Finset.card_pos.mpr ⟨(), mem⟩
  linarith only [hr, hpos]

end GoldbachCircleToolkit.SignedRankCover
