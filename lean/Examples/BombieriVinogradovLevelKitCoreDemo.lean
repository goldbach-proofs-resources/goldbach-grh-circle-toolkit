import GoldbachCircleToolkit.BombieriVinogradovLevelKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.BombieriVinogradovLevelKitCore`

Concrete finite arithmetic-progression examples, instantiations of the
weighted remainder bound, the dyadic level decomposition, the Type I
reduction, and the weighted Cauchy–Schwarz transfer. The file ends with
`#print axioms` for every public theorem of the module.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkitExamples.BombieriVinogradovLevelKitCoreDemo

open GoldbachCircleToolkit.BombieriVinogradovLevel

/-- `apError` for `f n = n` with zero main term at `X = 6`, `q = 4`, `a = 1`:
only `n = 1` and `n = 5` qualify, giving `1 + 5 = 6`. -/
theorem demo_apError_eq_six :
    apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 1 = 6 := by
  unfold apError
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  norm_num

/-- `apError` at `X = 6`, `q = 3`, `a = 1`: `n = 1, 4` contribute `5`. -/
theorem demo_apError_eq_five :
    apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3 1 = 5 := by
  unfold apError
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  norm_num

/-- The `q = 1` edge case: every `n ≤ 6` belongs to the single residue class,
so the error is `1 + 2 + ... + 6 = 21`. -/
theorem demo_apError_q_one :
    apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 1 0 = 21 := by
  unfold apError
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  norm_num

/-- `apMaxError` at `X = 6`, `q = 4`: the reduced residues are `1` and `3`,
whose errors are `6` and `3`, hence the maximum is `6`. -/
theorem demo_apMaxError_q_four :
    apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 = 6 := by
  have hres : reducedResidues 4 = ({1, 3} : Finset ℕ) := by decide
  have hne : (reducedResidues 4).Nonempty := by rw [hres]; decide
  unfold apMaxError
  rw [dite_eq_left hne]
  simp only [hres]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    have ha' : a = 1 ∨ a = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      exact ha
    rcases ha' with rfl | rfl
    · unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
    · unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
  · have h1 : apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 1 = 6 := by
      unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
    have hle := Finset.le_sup'
      (fun a => |apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 a|)
      (by simp : (1 : ℕ) ∈ ({1, 3} : Finset ℕ))
    rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hle
    linarith

/-- `apMaxError` at `q = 3`: residues `1` and `2` have errors `5` and
`2 + 5 = 7`, hence the maximum is `7`. -/
theorem demo_apMaxError_q_three :
    apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3 = 7 := by
  have hres : reducedResidues 3 = ({1, 2} : Finset ℕ) := by decide
  have hne : (reducedResidues 3).Nonempty := by rw [hres]; decide
  unfold apMaxError
  rw [dite_eq_left hne]
  simp only [hres]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    have ha' : a = 1 ∨ a = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      exact ha
    rcases ha' with rfl | rfl
    · unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
    · unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
  · have h2 : apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3 2 = 7 := by
      unfold apError
      rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
      norm_num
    have hle := Finset.le_sup'
      (fun a => |apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3 a|)
      (by simp : (2 : ℕ) ∈ ({1, 2} : Finset ℕ))
    rw [h2, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at hle
    linarith

/-- Weighted remainder bound at `X = 6`, `Q = 4` with unit weights and the
constant residue `a q = 1`. -/
theorem demo_bv_weighted_remainder_bound :
    |∑ q ∈ Finset.Icc 1 4, (1 : ℝ) *
        apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q 1| ≤
      ∑ q ∈ Finset.Icc 1 4, (1 : ℝ) *
        apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q :=
  bv_weighted_remainder_bound (f := fun n : ℕ => (n : ℝ))
    (mainTerm := fun _ _ _ => (0 : ℝ)) (X := 6) (Q := 4)
    (lam := fun _ => 1) (L := fun _ => 1) (a := fun _ => 1)
    (fun q _ => by norm_num)
    (fun q _ => Nat.coprime_one_left q)
    (fun q _ => rfl)

/-- Constant specialization with signed weights `λ q = -1` and `C = 1`. -/
theorem demo_bv_weighted_remainder_bound_const :
    |∑ q ∈ Finset.Icc 1 4, (-1 : ℝ) *
        apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q 1| ≤
      1 * bvAverageError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 :=
  bv_weighted_remainder_bound_const (f := fun n : ℕ => (n : ℝ))
    (mainTerm := fun _ _ _ => (0 : ℝ)) (X := 6) (Q := 4) (C := 1)
    (lam := fun _ => -1) (a := fun _ => 1)
    (fun q _ => by norm_num)
    (fun q _ => Nat.coprime_one_left q)
    (fun q _ => rfl)

/-- Dyadic level decomposition at `Q = 5`: the blocks are `{1}`, `{2, 3}`,
`{4, 5}` and `[1, 5]` is their disjoint union. -/
theorem demo_bv_dyadic_level_decomposition :
    bvAverageError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 5 =
      ∑ j ∈ Finset.range (Nat.log 2 5 + 1),
        ∑ q ∈ bvDyadicBlock 5 j,
          apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q :=
  bv_dyadic_level_decomposition (fun n : ℕ => (n : ℝ))
    (fun _ _ _ => (0 : ℝ)) 6 5

/-- Uniform dyadic block bound at `Q = 4`, where the block constants are the
block error sums themselves. -/
theorem demo_bv_dyadic_level_uniform_bound :
    bvAverageError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4 ≤
      ∑ j ∈ Finset.range (Nat.log 2 4 + 1),
        ((bvDyadicBlock 4 j).card : ℝ) *
          ∑ q ∈ bvDyadicBlock 4 j,
            apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q := by
  refine bv_dyadic_level_uniform_bound (fun n : ℕ => (n : ℝ))
    (fun _ _ _ => (0 : ℝ)) 6 4 (fun j =>
      ∑ q ∈ bvDyadicBlock 4 j,
        apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q) ?_
  intro j _ q hq
  exact Finset.single_le_sum
    (f := fun q' => apMaxError (fun n : ℕ => (n : ℝ))
      (fun _ _ _ => (0 : ℝ)) 6 q')
    (fun q' hq' => apMaxError_nonneg (fun n : ℕ => (n : ℝ))
      (fun _ _ _ => (0 : ℝ)) 6 q' (by
        have h := (Finset.mem_Icc.mp hq').1
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        omega)) hq

/-- Exact convolution rearrangement at `D = 2`, `X = 10`, `q = 3`, `a = 1`. -/
theorem demo_typeI_ap_sum_eq :
    (∑ n ∈ Finset.Icc 1 10,
        if n % 3 = 1 % 3 then
          typeIConv (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ)) 2 n else 0) =
      typeIApSum (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ)) 2 10 3 1 :=
  typeI_ap_sum_eq _ _ 2 10 3 1

/-- Unit congruence reduction at `q = 3`, `d = 2`, `r = 2` (since
`2 * 2 = 4 ≡ 1 mod 3`). -/
theorem demo_typeI_congruence_coprime (m : ℕ) :
    (2 * m) % 3 = 1 % 3 ↔ m % 3 = (2 * 1) % 3 :=
  typeI_congruence_coprime (q := 3) (d := 2) (a := 1) (r := 2) (m := m)
    (by norm_num)

/-- General gcd cancellation at `d = 6`, `q = 9`, `a = 3`: divide all three
by `gcd 6 9 = 3`. -/
theorem demo_typeI_congruence_cancel (m : ℕ) :
    (6 * m) % 9 = 3 % 9 ↔ (2 * m) % 3 = 1 % 3 := by
  have h := typeI_congruence_cancel (d := 6) (q := 9) (a := 3) (m := m)
    (by norm_num) (by norm_num)
  simpa using h

/-- Non-solvable case at `d = 6`, `q = 9`, `a = 2`: since `gcd 6 9 = 3 ∤ 2`,
no `m` satisfies `6 * m ≡ 2 mod 9`. -/
theorem demo_typeI_congruence_none (m : ℕ) :
    (6 * m) % 9 ≠ 2 % 9 :=
  typeI_congruence_none (d := 6) (q := 9) (a := 2) (m := m) (by norm_num)

/-- Type I error rearrangement at `D = 2`, `X = 10`, `q = 3`, `a = 1` with
`shift q d = d` (both `1` and `2` are self-inverse modulo `3`). -/
theorem demo_typeI_apError_eq :
    apError (typeIConv (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ)) 2)
        (typeIMainTerm (fun _ => (1 : ℝ)) (fun _ _ _ => (0 : ℝ))
          (fun _ d => d) 2) 10 3 1 =
      ∑ d ∈ Finset.Icc 1 2, (1 : ℝ) *
        apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ))
          (10 / d) 3 ((d * 1) % 3) := by
  refine typeI_apError_eq (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ))
    (fun _ _ _ => (0 : ℝ)) (fun _ d => d) 2 10 3 1 ?_
  intro d hd
  have hd' : d = 1 ∨ d = 2 := by
    have h := (Finset.mem_Icc.mp hd).1
    have h2 := (Finset.mem_Icc.mp hd).2
    omega
  rcases hd' with rfl | rfl <;> norm_num

/-- Type I distribution-level bound across several moduli: outer cutoff `D = 1`
and moduli `q ≤ 3`, with unit weights and residue `a q = 1`. -/
theorem demo_bv_typeI_level_reduction :
    |∑ q ∈ Finset.Icc 1 3, (1 : ℝ) *
        apError (typeIConv (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ)) 1)
          (typeIMainTerm (fun _ => (1 : ℝ)) (fun _ _ _ => (0 : ℝ))
            (fun _ _ => 1) 1) 10 q 1| ≤
      ∑ d ∈ Finset.Icc 1 1, |(1 : ℝ)| *
        ∑ q ∈ Finset.Icc 1 3, (1 : ℝ) *
          apMaxError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ))
            (10 / d) q := by
  refine bv_typeI_level_reduction (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ))
    (fun _ _ _ => (0 : ℝ)) (fun _ _ => 1) 1 10 3
    (fun _ => 1) (fun _ => 1) (fun _ => 1) ?_ ?_ ?_
  · intro q _ d hd
    have hd1 : d = 1 := by
      have h := (Finset.mem_Icc.mp hd).1
      have h2 := (Finset.mem_Icc.mp hd).2
      omega
    subst hd1
    norm_num
  · intro q _
    norm_num
  · intro q _
    exact Nat.coprime_one_left q

/-- Constant specialization of the Type I bound with `C = 1`. -/
theorem demo_bv_typeI_level_reduction_const :
    |∑ q ∈ Finset.Icc 1 3, (1 : ℝ) *
        apError (typeIConv (fun _ => (1 : ℝ)) (fun n : ℕ => (n : ℝ)) 1)
          (typeIMainTerm (fun _ => (1 : ℝ)) (fun _ _ _ => (0 : ℝ))
            (fun _ _ => 1) 1) 10 q 1| ≤
      ∑ d ∈ Finset.Icc 1 1, |(1 : ℝ)| *
        (1 * bvAverageError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ))
          (10 / d) 3) := by
  refine bv_typeI_level_reduction_const (fun _ => (1 : ℝ))
    (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) (fun _ _ => 1) 1 10 3
    (fun _ => 1) (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro q _ d hd
    have hd1 : d = 1 := by
      have h := (Finset.mem_Icc.mp hd).1
      have h2 := (Finset.mem_Icc.mp hd).2
      omega
    subst hd1
    norm_num
  · intro q _
    norm_num
  · intro q _
    exact Nat.coprime_one_left q

/-- Weighted Cauchy–Schwarz transfer at `X = 6`, `Q = 3` with weights
`w q = q` and residue `a q = 1`. -/
theorem demo_bv_cauchy_schwarz_l2_transfer :
    (bvWeightedL1Error (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3
        (fun q => (q : ℝ)) (fun _ => 1)) ^ 2 ≤
      (∑ q ∈ Finset.Icc (1 : ℕ) 3, (q : ℝ)) *
        bvWeightedL2Energy (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3
          (fun q => (q : ℝ)) (fun _ => 1) :=
  bv_cauchy_schwarz_l2_transfer (fun n : ℕ => (n : ℝ))
    (fun _ _ _ => (0 : ℝ)) 6 3 (fun q => (q : ℝ)) (fun _ => 1)
    (fun q _ => Nat.cast_nonneg q)

/-- Square-root form of the transfer at `X = 6`, `Q = 3`, `w q = q`. -/
theorem demo_bv_l1_le_sqrt_l2 :
    bvWeightedL1Error (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3
        (fun q => (q : ℝ)) (fun _ => 1) ≤
      Real.sqrt ((∑ q ∈ Finset.Icc (1 : ℕ) 3, (q : ℝ)) *
        bvWeightedL2Energy (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3
          (fun q => (q : ℝ)) (fun _ => 1)) :=
  bv_l1_le_sqrt_l2 (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 3
    (fun q => (q : ℝ)) (fun _ => 1) (fun q _ => Nat.cast_nonneg q)

/-- Unit-weight form at `X = 6`, `Q = 4`. -/
theorem demo_bv_l1_le_sqrt_card_mul_l2 :
    (∑ q ∈ Finset.Icc 1 4,
        |apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q 1|) ≤
      Real.sqrt ((4 : ℝ) * ∑ q ∈ Finset.Icc 1 4,
        (apError (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 q 1) ^ 2) :=
  bv_l1_le_sqrt_card_mul_l2 (fun n : ℕ => (n : ℝ)) (fun _ _ _ => (0 : ℝ)) 6 4
    (fun _ => 1)

end GoldbachCircleToolkitExamples.BombieriVinogradovLevelKitCoreDemo

#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.reducedResidues_nonempty
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.coprime_mod
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.apMaxError_nonneg
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.apError_abs_le_apMaxError
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_weighted_remainder_bound
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_weighted_remainder_bound_const
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bvDyadicBlock_disjoint
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_dyadic_biUnion
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_dyadic_level_decomposition
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_dyadic_level_uniform_bound
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_dyadic_level_sum_bound
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeI_ap_sum_eq
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeI_congruence_coprime
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeI_congruence_cancel
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeI_congruence_none
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeIInnerSum_eq_apSum
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.typeI_apError_eq
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_typeI_level_reduction
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_typeI_level_reduction_const
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_cauchy_schwarz_l2_transfer
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_l1_le_sqrt_l2
#print axioms GoldbachCircleToolkit.BombieriVinogradovLevel.bv_l1_le_sqrt_card_mul_l2
