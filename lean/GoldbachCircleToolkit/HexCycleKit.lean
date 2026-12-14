/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia
-/
import Mathlib

/-!
# HexCycleKit

C₆ counts (ordered alternating six-tuples in a bipartite graph, each undirected
six-cycle counted six times), together with two algebraic identities:

* `GoldbachCircleToolkit.HexCycle.trace_cube_add_rankOne` :
  `trace ((A + vecMulVec x x) ^ 3) = Z A + J x + 3 * (v A x + z x * w A x)`
* `GoldbachCircleToolkit.HexCycle.variance_identity` :
  `∑ t, (L t - B) ^ 2 = ∑ t, (L t) ^ 2 - card α * B ^ 2 + 2 * B * (card α * B - ∑ t, L t)`

Pure Mathlib.
-/

open Matrix
open scoped Matrix

namespace GoldbachCircleToolkit.HexCycle

/-- C₆ 的有序六元组计数：p,q,r 两两不同，u,v,w 两两不同，
    Adj 为二部邻接关系；每个无向六环计入六次，与评论的归一化一致。 -/
def C6 {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (Adj : P → L → Prop) [DecidableRel Adj] : ℕ :=
  (Finset.univ.filter fun t : (P × P × P) × (L × L × L) =>
    let p := t.1.1
    let q := t.1.2.1
    let r := t.1.2.2
    let u := t.2.1
    let v := t.2.2.1
    let w := t.2.2.2
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      Adj p u ∧ Adj q u ∧ Adj q v ∧ Adj r v ∧ Adj r w ∧ Adj p w).card

section TraceKit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Z = Σ_{p,q,r} G_{pq} G_{qr} G_{rp} -/
noncomputable def Z (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j * A j k * A k i

/-- z = xᵀ x -/
noncomputable def z (x : ι → ℝ) : ℝ := x ⬝ᵥ x

/-- w = xᵀ A x -/
noncomputable def w (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

/-- v = xᵀ A² x -/
noncomputable def v (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ (A *ᵥ x))

/-- 主项 J = (xᵀ x)³ = (M s² Σ (p−1)⁻²)³ -/
noncomputable def J (x : ι → ℝ) : ℝ := (z x) ^ 3

omit [DecidableEq ι] in
lemma trace_mul3_eq (M N P : Matrix ι ι ℝ) :
    trace (M * N * P) = ∑ i, ∑ j, ∑ k, M i j * N j k * P k i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
lemma trace_AAA (A : Matrix ι ι ℝ) : trace (A * A * A) = Z A := by
  rw [trace_mul3_eq]
  simp [Z]

omit [DecidableEq ι] in
lemma trace_mul_rankOne (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    trace (M * vecMulVec x x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.mul_vecMulVec M x x, Matrix.trace_vecMulVec, dotProduct_comm]

omit [DecidableEq ι] in
lemma trace_AAB (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    trace (A * A * vecMulVec x x) = v A x := by
  rw [trace_mul_rankOne (A * A) x]
  rw [show (A * A) *ᵥ x = A *ᵥ (A *ᵥ x) from (mulVec_mulVec x A A).symm]
  rfl

omit [DecidableEq ι] in
lemma trace_ABB (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    trace (A * vecMulVec x x * vecMulVec x x) = z x * w A x := by
  rw [mul_vecMulVec A x x, vecMulVec_mul_vecMulVec (A *ᵥ x) x x x, trace_vecMulVec]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ x) x]
  rfl

omit [DecidableEq ι] in
lemma trace_BBB (x : ι → ℝ) :
    trace (vecMulVec x x * vecMulVec x x * vecMulVec x x) = (z x) ^ 3 := by
  rw [vecMulVec_mul_vecMulVec x x x x]
  rw [vecMulVec_mul_vecMulVec x ((x ⬝ᵥ x) • x) x x]
  rw [trace_vecMulVec]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, z]
  ring

/-- 三迹恒等式：tr((G + x xᵀ)³) = Z + J(S) + 3(v + z w) -/
theorem trace_cube_add_rankOne (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    trace ((A + vecMulVec x x) ^ 3)
      = Z A + J x + 3 * (v A x + z x * w A x) := by
  have hcube : (A + vecMulVec x x) ^ 3 =
      A * A * A
        + (A * A * vecMulVec x x + A * vecMulVec x x * A
            + vecMulVec x x * A * A)
        + (A * vecMulVec x x * vecMulVec x x
            + vecMulVec x x * A * vecMulVec x x
            + vecMulVec x x * vecMulVec x x * A)
        + vecMulVec x x * vecMulVec x x * vecMulVec x x := by
    rw [pow_three']
    noncomm_ring
  rw [hcube]
  simp only [Matrix.trace_add]
  rw [trace_AAA A]
  rw [trace_AAB A x]
  rw [Matrix.trace_mul_cycle A (vecMulVec x x) A, trace_AAB A x]
  rw [Matrix.trace_mul_cycle (vecMulVec x x) A A,
    Matrix.trace_mul_cycle A (vecMulVec x x) A, trace_AAB A x]
  rw [trace_ABB A x]
  rw [← Matrix.trace_mul_cycle A (vecMulVec x x) (vecMulVec x x), trace_ABB A x]
  rw [Matrix.trace_mul_cycle (vecMulVec x x) (vecMulVec x x) A, trace_ABB A x]
  rw [trace_BBB x]
  simp only [J]
  ring

end TraceKit

section VarianceKit

/-- 差分恒等式的纯代数核：对任意有限类型的 L(t) 与常数 B 成立。 -/
lemma variance_identity {α : Type*} [Fintype α] (L : α → ℝ) (B : ℝ) :
    ∑ t, (L t - B) ^ 2
      = (∑ t, (L t) ^ 2) - (Fintype.card α : ℝ) * B ^ 2
        + 2 * B * ((Fintype.card α : ℝ) * B - ∑ t, L t) := by
  have h1 : ∀ t, (L t - B) ^ 2 = (L t) ^ 2 - 2 * B * L t + B ^ 2 := by
    intro t
    ring
  have h2 : ∑ t, (2 * B * L t) = 2 * B * ∑ t, L t := by
    rw [Finset.mul_sum]
  have h3 : ∑ t : α, B ^ 2 = (Fintype.card α : ℝ) * B ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2, h3]
  ring

end VarianceKit

end GoldbachCircleToolkit.HexCycle
