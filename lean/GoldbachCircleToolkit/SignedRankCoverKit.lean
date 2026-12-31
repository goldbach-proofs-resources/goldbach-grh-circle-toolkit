/- Copyright (c) 2026 YiMing-N8S. OpenAI Codex assisted. Released under Apache-2.0.
Mathematical source: JasperHuwww/Jasper-Math-Notes,
L-erdos-p1157/ramsey/paired-sign-rank.md, §1, at threshold zero.
Original formalization. See docs/attribution.d/SignedRankCoverKit.md. -/
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import GoldbachCircleToolkit.TwoSidedSpectralCoverKit

/-!
# A common vertex cover from mean signed rank

Fix an orthonormal basis `b` of a finite-dimensional real inner product space.
Each symmetric contraction `A s` represents an edge `i,j` when `A s (b i) = b j`.
Repeated operators and loops are allowed. A nonzero matrix entry alone is insufficient.

* `sum_weight` identifies the total projection weight with the mean rank.
* `edge_weight` makes these weights a fractional vertex cover for the signed family.
* `exists_cover` thresholds at one half to obtain a single cover of size at most
  twice the mean rank, simultaneously for all operators.

The projection argument also works with any uniform finite sample and a permutation
of that sample witnessing the required differences (`edge_weight_of_perm`).
-/

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace GoldbachCircleToolkit.SignedRankCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- The two sample points may have different kernels. Only the second operator
needs to be symmetric. The nonzero scale of the difference does not affect the bound. -/
theorem projection_pair (P Q A : E →ₗ[ℝ] E) (x y : E) (hQ : Q.IsSymmetric)
    (hdiff : ∃ c : ℝ, c ≠ 0 ∧ P - Q = c • A) (hA : ∀ z, ‖A z‖ ≤ ‖z‖)
    (hy : ‖y‖ = 1) (hxy : A x = y) :
    1 ≤ ‖P.kerᗮ.starProjection x‖ ^ 2 + ‖Q.kerᗮ.starProjection y‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := hdiff
  -- On ker P we have c A = -Q, whose image is perpendicular to ker Q.
  have vanishes (z : E) (hz : z ∈ P.ker) : Q.ker.starProjection (A z) = 0 := by
    have heq : c • A z = -Q z := by
      rw [← LinearMap.smul_apply, ← h, LinearMap.sub_apply, LinearMap.mem_ker.mp hz, zero_sub]
    suffices hzero : c • Q.ker.starProjection (A z) = 0 from
      (smul_eq_zero.mp hzero).resolve_left hc
    rw [← map_smul, heq, map_neg, neg_eq_zero]
    apply Q.ker.starProjection_apply_eq_zero_iff.mpr
    intro w hw
    rw [← hQ w z, LinearMap.mem_ker.mp hw, inner_zero_left]
  have bound : ‖Q.ker.starProjection y‖ ≤ ‖P.kerᗮ.starProjection x‖ := by
    calc
      _ = ‖Q.ker.starProjection (A (P.kerᗮ.starProjection x))‖ := by
        rw [Submodule.starProjection_orthogonal_val, map_sub, hxy, map_sub,
          vanishes _ (P.ker.starProjection_apply_mem x), sub_zero]
      _ ≤ _ := (Q.ker.norm_starProjection_apply_le _).trans (hA _)
  calc
    1 = ‖y‖ ^ 2 := by rw [hy, one_pow]
    _ = _ := Submodule.norm_sq_eq_add_norm_sq_starProjection y Q.ker
    _ ≤ _ := add_le_add (pow_le_pow_left₀ (norm_nonneg _) bound 2) le_rfl

/-- Parseval in a basis of the subspace and then in the ambient basis. -/
theorem sum_projection_sq (b : OrthonormalBasis ι ℝ E) (K : Submodule ℝ E) :
    (∑ i, ‖K.starProjection (b i)‖ ^ 2) = (Module.finrank ℝ K : ℝ) := by
  let u := stdOrthonormalBasis ℝ K
  have h (i : ι) : ‖K.starProjection (b i)‖ ^ 2 = ∑ j, ‖⟪b i, (u j : E)⟫‖ ^ 2 := by
    change ‖K.orthogonalProjectionOnto (b i)‖ ^ 2 = _
    rw [← u.sum_sq_norm_inner_left]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp_rw [h]
  rw [sum_comm]
  have hunit (j : Fin (Module.finrank ℝ K)) : ‖(u j : E)‖ = 1 := u.norm_eq_one j
  simp_rw [b.sum_sq_norm_inner_right, hunit, one_pow]
  simp

/-- Mean squared length of the projection onto the orthogonal complement of the kernel. -/
def weight (P : Ω → E →ₗ[ℝ] E) (x : E) : ℝ :=
  𝔼 ω, ‖(P ω).kerᗮ.starProjection x‖ ^ 2

/-- Every unit vector receives a weight in the closed unit interval. -/
theorem weight_mem_unitInterval [Nonempty Ω] (P : Ω → E →ₗ[ℝ] E) (x : E) (hx : ‖x‖ = 1) :
    weight P x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨expect_nonneg fun _ _ => sq_nonneg _, expect_le univ_nonempty fun ω _ => ?_⟩
  simpa only [hx, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) ((P ω).kerᗮ.norm_starProjection_apply_le x) 2

/-- The identity holds for arbitrary operators, without symmetry or norm assumptions. -/
theorem sum_weight (b : OrthonormalBasis ι ℝ E) (P : Ω → E →ₗ[ℝ] E) :
    ∑ i, weight P (b i) = 𝔼 ω, (Module.finrank ℝ (P ω).range : ℝ) := by
  unfold weight
  rw [← expect_sum_comm]
  refine expect_congr rfl fun ω _ => ?_
  rw [sum_projection_sq]
  have h := (P ω).ker.finrank_add_finrank_orthogonal
  have h' := (P ω).finrank_range_add_finrank_ker
  exact congrArg Nat.cast (by omega)

/-- A permutation pairs each sample with another one. The contraction taking
`x` to `y` is the same throughout, while its nonzero scalar factor may vary. -/
theorem edge_weight_of_perm [Nonempty Ω] (P : Ω → E →ₗ[ℝ] E) (e : Equiv.Perm Ω)
    (A : E →ₗ[ℝ] E) (x y : E) (hP : ∀ ω, (P ω).IsSymmetric)
    (hdiff : ∀ ω, ∃ c : ℝ, c ≠ 0 ∧ P ω - P (e ω) = c • A)
    (hA : ∀ z, ‖A z‖ ≤ ‖z‖) (hy : ‖y‖ = 1) (hxy : A x = y) :
    1 ≤ weight P x + weight P y := by
  unfold weight
  have he : (𝔼 ω, ‖(P (e ω)).kerᗮ.starProjection y‖ ^ 2) =
      𝔼 ω, ‖(P ω).kerᗮ.starProjection y‖ ^ 2 :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  rw [← he, ← expect_add_distrib]
  exact le_expect univ_nonempty fun ω _ =>
    projection_pair _ _ A x y (hP _) (hdiff ω) hA hy hxy

variable {S : Type*} [Fintype S]

/-- Uniform Boolean assignments encode independent signs, true for +1 and false for -1. -/
def signedSum (A : S → E →ₗ[ℝ] E) (ε : S → Bool) : E →ₗ[ℝ] E :=
  ∑ s, (if ε s then (1 : ℝ) else -1) • A s

variable [DecidableEq S]

/-- A single sign flip pairs all samples for an edge represented by `A s`.
Only that member of the family needs a contraction bound for this inequality. -/
theorem edge_weight (A : S → E →ₗ[ℝ] E) (hs : ∀ s, (A s).IsSymmetric)
    (s : S) (hc : ∀ z, ‖A s z‖ ≤ ‖z‖) (x y : E) (hy : ‖y‖ = 1) (hxy : A s x = y) :
    1 ≤ weight (signedSum A) x + weight (signedSum A) y := by
  let flip : Equiv.Perm (S → Bool) :=
    Function.Involutive.toPerm (fun ε t => if t = s then !(ε t) else ε t)
      (by intro ε; funext t; by_cases h : t = s <;> simp [h])
  refine edge_weight_of_perm (signedSum A) flip (A s) x y ?_ ?_ hc hy hxy
  · intro ε
    exact LinearMap.isSymmetric_sum univ fun t _ =>
      LinearMap.IsSymmetric.smul (by simp) (hs t)
  · intro ε
    refine ⟨(if ε s then (1 : ℝ) else -1) - (if !(ε s) then 1 else -1),
      by cases ε s <;> norm_num, ?_⟩
    unfold signedSum
    rw [← sum_sub_distrib, sum_eq_single s, sub_smul]
    · simp [flip, Function.Involutive.toPerm]
    · intro t _ h
      simp [flip, Function.Involutive.toPerm, h]
    · simp

/-- A matching gives a lower bound on mean signed rank, with no factor of two.
The two copies of `M` index left and right endpoints. Injectivity makes the
whole list of endpoints disjoint, including across the two sides. -/
theorem matching_le_mean_rank {M : Type*} [Fintype M] (b : OrthonormalBasis ι ℝ E)
    (A : S → E →ₗ[ℝ] E) (hs : ∀ s, (A s).IsSymmetric) (hc : ∀ s z, ‖A s z‖ ≤ ‖z‖)
    (v : M ⊕ M ↪ ι) (h : ∀ m, ∃ s, A s (b (v (.inl m))) = b (v (.inr m))) :
    (Fintype.card M : ℝ) ≤ 𝔼 ε, (Module.finrank ℝ (signedSum A ε).range : ℝ) := by
  let w := fun i => weight (signedSum A) (b i)
  rw [← sum_weight b]
  calc
    _ = ∑ _m : M, (1 : ℝ) := by simp
    _ ≤ ∑ m : M, (w (v (.inl m)) + w (v (.inr m))) := by
      apply sum_le_sum
      intro m _
      obtain ⟨s, hm⟩ := h m
      exact edge_weight A hs s (hc s) _ _ (b.norm_eq_one _) hm
    _ = ∑ i ∈ univ.map v, w i := by
      rw [sum_map, Fintype.sum_sum_type, sum_add_distrib]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i =>
      (weight_mem_unitInterval _ _ (b.norm_eq_one i)).1

/-- One cover for every represented edge in the family, at cost at most twice
the mean signed rank. A loop `i = j` forces inclusion of that vertex. -/
theorem exists_cover (b : OrthonormalBasis ι ℝ E) (A : S → E →ₗ[ℝ] E)
    (hs : ∀ s, (A s).IsSymmetric) (hc : ∀ s z, ‖A s z‖ ≤ ‖z‖) :
    ∃ C : Finset ι, (∀ s i j, A s (b i) = b j → i ∈ C ∨ j ∈ C) ∧
      (C.card : ℝ) ≤ 2 * 𝔼 ε, (Module.finrank ℝ (signedSum A ε).range : ℝ) := by
  classical
  let w := fun i => weight (signedSum A) (b i)
  let C := univ.filter fun i => 1 / 2 ≤ w i
  refine ⟨C, ?_, ?_⟩
  · intro s i j h
    have hij : 1 ≤ w i + w j := edge_weight A hs s (hc s) _ _ (b.norm_eq_one j) h
    simp only [C, mem_filter, mem_univ, true_and]
    by_cases hi : 1 / 2 ≤ w i
    · exact Or.inl hi
    · exact Or.inr (by linarith only [hi, hij])
  · have hp := TwoSidedSpectralCover.paid C w (c := 1 / 2)
      (fun i => (weight_mem_unitInterval _ _ (b.norm_eq_one i)).1)
      (fun _ hi => (mem_filter.mp hi).2) (sum_weight b (signedSum A)).le
    linarith only [hp]

end GoldbachCircleToolkit.SignedRankCover
