/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simultaneous rank loci of rectangular matrices

A field-valued point of a commutative ring determines ranks for a finite family
of matrices. A single element of the ring cuts out a principal open on which
none of these ranks drops. Among specializations of the given point, all the
ranks on that open agree with their original values.

For univariate polynomial matrices this gives simultaneous equality with the
rational function ranks off a finite set. The exceptional set can contain every
element of a finite field.
-/

namespace GoldbachCircleToolkit.PolynomialRankLocus

open Polynomial Filter

variable {R K L : Type*} [CommRing R] [Field K] [Field L]
  {m n : Type*} [Fintype m] [Fintype n]

-- Select a spanning collection of columns and then a basis of the restricted rows.
private theorem full_minor (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  classical
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  rw [← A.rank_eq_finrank_span_cols] at h
  obtain ⟨f, hf, hspan, _⟩ := h
  choose c hc using hf
  let C := A.submatrix id c
  have hC : C.col = f := funext hc
  have hrank : Module.finrank K (Submodule.span K (Set.range C.row)) = A.rank := by
    rw [← C.rank_eq_finrank_span_row, C.rank_eq_finrank_span_cols, hC, hspan,
      ← A.rank_eq_finrank_span_cols]
  have h' := Submodule.exists_fun_fin_finrank_span_eq K (Set.range C.row)
  rw [hrank] at h'
  obtain ⟨g, hg, _, hli⟩ := h'
  choose r hr using hg
  have hR : (A.submatrix r c).row = g := funext hr
  rw [← hR] at hli
  exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero⟩

private theorem minor_bound (A : Matrix m n R) (φ : R →+* K) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (E : Type*) [Field E] (ψ : R →+* E),
      ψ d ≠ 0 → (A.map φ).rank ≤ (A.map ψ).rank := by
  obtain ⟨r, c, hd⟩ := full_minor (A.map φ)
  refine ⟨(A.submatrix r c).det, ?_, ?_⟩
  · rwa [φ.map_det_submatrix]
  · intro E _ ψ h
    rw [ψ.map_det_submatrix] at h
    simpa only [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] using
      (A.map ψ).rank_submatrix_le r c

/-- Ranks cannot increase when the kernel of the coefficient map grows.
The two fields may have different characteristics. -/
theorem rank_le_of_ker_le (A : Matrix m n R) (φ : R →+* K) (ψ : R →+* L)
    (h : RingHom.ker φ ≤ RingHom.ker ψ) : (A.map ψ).rank ≤ (A.map φ).rank := by
  obtain ⟨d, hd, hb⟩ := minor_bound A ψ
  exact hb K φ fun hz => hd (h (show d ∈ RingHom.ker φ from hz))

/-- One principal open through `φ` preserves all the ranks simultaneously under
specialization. The family may contain matrices of different shapes, including
empty matrices, and the coefficient ring may have zero divisors. -/
theorem exists_rank_locus {ι : Type*} [Fintype ι] {rows cols : ι → Type*}
    [∀ i, Fintype (rows i)] [∀ i, Fintype (cols i)]
    (A : ∀ i, Matrix (rows i) (cols i) R) (φ : R →+* K) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (E : Type*) [Field E] (ψ : R →+* E),
      RingHom.ker φ ≤ RingHom.ker ψ → ψ d ≠ 0 →
        ∀ i, ((A i).map ψ).rank = ((A i).map φ).rank := by
  choose d hd hb using fun i => minor_bound (A i) φ
  refine ⟨∏ i, d i, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  · intro E _ ψ hker hprod i
    rw [map_prod] at hprod
    exact le_antisymm (rank_le_of_ker_le (A i) φ ψ hker)
      (hb i E ψ (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)))

/-- Outside a common finite exceptional set the specialized ranks equal the
ranks over the rational function field, simultaneously for the entire family. -/
theorem eventually_rank_eq_generic {ι : Type*} [Fintype ι] {rows cols : ι → Type*}
    [∀ i, Fintype (rows i)] [∀ i, Fintype (cols i)]
    (A : ∀ i, Matrix (rows i) (cols i) K[X]) :
    ∀ᶠ t in cofinite, ∀ i, ((A i).map (eval t)).rank =
      ((A i).map (algebraMap K[X] (RatFunc K))).rank := by
  let φ := algebraMap K[X] (RatFunc K)
  obtain ⟨d, hd, h⟩ := exists_rank_locus A φ
  have hne : d ≠ 0 := fun hz => hd (hz ▸ map_zero φ)
  refine (eventually_eval_ne_zero_cofinite hne).mono fun t ht => h K (evalRingHom t) ?_ ht
  rw [(RingHom.injective_iff_ker_eq_bot φ).mp (RatFunc.algebraMap_injective K)]
  exact bot_le

/-- One cofinite set of parameters works against *every* field-valued reference
point, including evaluations in extension fields. In particular, the rank at any
fixed parameter is a lower bound for all but finitely many parameters. -/
theorem eventually_rank_dominates (A : Matrix m n K[X]) :
    ∀ᶠ t in cofinite, ∀ (E : Type*) [Field E] (ψ : K[X] →+* E),
      (A.map ψ).rank ≤ (A.map (eval t)).rank := by
  have hg := eventually_rank_eq_generic
    (rows := fun _ : Unit => m) (cols := fun _ : Unit => n) (fun _ => A)
  refine hg.mono fun t ht E _ ψ => ?_
  rw [ht ()]
  apply rank_le_of_ker_le
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (RatFunc.algebraMap_injective K)]
  exact bot_le

end GoldbachCircleToolkit.PolynomialRankLocus
