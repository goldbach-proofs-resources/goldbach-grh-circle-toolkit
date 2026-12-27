import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Rank drops and multiplicities of polynomial matrices

A rank defect forces divisibility of a perturbed determinant. Apply this at
each specialization of one maximal minor and count its roots with multiplicity.
This gives a bound summed over distinct evaluation points, including matrices
with identically vanishing determinant and rectangular matrices.

Independent formulation and proofs after Q. Chen and K. Ye, *Partition rank
is linearly equivalent to analytic rank over finite fields* (PDF title),
arXiv:2611.30721v2, Lemma 4.1, p. 6,
and the divisible-error argument in OpenAI, *Arithmetic tensor geometry*,
December 2026, proof of Theorem 2.1, p. 6.
-/

namespace GoldbachCircleToolkit.PolynomialRankDrop

open Matrix Polynomial

variable {R S K m n : Type*} [CommRing R] [IsDomain R] [CommRing S]
  [Field K] [Fintype n]

section Determinant

-- Independence of the selected columns descends along an injective change of scalars.
private theorem card_le_rank_of_independent (f : R →+* S) (hf : Function.Injective f)
    (A : Matrix n n R) (s : Finset n)
    (hi : LinearIndependent S (fun j : s => (A.map f).col j.val)) :
    s.card ≤ A.rank := by
  have h : LinearIndependent R (fun j : s => A.col j.val) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro c hc j
    have hmap : ∑ i : s, f (c i) • (A.map f).col i.val = 0 := by
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, col_apply, map_apply,
        smul_eq_mul, map_sum, map_mul, map_zero] using congrArg f (congrFun hc k)
    exact hf ((hi (fun i => f (c i)) hmap j).trans (map_zero f).symm)
  rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe, ← finrank_span_eq_card h]
  have : Module.Finite R (Submodule.span R (Set.range A.col)) :=
    Module.Finite.span_of_finite R (Set.finite_range _)
  exact Submodule.finrank_mono (Submodule.span_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨j.val, rfl⟩))

variable [DecidableEq n] [IsDomain S]

/-- Independent form of the minor argument in *Arithmetic tensor geometry*,
Theorem 2.1, p. 6. A matrix congruent to the image of `A` gains one factor
of `d` in its determinant per missing rank. Neither primality nor a choice of
kernel basis modulo `d` is required. -/
theorem pow_dvd_det_of_dvd_sub (f : R →+* S) (hf : Function.Injective f)
    (A : Matrix n n R) (B : Matrix n n S) (d : S)
    (hd : ∀ i j, d ∣ B i j - f (A i j)) :
    d ^ (Fintype.card n - A.rank) ∣ B.det := by
  choose e he using hd
  let E : Matrix n n S := Matrix.of e
  let D := detRowAlternating (n := n) (R := S)
  have hB : B.col = (A.map f).col + (fun j => d • E.col j) := by
    funext j i
    exact (sub_eq_iff_eq_add'.mp (he i j))
  -- Expand in columns so that the rank bound works over domains as well as fields.
  rw [← Matrix.det_transpose]
  change _ ∣ D B.col
  rw [hB, AlternatingMap.map_add_univ]
  refine Finset.dvd_sum fun s _ => ?_
  let P := s.piecewise (A.map f).col E.col
  have hP : s.piecewise (A.map f).col (fun j => d • E.col j) =
      sᶜ.piecewise (fun j => d • P j) P := by
    funext j
    by_cases hj : j ∈ s <;> simp [P, Finset.piecewise, hj]
  rw [hP, show D (sᶜ.piecewise (fun j => d • P j) P) =
          d ^ sᶜ.card * D P from by
        simpa only [RingHom.id_apply, Finset.prod_const, smul_eq_mul] using!
          D.toMultilinearMap.map_piecewise_smul (fun _ => d) P sᶜ]
  -- In a nonzero summand, the columns retained from A must be independent.
  by_cases hz : D P = 0
  · simp [hz]
  have hli : LinearIndependent S (fun j : s => (A.map f).col j.val) := by
    have hi : LinearIndependent S P :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of P) hz
    convert hi.comp (fun j : s => j.val) Subtype.val_injective using 1
    funext j
    simp [P, Finset.piecewise, j.property]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  rw [Finset.card_compl]
  exact Nat.sub_le_sub_left (card_le_rank_of_independent f hf A s hli) _

/-- One-fibre divisibility from the proof of Chen–Ye, Lemma 4.1 (v2, p. 6),
independently restated without assuming that the determinant is nonzero. -/
theorem pow_dvd_det_of_eval (M : Matrix n n K[X]) (a : K) :
    (X - C a) ^ (Fintype.card n - (M.map (eval a)).rank) ∣ M.det := by
  apply pow_dvd_det_of_dvd_sub C C_injective (M.map (eval a))
  intro i j
  rw [dvd_iff_isRoot]
  simp [Polynomial.IsRoot]

end Determinant

private theorem natDegree_det_le (M : Matrix n n K[X]) [DecidableEq n] (d : ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg (σ i) i))

-- Select independent columns first, then independent rows of the resulting matrix.
private theorem exists_full_minor [Fintype m] (M : Matrix m n K) :
    ∃ (r : Fin M.rank → m) (c : Fin M.rank → n), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨ι, c, hc, hsc, hci⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofInjective c hc
  have hcsize : M.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsc, finrank_span_eq_card hci]
  let c' := c ∘ (Fintype.equivFinOfCardEq hcsize.symm).symm
  let N := M.submatrix id c'
  have hn : N.rank = M.rank := by
    have hi : LinearIndependent K N.col :=
      hci.comp _ (Fintype.equivFinOfCardEq hcsize.symm).symm.injective
    rw [Matrix.rank_eq_finrank_span_cols N, finrank_span_eq_card hi, Fintype.card_fin]
  obtain ⟨κ, r, hr, hsr, hri⟩ := exists_linearIndependent' K N.row
  let _ := Fintype.ofInjective r hr
  have hrsize : Fintype.card κ = M.rank := by
    rw [← hn, Matrix.rank_eq_finrank_span_row, ← hsr, finrank_span_eq_card hri]
  let e := (Fintype.equivFinOfCardEq hrsize).symm
  refine ⟨r ∘ e, c', ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact hri.comp e e.injective

/-- Independent summed version of Chen–Ye, arXiv:2611.30721v2, Lemma 4.1,
p. 6. The generic rank is over the rational function field. No lower bound
on the sample size or uniform bound on the specialized ranks is needed. -/
theorem sum_rank_drop_le [Fintype m] (M : Matrix m n K[X]) (s : Finset K)
    (d : ℕ) (hdeg : ∀ i j, (M i j).natDegree ≤ d) :
    let q := (M.map (algebraMap K[X] (RatFunc K))).rank
    ∑ a ∈ s, (q - (M.map (eval a)).rank) ≤ q * d := by
  classical
  let f := algebraMap K[X] (RatFunc K)
  let q := (M.map f).rank
  obtain ⟨r, c, h⟩ := exists_full_minor (M.map f)
  -- A single generically nonzero minor controls the drops at every point.
  let N := M.submatrix r c
  have hn : N.det ≠ 0 := by
    intro hz
    apply h
    change (f.mapMatrix N).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have hroot (a : K) : q - (M.map (eval a)).rank ≤ N.det.roots.count a := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hn]
    apply dvd_trans _ (pow_dvd_det_of_eval N a)
    apply pow_dvd_pow
    rw [Fintype.card_fin]
    exact Nat.sub_le_sub_left ((M.map (eval a)).rank_submatrix_le r c) q
  calc
    ∑ a ∈ s, (q - (M.map (eval a)).rank)
        ≤ ∑ a ∈ s, N.det.roots.count a := Finset.sum_le_sum fun a _ => hroot a
    _ ≤ ∑ a ∈ s ∪ N.det.roots.toFinset, N.det.roots.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = N.det.roots.card := Multiset.sum_count_eq_card fun a ha =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha)
    _ ≤ N.det.natDegree := Polynomial.card_roots' _
    _ ≤ q * d := by
      simpa only [Fintype.card_fin] using natDegree_det_le N d fun i j => hdeg (r i) (c j)

end GoldbachCircleToolkit.PolynomialRankDrop
