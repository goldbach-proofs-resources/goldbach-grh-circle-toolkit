import GoldbachCircleToolkit.GridCoefficientKit

/-!
# Two coefficient extraction rules

Independent examples after Uwe Schauz, *Quantitative Combinatorial Nullstellensatz*,
arXiv:1212.5694v1, Theorems 2.5 and 3.3(i), pp. 10 and 16.
-/

namespace GoldbachCircleToolkit.GridCoefficient

open Finset MvPolynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [DecidableEq K]

/-- With a degree bound in every variable the same grid recovers every
coefficient inside the box. -/
theorem boxRecoveryDemo (p : MvPolynomial σ K) (S : σ → Finset K)
    (hp : ∀ i, p.degreeOf i < #(S i)) (e : σ →₀ ℕ) (he : ∀ i, e i < #(S i)) :
    p.coeff e = ∑ x ∈ Fintype.piFinset S, eval x p *
      ∏ i, (Lagrange.basis (S i) id (x i)).coeff (e i) := by
  apply coeff_eq_sum_grid_of_leading p e S he
  intro d hd hne
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finsupp.ext_iff.mpr hne)
  exact ⟨i, (monomial_le_degreeOf i hd).trans_lt (hp i), hi⟩

/-- The squarefree coefficient using mixed finite differences on the Boolean cube.
The input polynomial need not be multilinear. -/
theorem booleanDifferenceDemo (p : MvPolynomial σ K) (hp : p.totalDegree ≤ Fintype.card σ) :
    p.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) =
      ∑ x ∈ Fintype.piFinset (fun _ : σ => ({0, 1} : Finset K)),
        eval x p * (-1) ^ #{i | x i = 0} := by
  let S : σ → Finset K := fun _ => {0, 1}
  let e : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have he (i : σ) : e i = 1 := by simp [e]
  have hS (i : σ) : #(S i) = e i + 1 := by simp [S, he]
  have hdeg : p.totalDegree ≤ ∑ i, e i := by simpa [he] using hp
  rw [coeff_eq_sum_grid_top p e S hS hdeg]
  refine sum_congr rfl fun x hx => ?_
  rw [div_eq_mul_inv, ← prod_inv_distrib, ← prod_const, prod_filter]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hi : x i ∈ ({0, 1} : Finset K) := Fintype.mem_piFinset.mp hx i
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with h | h
  · simp [S, h]
  · simp [S, h, show ({0, 1} : Finset K) = {1, 0} from Finset.pair_comm _ _]

end GoldbachCircleToolkit.GridCoefficient
