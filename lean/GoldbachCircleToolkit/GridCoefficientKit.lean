import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coefficients from values on finite grids

Independent field versions of Uwe Schauz, *Quantitative Combinatorial
Nullstellensatz*, arXiv:1212.5694v1, Definition 3.1 and Theorems 3.2–3.3,
pp. 14–16. A monomial outside the grid's degree box may still contribute
zero to a particular coefficient. Only one coordinate has to detect it.

The first lemma isolates the step from moments to coefficients. Its points
need not form a grid.
-/

namespace GoldbachCircleToolkit.GridCoefficient

open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The linearity step in Schauz (2012), proof of Theorem 3.2, p. 15,
independently reformulated for arbitrary weighted samples over a commutative
semiring. It suffices to check the moments on the support of `p`. -/
theorem coeff_eq_sum_of_moments {R ι : Type*} [CommSemiring R] (p : MvPolynomial σ R)
    (e : σ →₀ ℕ) (s : Finset ι) (x : ι → σ → R) (w : ι → R)
    (h : ∀ d ∈ p.support, ∑ j ∈ s, (∏ i, x j i ^ d i) * w j =
      if d = e then 1 else 0) :
    p.coeff e = ∑ j ∈ s, eval (x j) p * w j := by
  simp_rw [eval_eq', sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine Eq.symm ((sum_congr rfl fun d hd => congrArg (p.coeff d * ·) (h d hd)).trans ?_)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  split
  · rfl
  · rename_i he
    exact (not_ne_iff.mp (mt mem_support_iff.mpr he)).symm

variable {K : Type*} [Field K] [DecidableEq K]

private theorem moment (s : Finset K) (d e : ℕ) (hd : d < #s) :
    ∑ y ∈ s, y ^ d * (Lagrange.basis s id y).coeff e =
      if d = e then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial K) ^ d).degree < #s :=
    (Polynomial.degree_X_pow_le d).trans_lt (WithBot.coe_lt_coe.mpr hd)
  have h := congrArg (fun q : Polynomial K => q.coeff e)
    (Lagrange.eq_interpolate (s := s) (v := id) (Set.injOn_id _) hdeg)
  simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_X_pow, Polynomial.coeff_X_pow, id_eq, eq_comm] using h.symm

/-- An independent version of Schauz (2012), Theorem 3.2(i), pp. 14–15.
Each other support monomial must differ from `e` in some coordinate whose
exponent is below that coordinate's grid size. Other exponents are unrestricted. -/
theorem coeff_eq_sum_grid_of_leading (p : MvPolynomial σ K) (e : σ →₀ ℕ)
    (S : σ → Finset K) (he : ∀ i, e i < #(S i))
    (h : ∀ d ∈ p.support, d ≠ e → ∃ i, d i < #(S i) ∧ d i ≠ e i) :
    p.coeff e = ∑ x ∈ Fintype.piFinset S, eval x p *
      ∏ i, (Lagrange.basis (S i) id (x i)).coeff (e i) := by
  apply coeff_eq_sum_of_moments p e (Fintype.piFinset S) id
    (fun x => ∏ i, (Lagrange.basis (S i) id (x i)).coeff (e i))
  intro d hd
  simp only [id_eq, ← prod_mul_distrib]
  rw [← prod_univ_sum S (fun i y => y ^ d i * (Lagrange.basis (S i) id y).coeff (e i))]
  split
  · rename_i hde
    subst d
    exact prod_eq_one fun i _ => (moment (S i) _ _ (he i)).trans (ite_eq_left rfl)
  · rename_i hde
    obtain ⟨i, hi, hne⟩ := h d hd hde
    exact prod_eq_zero (mem_univ i) ((moment (S i) _ _ hi).trans (ite_eq_right hne))

/-- Top coefficient formula, independently reformulated after Schauz (2012),
Theorem 3.3(i), p. 16. This needs only a total degree bound. The grid sizes
determine the denominator, a product of nonzero differences. -/
theorem coeff_eq_sum_grid_top (p : MvPolynomial σ K) (e : σ →₀ ℕ)
    (S : σ → Finset K) (hS : ∀ i, #(S i) = e i + 1) (hp : p.totalDegree ≤ ∑ i, e i) :
    p.coeff e = ∑ x ∈ Fintype.piFinset S, eval x p /
      ∏ i, ∏ y ∈ (S i).erase (x i), (x i - y) := by
  have he (i) : e i < #(S i) := by rw [hS]; exact Nat.lt_succ_self _
  have h (d) (hd : d ∈ p.support) (hne : d ≠ e) :
      ∃ i, d i < #(S i) ∧ d i ≠ e i := by
    by_contra hbad
    have hle (i) : e i ≤ d i :=
      le_of_not_gt fun hlt => hbad ⟨i, hlt.trans (he i), hlt.ne⟩
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finsupp.ext_iff.mpr hne)
    have hlt : ∑ j, e j < ∑ j, d j :=
      sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) (Ne.symm hi)⟩
    have hdeg := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    exact hlt.not_ge (hdeg.trans hp)
  rw [coeff_eq_sum_grid_of_leading p e S he h]
  refine sum_congr rfl fun x hx => ?_
  rw [div_eq_mul_inv, ← prod_inv_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hxi := Fintype.mem_piFinset.mp hx i
  have hinj : Set.InjOn id (S i : Set K) := Set.injOn_id _
  have hdeg := Lagrange.natDegree_basis (s := S i) hinj hxi
  rw [hS, Nat.add_sub_cancel] at hdeg
  rw [← hdeg, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hinj hxi]
  rfl

end GoldbachCircleToolkit.GridCoefficient
