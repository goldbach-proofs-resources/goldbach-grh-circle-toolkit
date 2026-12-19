import Mathlib

/-!
# Regular points in a fiber of a separated polynomial system

Row `i` evaluates the sum of the univariate polynomials `f i j` at their
respective coordinates. For a positive degree bound `d`, a fiber has at
most `d ^ Fintype.card ι` points with invertible Jacobian. This holds over
any field, even when the fiber also contains infinitely many singular points.

* `card_le_of_regular` counts a finite family with injective coordinates.
* `regularFiber_encard_le` bounds the whole set of regular solutions.

The determinant of a matrix of divided differences separates distinct
solutions. Its expansion uses only monomials with each exponent below
`d`, so the evaluation matrix has rank at most the number of such monomials.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.SeparatedPolynomialFiber

open Finset Polynomial Matrix
open scoped Classical

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {f : ι → ι → K[X]} {x y : ι → K} {d : ℕ}

/-- The components are sums of separate univariate polynomials. -/
def systemValue (f : ι → ι → K[X]) (x : ι → K) (i : ι) := ∑ j, (f i j).eval (x j)

/-- The entry in row `i`, column `j` is the derivative of `f i j` evaluated at `x j`. -/
def jacobian (f : ι → ι → K[X]) (x : ι → K) : Matrix ι ι K :=
  .of fun i j => (derivative (f i j)).eval (x j)

/-- A polynomial difference quotient in each column, including on the diagonal. -/
def dividedMatrix (f : ι → ι → K[X]) (x y : ι → K) : Matrix ι ι K :=
  .of fun i j => ((f i j) /ₘ (X - C (y j))).eval (x j)

/-- Multiplication by `a - b` recovers the difference of values, also when `a = b`. -/
theorem secant_value (p : K[X]) (a b : K) :
    (p /ₘ (X - C b)).eval a * (a - b) = p.eval a - p.eval b := by
  have h := congrArg (eval a) (modByMonic_add_div p (X - C b))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at h
  exact (mul_comm ..).trans (eq_sub_of_add_eq' h)

omit [Fintype ι] [DecidableEq ι] in
theorem secant_self (f : ι → ι → K[X]) (x : ι → K) : dividedMatrix f x x = jacobian f x := by
  ext i j
  have h := congrArg (eval (x j))
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative (f i j) (x j))
  simpa only [dividedMatrix, jacobian, of_apply, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero] using h

omit [DecidableEq ι] in
theorem secant_mul (f : ι → ι → K[X]) (x y : ι → K) :
    (dividedMatrix f x y).mulVec (x - y) = systemValue f x - systemValue f y := by
  funext i
  simp only [mulVec, dotProduct, dividedMatrix, of_apply, Pi.sub_apply, secant_value,
    systemValue, sum_sub_distrib]

/-- Two different points in the same fiber give a singular divided difference matrix. -/
theorem secant_zero (eq : systemValue f x = systemValue f y) (ne : x ≠ y) :
    (dividedMatrix f x y).det = 0 := by
  by_contra nz
  apply ne
  apply sub_eq_zero.mp
  apply mulVec_injective_of_det_ne_zero nz
  rw [secant_mul, eq, sub_self, mulVec_zero]

theorem secant_expansion {p : K[X]} (dp : 0 < d) (deg : p.natDegree ≤ d) (a b : K) :
    (p /ₘ (X - C b)).eval a =
      ∑ j : Fin d, (p /ₘ (X - C b)).coeff j.val * a ^ j.val := by
  have low : (p /ₘ (X - C b)).natDegree < d := by
    rw [natDegree_divByMonic p (monic_X_sub_C _), natDegree_X_sub_C]
    omega
  rw [eval_eq_sum_range' low, ←Fin.sum_univ_eq_sum_range]

/-- Select the coefficient of degree `k j` in column `j`. -/
def coefficientMatrix (f : ι → ι → K[X]) (y : ι → K) (k : ι → Fin d) : Matrix ι ι K :=
  .of fun i j => ((f i j) /ₘ (X - C (y j))).coeff (k j).val

/-- Evaluate one monomial of the expansion indexed by `k`. -/
def monomialValue (x : ι → K) (k : ι → Fin d) := ∏ j, x j ^ (k j).val

/-- Expand by columns and group the coefficients by their exponent vectors. -/
theorem expand_det (dp : 0 < d) (deg : ∀ i j, (f i j).natDegree ≤ d) (x y : ι → K) :
    (dividedMatrix f x y).det =
      ∑ k : ι → Fin d, monomialValue x k * (coefficientMatrix f y k).det := by
  have split (i j) : dividedMatrix f x y i j =
      ∑ k : Fin d, ((f i j) /ₘ (X - C (y j))).coeff k.val * x j ^ k.val :=
    secant_expansion dp (deg i j) _ _
  rw [det_apply']
  simp only [split, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [det_apply', mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib]
  simp only [coefficientMatrix, of_apply, monomialValue]
  ring

/-- Factorization of an invertible diagonal matrix bounds its size. -/
theorem rank_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Matrix α β K) (V : Matrix β α K)
    (nz : ∀ a, (U * V) a a ≠ 0)
    (off : ∀ a b, a ≠ b → (U * V) a b = 0) :
    Fintype.card α ≤ Fintype.card β := by
  let v (i) := (U * V) i i
  have diag : U * V = diagonal v := by
    ext a b
    by_cases h : a = b
    · subst b
      simp only [diagonal_apply_eq, v]
    rw [off a b h, diagonal_apply_ne _ h]
  have unit : IsUnit (U * V) := by
    rw [isUnit_iff_isUnit_det, diag, det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun a _ => nz a
  rw [←rank_of_isUnit _ unit]
  exact (rank_mul_le U V).trans ((min_le_left ..).trans (rank_le_card_width _))

/-- Bound an injectively indexed family of regular points with the same system value.
No finiteness or regularity assumption on other points of the fiber is required. -/
theorem card_le_of_regular {α : Type*} (dp : 0 < d)
    (deg : ∀ i j, (f i j).natDegree ≤ d)
    (S : Finset α) (p : α → ι → K) (inj : Set.InjOn p S)
    (same : ∀ a ∈ S, ∀ b ∈ S, systemValue f (p a) = systemValue f (p b))
    (regular : ∀ a ∈ S, (jacobian f (p a)).det ≠ 0) :
    S.card ≤ d ^ Fintype.card ι := by
  let U : Matrix S (ι → Fin d) K := .of fun a k => monomialValue (p a) k
  let V : Matrix (ι → Fin d) S K := .of fun k a => (coefficientMatrix f (p a) k).det
  have evals (a b : S) : (U * V) a b = (dividedMatrix f (p a) (p b)).det := by
    rw [Matrix.mul_apply, expand_det dp deg]
    rfl
  have diag (a : S) : (U * V) a a ≠ 0 := by
    rw [evals, secant_self]
    exact regular a a.property
  have off (a b : S) (ne : a ≠ b) : (U * V) a b = 0 := by
    rw [evals]
    exact secant_zero (same a a.property b b.property)
      (fun e => ne (Subtype.ext (inj a.property b.property e)))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using rank_bound U V diag off

/-- All points in the fiber at `b` with nonzero Jacobian determinant. -/
def regularFiber (f : ι → ι → K[X]) (b : ι → K) : Set (ι → K) :=
  {x | systemValue f x = b ∧ (jacobian f x).det ≠ 0}

/-- The extended cardinal bound also gives finiteness over infinite fields. -/
theorem regularFiber_encard_le (dp : 0 < d) (deg : ∀ i j, (f i j).natDegree ≤ d)
    (b : ι → K) :
    (regularFiber f b).encard ≤ ↑(d ^ Fintype.card ι) := by
  have bound (T : Finset (ι → K)) (h : ↑T ⊆ regularFiber f b) :
      T.card ≤ d ^ Fintype.card ι :=
    card_le_of_regular dp deg T id Function.injective_id.injOn
      (fun _ ha _ hb => (h ha).1.trans (h hb).1.symm) (fun _ ha => (h ha).2)
  have fin : (regularFiber f b).Finite := by
    by_contra h
    obtain ⟨T, sub, size⟩ := Set.Infinite.exists_subset_card_eq h (d ^ Fintype.card ι + 1)
    exact Nat.not_succ_le_self _ (size ▸ bound T sub)
  have upper := bound fin.toFinset (by simp)
  rw [← fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr upper

end

end GoldbachCircleToolkit.SeparatedPolynomialFiber
