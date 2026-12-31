/-
Invert triangular polynomial substitutions with unit diagonal coefficients by recursion on weights.
Main results include WeightedInverse.homogeneous_bind, WeightedInverse.StrictlyLower, WeightedInverse.triangular, WeightedInverse.solve, WeightedInverse.triangular_inverse, WeightedInverse.homogeneous_solve, WeightedInverse.strictlyLower_of_homogeneous.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Inverting triangular polynomial substitutions

The index set may be infinite. Each coordinate only uses a finite polynomial,
and recursion proceeds along natural-number weights. For a homogeneous
remainder in positive weights, vanishing linear coefficients imply triangularity.
-/

namespace GoldbachCircleToolkit.WeightedInverse

open MvPolynomial

variable {A ι κ : Type*} [CommRing A]

/-- Weighted degrees are preserved by substitutions between two graded
polynomial rings with different sets of variables. -/
theorem homogeneous_bind {w : ι → ℕ} {v : κ → ℕ} (F : ι → MvPolynomial κ A)
    (hF : ∀ i, IsWeightedHomogeneous v (F i) (w i))
    {p : MvPolynomial ι A} {d : ℕ} (hp : IsWeightedHomogeneous w p d) :
    IsWeightedHomogeneous v (bind₁ F p) d := by
  rw [p.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [bind₁_monomial, ← hp (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.prod
  exact fun j _ => (hF j).pow _

/-- A positive grading detects strict triangularity without computing a variable set. -/
theorem bind_eq_of_lower_weights {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {p : MvPolynomial ι A} {d : ℕ} (hp : IsWeightedHomogeneous w p d)
    (hlin : ∀ i, p.coeff (Finsupp.single i 1) = 0)
    {F G : ι → MvPolynomial κ A} (h : ∀ j, w j < d → F j = G j) :
    bind₁ F p = bind₁ G p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [bind₁_monomial, bind₁_monomial]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finsupp.mem_support_iff.mp hj
  have he := Finsupp.weight_sub_single_add (w := w) hj'
  rw [hp (mem_support_iff.mp hm)] at he
  have hwj : w j < d := by
    by_contra hge
    have hz : Finsupp.weight w (m - Finsupp.single j 1) = 0 := by omega
    have heq : m - Finsupp.single j 1 = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero ((Finsupp.le_weight w (hw i).ne' _).trans hz.le)
    have hm' := Finsupp.sub_add_single_one_cancel hj'
    rw [heq, zero_add] at hm'
    exact mem_support_iff.mp hm (hm' ▸ hlin j)
  rw [h j hwj]

/-- The diagonal units can vary with the coordinate. -/
noncomputable def triangular (u : ι → Aˣ) (R : ι → MvPolynomial ι A) (i : ι) :=
  C (u i : A) * X i + R i

/-- Recursively solve the equations of a triangular substitution. -/
noncomputable def solve (w : ι → ℕ) (u : ι → Aˣ) (R : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  C (↑(u i)⁻¹ : A) * (X i - bind₁
    (fun j => if _h : w j < w i then solve w u R j else 0) (R i))
termination_by w i


variable {w : ι → ℕ} (u : ι → Aˣ) {R : ι → MvPolynomial ι A}

/-- Every coordinate depends only on the values assigned to lower-weight variables. -/
def StrictlyLower (w : ι → ℕ) (R : ι → MvPolynomial ι A) : Prop :=
  ∀ i (F G : ι → MvPolynomial ι A), (∀ j, w j < w i → F j = G j) →
    bind₁ F (R i) = bind₁ G (R i)

private theorem solve_eq (h : StrictlyLower w R) (i : ι) :
    solve w u R i = C (↑(u i)⁻¹ : A) * (X i - bind₁ (solve w u R) (R i)) := by
  rw [solve]
  congr 2
  exact h i _ _ (fun j hj => dite_eq_left hj)

/-- An explicit two-sided inverse, with no finiteness assumption on the variables. -/
theorem triangular_inverse (h : StrictlyLower w R) (i : ι) :
    bind₁ (triangular u R) (solve w u R i) = X i ∧
    bind₁ (solve w u R) (triangular u R i) = X i := by
  constructor
  · induction i using (measure w).wf.induction with
    | h i ih =>
      have hr : bind₁ (fun j => bind₁ (triangular u R) (solve w u R j)) (R i) = R i := by
        rw [h i _ X (fun j hj => ih j hj), bind₁_X_left]
        rfl
      rw [solve_eq u h i, map_mul, bind₁_C_right, map_sub, bind₁_X_right, bind₁_bind₁, hr,
        triangular, add_sub_cancel_right, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rw [triangular, map_add, map_mul, bind₁_C_right, bind₁_X_right, solve_eq u h i,
      ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, sub_add_cancel]

/-- Solving a homogeneous system preserves the grading. -/
theorem homogeneous_solve (hR : ∀ i, IsWeightedHomogeneous w (R i) (w i)) (i : ι) :
    IsWeightedHomogeneous w (solve w u R i) (w i) := by
  induction i using (measure w).wf.induction with
  | h i ih =>
    rw [solve]
    apply IsWeightedHomogeneous.C_mul
    apply (isWeightedHomogeneous_X A w i).sub
    apply homogeneous_bind _ _ (hR i)
    intro j
    split
    · exact ih j (by assumption)
    · exact isWeightedHomogeneous_zero A w _

/-- A homogeneous remainder with vanishing linear terms is triangular in positive weights. -/
theorem strictlyLower_of_homogeneous (hw : ∀ i, 0 < w i)
    (hR : ∀ i, IsWeightedHomogeneous w (R i) (w i))
    (hl : ∀ i j, (R i).coeff (Finsupp.single j 1) = 0) : StrictlyLower w R :=
  fun i _ _ h => bind_eq_of_lower_weights hw (hR i) (hl i) h

end GoldbachCircleToolkit.WeightedInverse
