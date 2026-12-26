import GoldbachCircleToolkit.DirectedWeightedSchurKit

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.Examples.DirectedWeightedSchur
open GoldbachCircleToolkit.DirectedWeightedSchur

/-- Degree bounds of 100*K and K give coefficient 20*K after symmetrizing. -/
theorem asymmetric_degrees {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f e : ι → ℝ) (K : ℝ)
    (hrow : ∀ i ∈ S, ((S.filter (F i)).card : ℝ) ≤ 100*K*e i)
    (hcol : ∀ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ) ≤ K*e j) :
    mass S (fun i j => F i j ∨ F j i) f ≤ 20*K*(∑ i ∈ S, e i*(f i)^2) := by
  have hr : ∀ i ∈ S, ((S.filter (F i)).card : ℝ) ≤ K*100*e i := by
    intro i hi
    convert hrow i hi using 1
    ring
  have hb := symmetrized_sqrt_le S F f e K 100 (by norm_num) hr hcol
  norm_num at hb
  nlinarith only [hb]

/-- A squared degree ratio yields a linear coefficient in its positive root. -/
theorem squared_degree_ratio {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ι → Prop) (f e : ι → ℝ) (K t : ℝ) (ht : 0 < t)
    (hrow : ∀ i ∈ S, ((S.filter (F i)).card : ℝ) ≤ K*t^2*e i)
    (hcol : ∀ j ∈ S, ((S.filter (fun i => F i j)).card : ℝ) ≤ K*e j) :
    mass S (fun i j => F i j ∨ F j i) f ≤ 2*K*t*(∑ i ∈ S, e i*(f i)^2) := by
  simpa only [Real.sqrt_sq_eq_abs,abs_of_pos ht] using
    symmetrized_sqrt_le S F f e K (t^2) (sq_pos_of_pos ht) hrow hcol

end GoldbachCircleToolkit.Examples.DirectedWeightedSchur
