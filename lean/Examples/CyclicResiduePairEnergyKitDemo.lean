import GoldbachCircleToolkit.CyclicResiduePairEnergyKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.CyclicResiduePairEnergy

namespace GoldbachCircleToolkit.Examples.CyclicResiduePairEnergy

theorem nonunit_multiplier_example (Q : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter
      (fun t => closeResidue 12 3 (8*q) (8*t)), |f q| * |f t|) ≤
      ((Q/3+1 : ℕ) : ℝ)*∑ q ∈ Icc 1 Q, f q^2 := by
  have h := gcd_pair_abs Q 12 3 8 (by decide) f
  norm_num at h ⊢
  exact h

theorem selected_signed_example (Q M H j : ℕ) (hM : 0 < M)
    (keep : ℕ → ℕ → Prop) (f : ℕ → ℝ) :
    |∑ q ∈ Icc 1 Q, ∑ t ∈ (Icc 1 Q).filter
      (fun t => keep q t ∧ closeResidue M H (j*q) (j*t)), f q*f t| ≤
      (((Q/(M/j.gcd M)+1)*(2*(H/j.gcd M)+1) : ℕ) : ℝ)*∑ q ∈ Icc 1 Q, f q^2 := by
  exact masked_gcd_pair_abs Q M H j hM keep f

end GoldbachCircleToolkit.Examples.CyclicResiduePairEnergy
