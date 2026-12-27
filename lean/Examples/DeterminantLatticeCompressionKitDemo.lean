import GoldbachCircleToolkit.DeterminantLatticeCompressionKit

namespace GoldbachCircleToolkit.Examples.DeterminantLatticeCompression

open Finset GoldbachCircleToolkit.DeterminantLatticeCompression
open scoped Classical

/-- Positive and negative vertical quotients occur in the same lattice. -/
theorem signed_quotient_example :
    compress 5 2 (1,7) = (1,1) ∧ compress 5 2 (3,1) = (3,-1) ∧
      det (compress 5 2 (1,7)) (compress 5 2 (3,1)) = -4 := by
  norm_num [compress, det]

/-- A rectangular original window gives coupled, rather than rectangular,
conditions after compression: exchanging the vertical coordinates can leave it. -/
theorem compressed_window_is_coupled :
    (1 ≤ (expand 5 2 (1,1)).2 ∧ (expand 5 2 (1,1)).2 ≤ 7) ∧
    (1 ≤ (expand 5 2 (3,-1)).2 ∧ (expand 5 2 (3,-1)).2 ≤ 7) ∧
    ¬(1 ≤ (expand 5 2 (1,-1)).2 ∧ (expand 5 2 (1,-1)).2 ≤ 7) ∧
    ¬(1 ≤ (expand 5 2 (3,1)).2 ∧ (expand 5 2 (3,1)).2 ≤ 7) := by
  norm_num [expand]

/-- Primitivity needs the stated coprimality with the modulus. -/
theorem modulus_coprimality_needed :
    IsCoprime (2 : ℤ) 1 ∧ ¬IsCoprime (expand 2 0 (2,1)).1 (expand 2 0 (2,1)).2 := by
  refine ⟨isCoprime_one_right, ?_⟩
  change ¬IsCoprime (2 : ℤ) 2
  rintro ⟨u, v, h⟩
  omega

/-- A selector can depend jointly and asymmetrically on both original points. -/
theorem coupled_mask_transfer (N c : ℤ) (hN : N ≠ 0) (S T : Finset Point)
    (hS : ∀ p ∈ S, InLattice N c p) (hT : ∀ q ∈ T, InLattice N c q)
    (P : Point → Point → Prop) (W : Point → Point → ℂ) (K : ℤ → ℂ) :
    (∑ p ∈ S.image (compress N c), ∑ q ∈ T.image (compress N c),
      if P (expand N c p) (expand N c q) then
        W (expand N c p) (expand N c q)*K (N*det p q) else 0) =
      ∑ p ∈ S, ∑ q ∈ T, if P p q then W p q*K (det p q) else 0 := by
  simpa only [det_expand] using joint_sum_compress N c hN S T hS hT
    (fun p q => if P p q then W p q*K (det p q) else 0)

/-- One pivot supplies a slope for a whole finite family, rather than one per edge. -/
theorem family_common_slope (N : ℤ) (pivot : Point) (S : Finset Point)
    (hcop : IsCoprime pivot.1 N) (hedge : ∀ q ∈ S, N ∣ det pivot q) :
    ∃ c : ℤ, ∀ q ∈ S, InLattice N c q :=
  exists_common_slope N pivot hcop (↑S) hedge

end GoldbachCircleToolkit.Examples.DeterminantLatticeCompression
