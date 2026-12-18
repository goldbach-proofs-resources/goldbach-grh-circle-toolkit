import GoldbachCircleToolkit.CompactBarycentricSpanner

/-- A finite real vector sample containing a basis has a basis from that sample
in which each sampled vector has coordinates bounded by one. -/
theorem compactBarycentricSpannerDemo {d : ℕ} (S : Finset (Fin d → ℝ))
    (full : ∃ A : Matrix (Fin d) (Fin d) ℝ, (∀ j, A.col j ∈ S) ∧ A.det ≠ 0) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, (∀ j, B.col j ∈ S) ∧ B.det ≠ 0 ∧
      ∀ x ∈ S, ∃ c : Fin d → ℝ, (∀ j, |c j| ≤ 1) ∧ B.mulVec c = x :=
  GoldbachCircleToolkit.exists_barycentric_spanner_of_isCompact
    (S : Set (Fin d → ℝ)) S.finite_toSet.isCompact full
