import Mathlib

/-!
Finite complex bilinear reconstruction with arbitrary joint weights.
Rowwise l1 budgets control separate mixed errors and the quadratic error,
without requiring symmetry, positivity or separation of the joint weight.

Independently developed using the finite-sum triangle inequality and
complex conjugation in Mathlib. No third-party proof source is adapted.
Prepared for hongwei-2026 with OpenAI gpt-6.1-sol, Warp/Oz. Apache-2.0.
These are absolute error bounds; they assert no cancellation of a main sum.
-/

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.RowwiseBilinearReconstruction

variable {ρ α β : Type*}

/-- Absolute mass of one finite row. -/
noncomputable def rowMass (I : Finset α) (f : α → ℂ) : ℝ := ∑ q ∈ I, ‖f q‖

theorem rowMass_nonneg (I : Finset α) (f : α → ℂ) : 0 ≤ rowMass I f :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem rowMass_add_le (I : Finset α) (f g : α → ℂ) :
    rowMass I (fun q => f q+g q) ≤ rowMass I f+rowMass I g := by
  exact (sum_le_sum fun q _ => norm_add_le (f q) (g q)).trans_eq sum_add_distrib

/-- The weight may depend jointly on the row and both labels. -/
noncomputable def correlate (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f : ρ → α → ℂ) (g : ρ → β → ℂ) : ℂ :=
  ∑ r ∈ S, ∑ q ∈ I, ∑ s ∈ J, w r q s*f r q*star (g r s)

theorem norm_correlate_le (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f : ρ → α → ℂ) (g : ρ → β → ℂ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ J, ‖w r q s‖ ≤ 1) :
    ‖correlate S I J w f g‖ ≤ ∑ r ∈ S, rowMass I (f r)*rowMass J (g r) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r hr
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ I, ∑ s ∈ J, ‖f r q‖*‖g r s‖ := by
      apply sum_le_sum
      intro q hq
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro s hs
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hw r hr q hq s hs) (norm_nonneg _)).trans_eq (one_mul _))
        (norm_nonneg _)
    _ = _ := by
      simp only [rowMass]
      rw [sum_mul]
      apply sum_congr rfl
      intro q _hq
      rw [mul_sum]

theorem norm_correlate_le_of_rows (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f : ρ → α → ℂ) (g : ρ → β → ℂ) (A B : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ J, ‖w r q s‖ ≤ 1)
    (hf : ∀ r ∈ S, rowMass I (f r) ≤ A r) (hg : ∀ r ∈ S, rowMass J (g r) ≤ B r) :
    ‖correlate S I J w f g‖ ≤ ∑ r ∈ S, A r*B r := by
  exact (norm_correlate_le S I J w f g hw).trans
    (sum_le_sum fun r hr => mul_le_mul (hf r hr) (hg r hr)
      (rowMass_nonneg _ _) ((rowMass_nonneg _ _).trans (hf r hr)))

/-- Exact expansion keeps both mixed terms and the error/error term. -/
theorem reconstruction_identity (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f u : ρ → α → ℂ) (g v : ρ → β → ℂ) :
    correlate S I J w (fun r q => f r q+u r q) (fun r s => g r s+v r s)-
      correlate S I J w f g =
        correlate S I J w u g+correlate S I J w f v+correlate S I J w u v := by
  simp only [correlate,star_add,mul_add,add_mul,sum_add_distrib]
  ring

/-- All row budgets may vary with the row. No uniform supremum is taken. -/
theorem reconstruction_error_le (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f u : ρ → α → ℂ) (g v : ρ → β → ℂ)
    (A B E F : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ J, ‖w r q s‖ ≤ 1)
    (hf : ∀ r ∈ S, rowMass I (f r) ≤ A r) (hg : ∀ r ∈ S, rowMass J (g r) ≤ B r)
    (hu : ∀ r ∈ S, rowMass I (u r) ≤ E r) (hv : ∀ r ∈ S, rowMass J (v r) ≤ F r) :
    ‖correlate S I J w (fun r q => f r q+u r q) (fun r s => g r s+v r s)-
      correlate S I J w f g‖ ≤ ∑ r ∈ S, (A r*F r+E r*B r+E r*F r) := by
  rw [reconstruction_identity]
  apply (norm_add_le (correlate S I J w u g+correlate S I J w f v)
    (correlate S I J w u v)).trans
  apply (add_le_add (norm_add_le (correlate S I J w u g)
    (correlate S I J w f v)) (le_refl ‖correlate S I J w u v‖)).trans
  have h₁ := norm_correlate_le_of_rows S I J w u g E B hw hu hg
  have h₂ := norm_correlate_le_of_rows S I J w f v A F hw hf hv
  have h₃ := norm_correlate_le_of_rows S I J w u v E F hw hu hv
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by
    simp only [sum_add_distrib]
    ring)

/-- A one-sided replacement, with its joint weight unchanged. -/
theorem mixed_reconstruction_error_le (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f : ρ → α → ℂ) (g h : ρ → β → ℂ) (A E : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ J, ‖w r q s‖ ≤ 1)
    (hf : ∀ r ∈ S, rowMass I (f r) ≤ A r)
    (he : ∀ r ∈ S, rowMass J (fun s => g r s-h r s) ≤ E r) :
    ‖correlate S I J w f g-correlate S I J w f h‖ ≤ ∑ r ∈ S, A r*E r := by
  have hi : correlate S I J w f g-correlate S I J w f h =
      correlate S I J w f (fun r s => g r s-h r s) := by
    simp only [correlate,star_sub,mul_sub,sum_sub_distrib]
  rw [hi]
  exact norm_correlate_le_of_rows S I J w f _ A E hw hf he

/-- The left-hand replacement needs no symmetry of the joint weight. -/
theorem mixed_reconstruction_error_left_le (S : Finset ρ) (I : Finset α) (J : Finset β)
    (w : ρ → α → β → ℂ) (f h : ρ → α → ℂ) (g : ρ → β → ℂ) (E B : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ J, ‖w r q s‖ ≤ 1)
    (he : ∀ r ∈ S, rowMass I (fun q => f r q-h r q) ≤ E r)
    (hg : ∀ r ∈ S, rowMass J (g r) ≤ B r) :
    ‖correlate S I J w f g-correlate S I J w h g‖ ≤ ∑ r ∈ S, E r*B r := by
  have hi : correlate S I J w f g-correlate S I J w h g =
      correlate S I J w (fun r q => f r q-h r q) g := by
    simp only [correlate,mul_sub,sub_mul,sum_sub_distrib]
  rw [hi]
  exact norm_correlate_le_of_rows S I J w _ g E B hw he hg

/-- Quadratic replacement for a possibly non-Hermitian joint weight. -/
theorem quadratic_reconstruction_error_le (S : Finset ρ) (I : Finset α)
    (w : ρ → α → α → ℂ) (f g : ρ → α → ℂ) (B E : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ I, ‖w r q s‖ ≤ 1)
    (hf : ∀ r ∈ S, rowMass I (f r) ≤ B r)
    (he : ∀ r ∈ S, rowMass I (fun q => g r q-f r q) ≤ E r) :
    ‖correlate S I I w g g-correlate S I I w f f‖ ≤
      ∑ r ∈ S, (2*B r*E r+(E r)^2) := by
  have hh := reconstruction_error_le S I I w f (fun r q => g r q-f r q)
    f (fun r q => g r q-f r q) B B E E hw hf hf he he
  simp only [add_sub_cancel] at hh
  exact hh.trans_eq (by apply sum_congr rfl; intro r _hr; ring)

/-- Replace one component of a quadratic model, preserving every mixed term. -/
theorem component_reconstruction_error_le (S : Finset ρ) (I : Finset α)
    (w : ρ → α → α → ℂ) (t h g : ρ → α → ℂ) (A B E : ρ → ℝ)
    (hw : ∀ r ∈ S, ∀ q ∈ I, ∀ s ∈ I, ‖w r q s‖ ≤ 1)
    (ht : ∀ r ∈ S, rowMass I (t r) ≤ A r) (hh : ∀ r ∈ S, rowMass I (h r) ≤ B r)
    (he : ∀ r ∈ S, rowMass I (fun q => g r q-h r q) ≤ E r) :
    ‖correlate S I I w (fun r q => t r q+g r q) (fun r q => t r q+g r q)-
      correlate S I I w (fun r q => t r q+h r q) (fun r q => t r q+h r q)‖ ≤
      ∑ r ∈ S, (2*(A r+B r)*E r+(E r)^2) := by
  apply quadratic_reconstruction_error_le S I w _ _ (fun r => A r+B r) E hw
  · intro r hr
    exact (rowMass_add_le I (t r) (h r)).trans (add_le_add (ht r hr) (hh r hr))
  · intro r hr
    simpa only [add_sub_add_left_eq_sub] using he r hr

end GoldbachCircleToolkit.RowwiseBilinearReconstruction
