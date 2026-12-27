/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Reflection and integration by parts for bilinear pairings.
Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
Uses only Mathlib's telescoping, differentiation and interval integral APIs.
-/
import Mathlib

/-!
# Moving a difference or a derivative across a reflection

The identities keep the boundary values and the order of the two arguments.
The finite version uses the right endpoints on both grids. This choice makes
the discrete formula exact for every grid length, including zero.

* `sum_reflected_sub` works with a biadditive map on additive groups.
* `integral_reflected_deriv` works with a continuous bilinear map.
* The multiplication versions also apply to noncommutative rings.
-/

namespace GoldbachCircleToolkit.ReflectedParts

open Finset MeasureTheory

section Discrete

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

/-- Summation by parts on a reflected grid. The difference on the right
is taken at index `i`, paired with the left function at `n - i`. -/
theorem sum_reflected_sub (B : E →+ F →+ G) (f : ℕ → E) (g : ℕ → F) (n : ℕ) :
    (∑ i ∈ range n, B (f (i + 1) - f i) (g (n - i))) =
      B (f n) (g 0) - B (f 0) (g n) +
        ∑ i ∈ range n, B (f (n - i)) (g (i + 1) - g i) := by
  let v (i : ℕ) := B (f i) (g (n - i))
  rw [← sub_eq_iff_eq_add, ← sum_range_reflect
    (fun i => B (f (n - i)) (g (i + 1) - g i)), ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range n, (v (i + 1) - v i) := by
      refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      rw [show n - (n - 1 - i) = i + 1 by omega,
        show n - 1 - i + 1 = n - i by omega,
        show n - 1 - i = n - (i + 1) by omega]
      simp only [v, map_sub, AddMonoidHom.sub_apply]
      abel
    _ = _ := by rw [sum_range_sub]; simp [v]

/-- Product form of `sum_reflected_sub`. No commutativity is used. -/
theorem sum_reflected_sub_mul {A : Type*} [NonUnitalNonAssocRing A]
    (f g : ℕ → A) (n : ℕ) :
    (∑ i ∈ range n, (f (i + 1) - f i) * g (n - i)) =
      f n * g 0 - f 0 * g n + ∑ i ∈ range n, f (n - i) * (g (i + 1) - g i) :=
  sum_reflected_sub AddMonoidHom.mul f g n

end Discrete

section Continuous

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Bilinear integration by parts with reflection about the midpoint of
`[a,b]`. Derivatives are required only in the interior. Integrability is
assumed directly on the two products, so endpoint singularities are allowed. -/
theorem integral_reflected_deriv (B : E →L[ℝ] F →L[ℝ] G)
    {a b : ℝ} (hab : a ≤ b) {f p : ℝ → E} {g q : ℝ → F}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (df : ∀ x ∈ Set.Ioo a b, HasDerivAt f (p x) x)
    (dg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (q x) x)
    (hp : IntervalIntegrable (fun x => B (p x) (g (a + b - x))) volume a b)
    (hq : IntervalIntegrable (fun x => B (f (a + b - x)) (q x)) volume a b) :
    (∫ x in a..b, B (p x) (g (a + b - x))) =
      B (f b) (g a) - B (f a) (g b) + ∫ x in a..b, B (f (a + b - x)) (q x) := by
  let v (x : ℝ) := g (a + b - x)
  let w (x : ℝ) := B (f x) (q (a + b - x))
  have hv : ContinuousOn v (Set.Icc a b) := by
    refine hg.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    rcases hx with ⟨h₁, h₂⟩
    change a ≤ a + b - x ∧ a + b - x ≤ b
    constructor <;> linarith
  have dv : ∀ x ∈ Set.Ioo a b, HasDerivAt v (-q (a + b - x)) x := by
    intro x hx
    rcases hx with ⟨h₁, h₂⟩
    have hd := dg (a + b - x) (by constructor <;> linarith)
    simpa only [Function.comp_def, neg_smul, one_smul] using
      hd.scomp x ((hasDerivAt_id' x).const_sub (a + b))
  have hw : IntervalIntegrable w volume a b := by
    simpa only [add_sub_cancel_right, add_sub_cancel_left, sub_sub_cancel, w]
      using (hq.comp_sub_left (a + b)).symm
  have hc : ContinuousOn (fun x => B (f x) (v x)) (Set.Icc a b) :=
    (B.continuous.comp_continuousOn hf).clm_apply hv
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (f' := fun x => B (p x) (v x) - w x) (fun x hx => by
      have hd := ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
        (fun _ => df x hx) (fun _ => dv x hx)
      simpa only [w, map_neg, sub_eq_add_neg, add_comm] using hd) (hp.sub hw)
  have hr := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun x => B (f (a + b - x)) (q x)) (a + b)
  simp only [add_sub_cancel_right, add_sub_cancel_left, sub_sub_cancel] at hr
  rw [← sub_eq_iff_eq_add, ← hr]
  rw [intervalIntegral.integral_sub hp hw] at ht
  simpa only [v, w, add_sub_cancel_right, add_sub_cancel_left] using ht

/-- Multiplication in a Banach algebra. Integrability of each derivative
is sufficient, with no endpoint derivative conditions. -/
theorem integral_reflected_deriv_mul {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {a b : ℝ} (hab : a ≤ b) {f g p q : ℝ → A}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (df : ∀ x ∈ Set.Ioo a b, HasDerivAt f (p x) x)
    (dg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (q x) x)
    (hp : IntervalIntegrable p volume a b) (hq : IntervalIntegrable q volume a b) :
    (∫ x in a..b, p x * g (a + b - x)) =
      f b * g a - f a * g b + ∫ x in a..b, f (a + b - x) * q x := by
  have hr (u : ℝ → A) (hu : ContinuousOn u (Set.Icc a b)) :
      ContinuousOn (fun x => u (a + b - x)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine hu.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    rcases hx with ⟨h₁, h₂⟩
    change a ≤ a + b - x ∧ a + b - x ≤ b
    constructor <;> linarith
  exact integral_reflected_deriv (ContinuousLinearMap.mul ℝ A) hab hf hg df dg
    (hp.mul_continuousOn (hr g hg)) (hq.continuousOn_mul (hr f hf))

end Continuous

end GoldbachCircleToolkit.ReflectedParts
