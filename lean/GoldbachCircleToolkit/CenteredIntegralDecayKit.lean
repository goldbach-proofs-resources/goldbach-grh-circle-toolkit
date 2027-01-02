/-
Copyright (c) 2026 QianYitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QianYitai

Original Mathlib formalization with GPT-6 in Codex.
Main result is CenteredIntegral.inverse_square_bound.
-/
import Mathlib

/-!
# Inverse-square tails from centered interval estimates

Suppose the integral of g over [-d/H, d/H] is at most B*d for 1 ≤ d ≤ P.
The integrand f is bounded by A*g, with the stronger bound (A/d²)*g
outside each such interval. Then its integral for d = P is at most
A*B*(2 - 1/P). No differentiability of the cumulative integral is needed.

The proof subtracts the outer boundary term before summing the shells
in a geometric partition. The ratio of consecutive radii may approach 1.
-/
namespace GoldbachCircleToolkit.CenteredIntegral
open MeasureTheory Filter Topology
noncomputable section

/-- Integral over the interval centered at zero with radius t. -/
def band (f : ℝ → ℝ) (t : ℝ) := ∫ x in (-t)..t, f x

lemma pieces {f : ℝ → ℝ} (h : Continuous f) (t u : ℝ) :
    band f t = (∫ x in (-t)..(-u), f x) + band f u + ∫ x in u..t, f x := by
  unfold band
  rw [intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
        (h.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
        (h.intervalIntegrable _ _)]

lemma bound {f g : ℝ → ℝ} {t c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (ht : 0 ≤ t)
    (h : ∀ x, |x| ≤ t → f x ≤ c*g x) : band f t ≤ c * band g t := by
  unfold band
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _) (fun x hx => h x (abs_le.mpr hx))

/-- Compare just the two outer pieces, keeping the exact inner subtraction. -/
lemma extend {f g : ℝ → ℝ} {u t c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hu : 0 ≤ u) (ht : u ≤ t)
    (h : ∀ x, u ≤ |x| → |x| ≤ t → f x ≤ c*g x) :
    band f t ≤ band f u + c * (band g t - band g u) := by
  have h1 : (∫ x in (-t)..(-u), f x) ≤ c * ∫ x in (-t)..(-u), g x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    intro x hx
    obtain ⟨hx1,hx2⟩ := hx
    have he : |x| = -x := abs_of_nonpos (by linarith)
    exact h x (by linarith) (by linarith)
  have h2 : (∫ x in u..t, f x) ≤ c * ∫ x in u..t, g x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht
      (hf.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    intro x hx
    have he : |x| = x := abs_of_nonneg (hu.trans hx.1)
    exact h x (by rw [he]; exact hx.1) (by rw [he]; exact hx.2)
  rw [pieces hf t u, pieces hg t u]
  linarith only [h1,h2]

lemma geometric_step {A B t r F G F₀ G₀ : ℝ}
    (ha : 0 ≤ A) (hr : 1 ≤ r) (ht : 0 < t)
    (houter : F ≤ F₀ + A/(t/r)^2 * (G-G₀)) (hG : G ≤ B*t)
    (hprev : F₀ ≤ A/(t/r)^2 * G₀ + A*B*(r+1)*(1-1/(t/r))) :
    F ≤ A/t^2 * G + A*B*(r+1)*(1-1/t) := by
  have hr0 : 0 < r := by linarith
  have hc : 0 ≤ A/(t/r)^2 - A/t^2 := by
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left ha (by positivity)
    exact pow_le_pow_left₀ (by positivity) (div_le_self ht.le hr) 2
  have he : A/(t/r)^2 * G₀ + A*B*(r+1)*(1-1/(t/r)) + A/(t/r)^2 * (G-G₀) =
      A/t^2 * G + A*B*(r+1)*(1-1/t) + (A/(t/r)^2 - A/t^2)*(G-B*t) := by
    field_simp
    ring
  refine houter.trans ((add_le_add_left hprev _).trans ?_)
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hG))

lemma geometric_start {A B t r F G : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 1 ≤ t) (hu : t ≤ r)
    (hF : F ≤ A*G) (hG : G ≤ B*t) :
    F ≤ A/t^2 * G + A*B*(r+1)*(1-1/t) := by
  have ht0 : 0 < t := by linarith
  have hc : 0 ≤ A - A/t^2 := sub_nonneg.mpr (div_le_self ha (one_le_pow₀ ht))
  have hn : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
  have he : A*G = A/t^2 * G + A*B*(t+1)*(1-1/t) + (A-A/t^2)*(G-B*t) := by
    field_simp
    ring
  refine hF.trans ?_
  rw [he]
  refine le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hG))) ?_
  gcongr

/-- Geometric partition estimate, valid at arbitrary real upper radius. -/
lemma geometric {f g : ℝ → ℝ} {H P A B r : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 1 ≤ P) (hh : 0 < H)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 1 < r)
    (hs : ∀ d : ℝ, 1 ≤ d → d ≤ P → band g (d/H) ≤ B*d)
    (hmid : ∀ x, |x| ≤ P/H → f x ≤ A*g x)
    (hfar : ∀ d x : ℝ, 1 ≤ d → d ≤ P → d/H ≤ |x| → |x| ≤ P/H → f x ≤ A/d^2*g x) :
    band f (P/H) ≤ A*B*(1+r*(1-1/P)) := by
  have hr0 : 0 < r := by linarith
  have aux (k : ℕ) (d : ℝ) (h : 1 ≤ d) (hu : d ≤ P) (hk : d ≤ r^k) :
      band f (d/H) ≤ A/d^2 * band g (d/H) + A*B*(r+1)*(1-1/d) := by
    have hstart (v : ℝ) (hv : 1 ≤ v) (hvp : v ≤ P) (hvr : v ≤ r) :
        band f (v/H) ≤ A/v^2 * band g (v/H) + A*B*(r+1)*(1-1/v) :=
      geometric_start ha hb hv hvr
        (bound hf hg (by positivity : 0 ≤ v/H)
          (fun x hx => hmid x (hx.trans (div_le_div_of_nonneg_right hvp hh.le))))
        (hs v hv hvp)
    induction k generalizing d with
    | zero =>
      rw [pow_zero] at hk
      exact hstart d h hu (hk.trans hr.le)
    | succ k ih =>
      by_cases hd : d ≤ r
      · exact hstart d h hu hd
      have hd0 : 0 < d := by linarith
      have h1 : 1 ≤ d/r := (one_le_div hr0).mpr (le_of_not_ge hd)
      have ht : d/r ≤ d := div_le_self hd0.le hr.le
      have h₁ := ih (d/r) h1 (ht.trans hu) (by rw [div_le_iff₀ hr0]; rwa [pow_succ] at hk)
      have h₂ := extend hf hg (by positivity : 0 ≤ d/r/H)
        (div_le_div_of_nonneg_right ht hh.le)
        (fun x hx hx' => hfar _ x h1 (ht.trans hu) hx
          (hx'.trans (div_le_div_of_nonneg_right hu hh.le)))
      exact geometric_step ha hr.le hd0 h₂ (hs d h hu) h₁
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt P hr
  have hp0 : 0 < P := by linarith
  have hlast := mul_le_mul_of_nonneg_left (hs P hp le_rfl) (by positivity : 0 ≤ A/P^2)
  refine (aux k P hp le_rfl hk.le).trans ((add_le_add_left hlast _).trans_eq ?_)
  field_simp
  ring

/-- Sharp uniform bound. Let the geometric ratio tend to one from above. -/
theorem inverse_square_bound {f g : ℝ → ℝ} {H P A B : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 1 ≤ P) (hh : 0 < H)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ d : ℝ, 1 ≤ d → d ≤ P → band g (d/H) ≤ B*d)
    (hmid : ∀ x, |x| ≤ P/H → f x ≤ A*g x)
    (hfar : ∀ d x : ℝ, 1 ≤ d → d ≤ P → d/H ≤ |x| → |x| ≤ P/H → f x ≤ A/d^2*g x) :
    band f (P/H) ≤ A*B*(2-1/P) := by
  let b (r : ℝ) := A*B*(1+r*(1-1/P))
  have hcont : Continuous b := by unfold b; fun_prop
  have hle : ∀ᶠ r : ℝ in 𝓝[>] 1, band f (P/H) ≤ b r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact geometric hf hg hp hh ha hb (show 1 < r from hr) hs hmid hfar
  refine le_trans (ge_of_tendsto (hcont.continuousWithinAt (x := 1) (s := Set.Ioi 1)) hle) ?_
  unfold b
  exact le_of_eq (by ring)

end
end GoldbachCircleToolkit.CenteredIntegral
