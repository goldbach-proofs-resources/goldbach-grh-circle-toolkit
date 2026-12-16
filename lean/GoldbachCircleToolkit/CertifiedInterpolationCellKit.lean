/-
Certified interpolation cells: finite-grid sample enclosures, Bernstein control values and
Lagrange remainder estimates for continuous interpolation phases.

Adapted from the in-repository research handoff
`research_handoff/chebyshev-certificates/lean/GridInterpolation.lean` (lines 16-200) and
`research_handoff/chebyshev-certificates/lean/BandInterpolation.lean` (lines 15-153)
(project contributors, Apache-2.0 as part of this repository): the five public definitions
(`controlLeft`, `controlRight`, `interp4`, `weight`, `interpolatePhase`), the six public
theorems, and the eight private helpers are ported with namespace, import and documentation
changes only.  The excluded
application layer at `BandInterpolation.lean:155-233` (`centeredNodes`, `centered_phase_error`,
`frequency_phase_error`, `time_phase_error`) is not part of this module.  Full attribution is
in `docs/attribution.d/CertifiedInterpolationCellKit.md`.

The phase `GoldbachCircleToolkit.PhasePerturbation.phase x = exp(i x)` is imported from
`GoldbachCircleToolkit.PhasePerturbationBudgetKit` and is not redefined here.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib
import GoldbachCircleToolkit.PhasePerturbationBudgetKit

open scoped BigOperators
open Finset Polynomial Set

namespace GoldbachCircleToolkit.CertifiedInterpolation

noncomputable section

/-- Left Bernstein control value of the four samples `a = f(-1)`, `b = f(0)`,
`c = f(1)`, `d = f(2)`. -/
def controlLeft (a b c d : ℝ) : ℝ := (-2 * a + 15 * b + 6 * c - d) / 18

/-- Right Bernstein control value of the four samples `a = f(-1)`, `b = f(0)`,
`c = f(1)`, `d = f(2)`. -/
def controlRight (a b c d : ℝ) : ℝ := (-a + 6 * b + 15 * c - 2 * d) / 18

/-- The cubic Lagrange interpolant through `(-1, a)`, `(0, b)`, `(1, c)`, `(2, d)`. -/
def interp4 (a b c d t : ℝ) : ℝ :=
  -(t * (t - 1) * (t - 2)) / 6 * a
  + (t + 1) * (t - 1) * (t - 2) / 2 * b
  - (t + 1) * t * (t - 2) / 2 * c
  + (t + 1) * t * (t - 1) / 6 * d

/-- A cell upper bound from the two sample values and the two Bernstein control values. -/
theorem interpolant_bound {a b c d t M : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hb : b ≤ M) (hc : c ≤ M)
    (hl : controlLeft a b c d ≤ M) (hr : controlRight a b c d ≤ M) :
    interp4 a b c d t ≤ M := by
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have h₁ : 0 ≤ (1 - t) ^ 3 := pow_nonneg ht _
  have h₂ : 0 ≤ 3 * t * (1 - t) ^ 2 := by positivity
  have h₃ : 0 ≤ 3 * t ^ 2 * (1 - t) := by positivity
  have h₄ : 0 ≤ t ^ 3 := pow_nonneg ht₀ _
  calc
    interp4 a b c d t =
        (1 - t) ^ 3 * b
        + (3 * t * (1 - t) ^ 2) * controlLeft a b c d
        + (3 * t ^ 2 * (1 - t)) * controlRight a b c d
        + t ^ 3 * c := by
          unfold interp4 controlLeft controlRight
          ring
    _ ≤ (1 - t) ^ 3 * M
        + (3 * t * (1 - t) ^ 2) * M
        + (3 * t ^ 2 * (1 - t)) * M
        + t ^ 3 * M := by
          gcongr
    _ = M := by ring

private theorem fourth_polynomial (a b c d e x : ℝ) :
    iteratedDeriv 4 (fun v : ℝ => a + b * v + c * v ^ 2 + d * v ^ 3 + e * v ^ 4) x =
      24 * e := by
  have heq : (fun v : ℝ => a + b * v + c * v ^ 2 + d * v ^ 3 + e * v ^ 4) =
      fun v : ℝ => a + b * v ^ 1 + c * v ^ 2 + d * v ^ 3 + e * v ^ 4 := by
    funext v
    rw [pow_one]
  rw [heq]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  have hlin : iteratedDeriv 4 (fun v : ℝ => b * v) x = 0 := by
    change iteratedDeriv 4 (b * id ·) x = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_id]
    norm_num
  simp [hlin, iteratedDeriv_const, iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_comm]

private theorem root_between {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (ha : g a = 0) (hb : g b = 0) : ∃ z, a < z ∧ z < b ∧ deriv g z = 0 := by
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_zero hab hg.continuousOn (ha.trans hb.symm)
  exact ⟨z, hz.1, hz.2, he⟩

private theorem fourth_root {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b t c d : ℝ} (hab : a < b) (hbt : b < t) (htc : t < c) (hcd : c < d)
    (ha : f a = 0) (hb : f b = 0) (ht : f t = 0) (hc : f c = 0) (hd : f d = 0) :
    ∃ z, a < z ∧ z < d ∧ iteratedDeriv 4 f z = 0 := by
  have h1 : Continuous (iteratedDeriv 1 f) := hf.continuous_iteratedDeriv 1 (by decide)
  have h2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by decide)
  have h3 : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 (by decide)
  obtain ⟨a₁,haL,haR,ha₁⟩ := root_between hf.continuous hab ha hb
  obtain ⟨b₁,hbL,hbR,hb₁⟩ := root_between hf.continuous hbt hb ht
  obtain ⟨c₁,hcL,hcR,hc₁⟩ := root_between hf.continuous htc ht hc
  obtain ⟨d₁,hdL,hdR,hd₁⟩ := root_between hf.continuous hcd hc hd
  rw [← iteratedDeriv_one] at ha₁ hb₁ hc₁ hd₁
  obtain ⟨a₂,ha₂L,ha₂R,ha₂⟩ := root_between h1 (haR.trans hbL) ha₁ hb₁
  obtain ⟨b₂,hb₂L,hb₂R,hb₂⟩ := root_between h1 (hbR.trans hcL) hb₁ hc₁
  obtain ⟨c₂,hc₂L,hc₂R,hc₂⟩ := root_between h1 (hcR.trans hdL) hc₁ hd₁
  rw [← iteratedDeriv_succ] at ha₂ hb₂ hc₂
  obtain ⟨a₃,ha₃L,ha₃R,ha₃⟩ := root_between h2 (ha₂R.trans hb₂L) ha₂ hb₂
  obtain ⟨b₃,hb₃L,hb₃R,hb₃⟩ := root_between h2 (hb₂R.trans hc₂L) hb₂ hc₂
  rw [← iteratedDeriv_succ] at ha₃ hb₃
  obtain ⟨z,hzL,hzR,hz⟩ := root_between h3 (ha₃R.trans hb₃L) ha₃ hb₃
  refine ⟨z, haL.trans (ha₂L.trans (ha₃L.trans hzL)),
    hzR.trans (hb₃R.trans (hc₂R.trans hdR)), ?_⟩
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ]
  exact hz

/-- The four-point interpolation error on a unit cell, with a fourth-derivative bound. -/
theorem interpolant_error {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t K : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hK : ∀ z ∈ Set.Icc (-1 : ℝ) 2, |iteratedDeriv 4 f z| ≤ K) :
    |f t - interp4 (f (-1)) (f 0) (f 1) (f 2) t| ≤ (3 / 128 : ℝ) * K := by
  have hKn : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by norm_num))
  rcases ht₀.eq_or_lt with h | h₀
  · subst t
    rw [show f 0 - interp4 (f (-1)) (f 0) (f 1) (f 2) 0 = 0 by
      norm_num [interp4], abs_zero]
    positivity
  rcases ht₁.eq_or_lt with h | h₁
  · subst t
    rw [show f 1 - interp4 (f (-1)) (f 0) (f 1) (f 2) 1 = 0 by
      norm_num [interp4], abs_zero]
    positivity
  let P : ℝ → ℝ := interp4 (f (-1)) (f 0) (f 1) (f 2)
  let W := fun z : ℝ => (z + 1) * z * (z - 1) * (z - 2)
  have hW : W t ≠ 0 := by
    dsimp [W]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt h₀))
        (ne_of_lt (by linarith))) (ne_of_lt (by linarith))
  let R := (f t - P t) / W t
  let Q := fun z => P z + R * W z
  let g := fun z => f z - Q z
  have hQ : ContDiff ℝ 4 Q := by
    unfold Q P W interp4
    fun_prop
  have hg : ContDiff ℝ 4 g := hf.sub hQ
  have hRt : R * W t = f t - P t := div_mul_cancel₀ _ hW
  have hG0 : g (-1) = 0 := by norm_num [g, Q, P, W, interp4]
  have hG1 : g 0 = 0 := by norm_num [g, Q, P, W, interp4]
  have hGt : g t = 0 := by simp [g, Q, hRt]
  have hG2 : g 1 = 0 := by norm_num [g, Q, P, W, interp4]
  have hG3 : g 2 = 0 := by norm_num [g, Q, P, W, interp4]
  obtain ⟨z,hzL,hzR,hz⟩ := fourth_root hg (by norm_num) h₀ h₁ (by norm_num)
    hG0 hG1 hGt hG2 hG3
  have hp4 : iteratedDeriv 4 Q z = 24 * R := by
    let a := f (-1)
    let b := f 0
    let c := f 1
    let d := f 2
    have hQeq : Q = fun v : ℝ => b + (-a / 3 - b / 2 + c - d / 6 + 2 * R) * v +
      (a / 2 - b + c / 2 - R) * v ^ 2 + (-a / 6 + b / 2 - c / 2 + d / 6 - 2 * R) * v ^ 3 +
      R * v ^ 4 := by
      funext v
      unfold Q P W interp4 a b c d
      ring
    rw [hQeq]
    exact fourth_polynomial _ _ _ _ _ _
  unfold g at hz
  rw [iteratedDeriv_fun_sub hf.contDiffAt hQ.contDiffAt, hp4] at hz
  have hm := hK z ⟨hzL.le,hzR.le⟩
  rw [show iteratedDeriv 4 f z = 24 * R by linarith only [hz], abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (24 : ℝ))] at hm
  have hRn : |R| ≤ K / 24 := by linarith
  have hWax : |W t| = (t * (1-t)) * (2 + t * (1-t)) := by
    unfold W
    have hn : (t + 1) * t * (t - 1) * (t - 2) ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
    rw [abs_of_nonneg hn]
    ring
  have htprod : t * (1-t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have htprod0 : 0 ≤ t * (1-t) := by positivity
  have hWn : |W t| ≤ 9 / 16 := by
    rw [hWax]
    exact (mul_le_mul htprod (show 2 + t * (1-t) ≤ 9 / 4 by linarith)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  change |f t - P t| ≤ _
  rw [← hRt, abs_mul]
  calc
    |R| * |W t| ≤ (K / 24) * (9 / 16) :=
      mul_le_mul hRn hWn (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Upper enclosure on the entire cell from approximate samples and Bernstein controls.
Use `f (t₀ + h * z)` for a cell of width `h`, with the fourth derivative bound scaled by `h^4`. -/
theorem upper_on_cell {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b c d ε K M t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : |f (-1) - a| ≤ ε) (hb : |f 0 - b| ≤ ε)
    (hc : |f 1 - c| ≤ ε) (hd : |f 2 - d| ≤ ε)
    (hbM : b ≤ M) (hcM : c ≤ M)
    (hlM : controlLeft a b c d ≤ M) (hrM : controlRight a b c d ≤ M)
    (hK : ∀ z ∈ Set.Icc (-1 : ℝ) 2, |iteratedDeriv 4 f z| ≤ K) :
    f t ≤ M + (4 / 3 : ℝ) * ε + (3 / 128 : ℝ) * K := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  obtain ⟨haL, haU⟩ := abs_le.mp ha
  obtain ⟨hbL, hbU⟩ := abs_le.mp hb
  obtain ⟨hcL, hcU⟩ := abs_le.mp hc
  obtain ⟨hdL, hdU⟩ := abs_le.mp hd
  have hl : controlLeft (f (-1)) (f 0) (f 1) (f 2) ≤ M + 4/3*ε := by
    unfold controlLeft at hlM ⊢
    linarith only [hlM, haL, hbU, hcU, hdL]
  have hr : controlRight (f (-1)) (f 0) (f 1) (f 2) ≤ M + 4/3*ε := by
    unfold controlRight at hrM ⊢
    linarith only [hrM, haL, hbU, hcU, hdL]
  have h := interpolant_bound ht₀ ht₁
    (by linarith only [hbM, hbU, hε]) (by linarith only [hcM, hcU, hε]) hl hr
  linarith only [h, (abs_le.mp (interpolant_error hf ht₀ ht₁ hK)).2]

private theorem iteratedRolle (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (xs : Fin (n + 1) → ℝ) (hs : StrictMono xs) (hz : ∀ i, f (xs i) = 0) :
    ∃ y, iteratedDeriv n f y = 0 := by
  induction n generalizing f with
  | zero => exact ⟨xs 0, by simpa using hz 0⟩
  | succ n ih =>
    have hmid (i : Fin (n + 1)) : ∃ y ∈ Ioo (xs i.castSucc) (xs i.succ), deriv f y = 0 := by
      exact exists_deriv_eq_zero (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
        hf.continuous.continuousOn
        ((hz _).trans (hz _).symm)
    choose ys hys h0 using hmid
    have hmono : StrictMono ys := by
      intro i j hij
      have h : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      exact (hys i).2.trans ((hs.monotone h).trans_lt (hys j).1)
    rw [iteratedDeriv_succ']
    exact ih hf.deriv' ys hmono h0

private theorem contDiff_eval (p : ℝ[X]) (n : ℕ) : ContDiff ℝ n (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [eval_add] using hf.add hg
  | monomial m a =>
    simpa only [eval_monomial, id_eq] using
      (contDiff_const.mul (contDiff_id.pow m) : ContDiff ℝ n (fun x : ℝ => a * x^m))

private theorem iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => p.eval y) x = (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun y => p.eval y) = fun y => p.derivative.eval y from
      _root_.funext (fun _ => p.deriv), ih, Function.iterate_succ_apply]

/-- Lagrange's remainder bound at a real point, expressed as a nodal product. -/
theorem real_interpolation_error (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ s.card f)
    {B : ℝ} (hB : ∀ y, |iteratedDeriv s.card f y| ≤ B) (x : ℝ) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      B / (s.card.factorial : ℝ) * ∏ y ∈ s, |x - y| := by
  classical
  let p := Lagrange.interpolate s id f
  let q := Lagrange.nodal s (id : ℝ → ℝ)
  have hfit (y : ℝ) (hy : y ∈ s) : p.eval y = f y :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) hy
  have hq (y : ℝ) : q.eval y = ∏ z ∈ s, (y - z) := Lagrange.eval_nodal
  by_cases hx : x ∈ s
  · have hprod : ∏ y ∈ s, |x-y| = 0 :=
      Finset.prod_eq_zero hx (by simp)
    rw [← show p = Lagrange.interpolate s id f from rfl, hfit _ hx, sub_self, abs_zero,
      hprod, mul_zero]
  have hq0 : q.eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro y hy h
    exact hx (h ▸ hy)
  let c := (f x - p.eval x) / q.eval x
  let g (y : ℝ) := f y - p.eval y - c * q.eval y
  have hg : ContDiff ℝ s.card g :=
    (hf.sub (contDiff_eval p _)).sub (contDiff_const.mul (contDiff_eval q _))
  have hzeros (y : ℝ) (hy : y ∈ insert x s) : g y = 0 := by
    rcases mem_insert.mp hy with hy | hy
    · subst y
      dsimp [g, c]
      rw [div_mul_cancel₀ _ hq0, sub_self]
    · have hqy : q.eval y = 0 := Lagrange.eval_nodal_at_node hy
      simp [g, hfit y hy, hqy]
  have hcard : (insert x s).card = s.card + 1 := card_insert_of_notMem hx
  let order := (insert x s).orderEmbOfFin hcard
  obtain ⟨z, hz⟩ := iteratedRolle _ hg order order.strictMono
    (fun i => hzeros _ (Finset.orderEmbOfFin_mem (insert x s) hcard i))
  have hd : p.degree < s.card := Lagrange.degree_interpolate_lt _ (fun _ _ _ _ h => h)
  have hnd : derivative^[s.card] q = (s.card.factorial : ℝ[X]) := by
    unfold q
    rw [Lagrange.nodal_eq]
    simp only [id_eq]
    rw [iterate_derivative_prod_X_sub_C le_rfl]
    simp
  have hpEval := contDiff_eval p s.card
  have hqEval := contDiff_eval q s.card
  change iteratedDeriv s.card (fun y => (f y - p.eval y) - c * q.eval y) z = 0 at hz
  rw [iteratedDeriv_fun_sub (hf.sub hpEval).contDiffAt
    (contDiff_const.mul hqEval).contDiffAt,
    iteratedDeriv_fun_sub hf.contDiffAt hpEval.contDiffAt,
    iteratedDeriv_const_mul c hqEval.contDiffAt,
    iteratedDeriv_eval, iteratedDeriv_eval, iterate_derivative_eq_zero_of_degree_lt hd,
    eval_zero, hnd, eval_natCast, sub_zero, sub_eq_zero] at hz
  have hfac : (0 : ℝ) < s.card.factorial := by exact_mod_cast Nat.factorial_pos s.card
  have hc : |c| ≤ B / (s.card.factorial : ℝ) := by
    apply (le_div_iff₀ hfac).2
    have h := hB z
    rwa [hz, abs_mul, abs_of_pos hfac] at h
  have hxval : f x - p.eval x = c * q.eval x := (div_mul_cancel₀ _ hq0).symm
  change |f x-p.eval x| ≤ _
  rw [hxval, abs_mul, hq, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Real Lagrange weights used for both coordinates of the complex samples. -/
def weight (s : Finset ℝ) (y x : ℝ) : ℝ := (Lagrange.basis s id y).eval x

/-- The Lagrange weight as an explicit nodal product. -/
theorem weight_eq_product (s : Finset ℝ) (y x : ℝ) :
    weight s y x = ∏ z ∈ s.erase y, (x-z)/(y-z) := by
  classical
  simp [weight, Lagrange.basis, Lagrange.basisDivisor, eval_prod, div_eq_mul_inv, mul_comm]

/-- Complex Lagrange interpolation of the phase `exp(i a y)` at the nodes `y ∈ s`. -/
noncomputable def interpolatePhase (s : Finset ℝ) (a x : ℝ) : ℂ :=
  ∑ y ∈ s, (weight s y x : ℂ) *
    GoldbachCircleToolkit.PhasePerturbation.phase (a*y)

private theorem cos_deriv_bound (n : ℕ) (a y : ℝ) :
    |iteratedDeriv n (fun u : ℝ => Real.cos (a*u)) y| ≤ |a|^n := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_cos a, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one n _)

private theorem sin_deriv_bound (n : ℕ) (a y : ℝ) :
    |iteratedDeriv n (fun u : ℝ => Real.sin (a*u)) y| ≤ |a|^n := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin a, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_sin_le_one n _)

/-- Lagrange interpolation of the phase has error bounded by the nodal product, with
complex coordinates controlled by the cosine and sine derivative bounds. -/
theorem phase_interpolation_error (s : Finset ℝ) (a x : ℝ) :
    ‖GoldbachCircleToolkit.PhasePerturbation.phase (a*x) - interpolatePhase s a x‖ ≤
      2 * (|a|^s.card / (s.card.factorial : ℝ)) * ∏ y ∈ s, |x-y| := by
  have hre (y : ℝ) : (GoldbachCircleToolkit.PhasePerturbation.phase y).re = Real.cos y := by
    simpa [GoldbachCircleToolkit.PhasePerturbation.phase, mul_comm]
      using Complex.exp_ofReal_mul_I_re y
  have him (y : ℝ) : (GoldbachCircleToolkit.PhasePerturbation.phase y).im = Real.sin y := by
    simpa [GoldbachCircleToolkit.PhasePerturbation.phase, mul_comm]
      using Complex.exp_ofReal_mul_I_im y
  have hRe : (interpolatePhase s a x).re =
      (Lagrange.interpolate s id (fun y => Real.cos (a*y))).eval x := by
    simp [interpolatePhase, Complex.re_sum, Complex.mul_re, hre, Lagrange.interpolate_apply,
      eval_finsetSum, weight, mul_comm]
  have hIm : (interpolatePhase s a x).im =
      (Lagrange.interpolate s id (fun y => Real.sin (a*y))).eval x := by
    simp [interpolatePhase, Complex.im_sum, Complex.mul_im, him, Lagrange.interpolate_apply,
      eval_finsetSum, weight, mul_comm]
  have h1 := real_interpolation_error s (by fun_prop :
    ContDiff ℝ s.card (fun y : ℝ => Real.cos (a*y))) (cos_deriv_bound _ a) x
  have h2 := real_interpolation_error s (by fun_prop :
    ContDiff ℝ s.card (fun y : ℝ => Real.sin (a*y))) (sin_deriv_bound _ a) x
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hre, him, hRe, hIm]
  linarith only [h1, h2]

end

end GoldbachCircleToolkit.CertifiedInterpolation
