/-
Logarithmic asymptotic inversion on an arbitrary filter.
The main theorem tendsto_log_inversion recovers the small solution of a log(1/a) ~ C d.

Adapted from TF022E.log_scale_limit by TBBnozomi, goldbach-proofs PR #10198,
commit 0ff01d8b93712b72a3c284d9d4fcbcf30c288cac, Tf022Part05.lean, lines 622–656.
The original file carries no separate copyright notice. This adaptation generalizes
the index and sign hypotheses and exposes the intermediate limit of the logarithms.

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

open Filter
open scoped Topology

namespace GoldbachCircleToolkit.LogAsymptoticInversionKit

variable {α : Type*} {l : Filter α} {a d : α → ℝ} {C : ℝ}

/-- Write L = log (1/a) and X = a L / d. In the identity
log d = -L + log L - log X, the last two terms are negligible relative to L.
For signed arguments, Real.log is the logarithm of the absolute value. -/
theorem tendsto_log_div_log_inv (hc : C ≠ 0)
    (hL : Tendsto (fun i => Real.log (1 / a i)) l atTop)
    (hX : Tendsto (fun i => a i * Real.log (1 / a i) / d i) l (𝓝 C)) :
    Tendsto (fun i => Real.log (d i) / Real.log (1 / a i)) l (𝓝 (-1)) := by
  let L i := Real.log (1 / a i)
  let X i := a i * L i / d i
  have hlogL : Tendsto (fun i => Real.log (L i) / L i) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hlogX : Tendsto (fun i => Real.log (X i) / L i) l (𝓝 0) :=
    (hX.log hc).div_atTop hL
  have h := (hlogL.sub hlogX).sub_const 1
  rw [sub_zero, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [hX.eventually_ne hc] with i hi
  obtain ⟨hmul, hd⟩ := div_ne_zero_iff.mp hi
  obtain ⟨ha, hLi⟩ := mul_ne_zero_iff.mp hmul
  have hlog : Real.log (a i) = -L i := by simp [L, one_div]
  change Real.log (L i) / L i - Real.log (a i * L i / d i) / L i - 1 =
    Real.log (d i) / L i
  rw [Real.log_div hmul hd, Real.log_mul ha hLi, hlog]
  change L i ≠ 0 at hLi
  field_simp
  ring

/-- Invert the asymptotic relation a log(1/a) ~ C d on the branch a → 0.
The nonzero limit already forces a and d to be eventually nonzero.
No monotonicity, sign condition, or separate limit for d is required. -/
theorem tendsto_log_inversion (hc : C ≠ 0) (ha : Tendsto a l (𝓝 0))
    (hX : Tendsto (fun i => a i * Real.log (1 / a i) / d i) l (𝓝 C)) :
    Tendsto (fun i => a i / (C * d i / |Real.log (d i)|)) l (𝓝 1) := by
  have ha' : Tendsto a l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha, ?_⟩
    filter_upwards [hX.eventually_ne hc] with i hi
    exact (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hi).1).1
  have hL : Tendsto (fun i => Real.log (1 / a i)) l atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp ha')
  have h := (hX.div_const C).mul (tendsto_log_div_log_inv hc hL hX).abs
  rw [div_self hc, abs_neg, abs_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  rw [abs_div, abs_of_pos hi, div_div_eq_mul_div (a i) (C * d i)]
  field_simp

end GoldbachCircleToolkit.LogAsymptoticInversionKit
