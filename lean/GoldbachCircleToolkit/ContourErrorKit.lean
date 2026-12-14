import Mathlib

/-!
# Closing a contour argument along a filter

Two abstract shapes that close a contour-integration argument.  Along a filter `l`, each rectangle
identity reads `R i = L i + scale • (main - Z i) + H i`, where `L` and `Z` are only bounded and
`H` tends to zero; one concludes a bound on the main term.

* `scaled_contour_error_le`: in any real normed space, if `R` tends to `fullRight` along `l`, then
  `‖(1 / scale) • fullRight - main‖ ≤ (1 / scale) * Lbound + Zbound`.
* `vertical_contour_error_le`: the right vertical integral `∫ t in lower i..upper i, f t` of a
  Bochner integrable `f : ℝ → E` whose endpoint heights diverge, with scale `2 * Real.pi`.
* `contour_error_le`: the unit-scale case of the first shape (new).

The two main statements and their proofs are adapted from the repository
CGAndGameEngineLearner/goldbach-proofs (Apache-2.0, commit 1e0dc60e): the namespace `Goldbach` of
`lean/Conjectures/Goldbach/GrhProgressionError.lean` (lines 3326-3365), which carries no notice of
its own, and the identical copy in
`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean` (lines 1268-1307),
whose `ArcResidues` section header says, verbatim: Portions of GrhProgressionError by subfish-zhou,
commit bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results and the GRH definition
come from DeepThreeQuartersExceptionalZeroCriterion, avoiding duplicate declarations when this is
combined with LinnikTripleCenteredEnergy. The unit-scale corollary is new.  See
`docs/attribution.d/ContourErrorKit.md`.
-/

open Filter MeasureTheory
open scoped Topology

namespace GoldbachCircleToolkit.ContourError

/-- Pass from an eventual family of finite contour identities to a bound on
the normalized right-hand limit. The left integrals and the finite residue
sums need only be bounded. -/
theorem scaled_contour_error_le {ι E : Type*} {l : Filter ι} [NeBot l]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R L Z H : ι → E} {fullRight main : E} {scale Lbound Zbound : ℝ}
    (hscale : 0 < scale) (hR : Tendsto R l (𝓝 fullRight)) (hH : Tendsto H l (𝓝 0))
    (hrect : ∀ᶠ i in l, R i = L i + scale • (main - Z i) + H i)
    (hL : ∀ᶠ i in l, ‖L i‖ ≤ Lbound) (hZ : ∀ᶠ i in l, ‖Z i‖ ≤ Zbound) :
    ‖(1 / scale) • fullRight - main‖ ≤ (1 / scale) * Lbound + Zbound := by
  have hfactor : 0 ≤ 1 / scale := one_div_nonneg.mpr hscale.le
  have hlim : Tendsto (fun i => ‖(1 / scale) • (R i - H i) - main‖) l
      (𝓝 ‖(1 / scale) • fullRight - main‖) := by
    simpa only [sub_zero] using (((hR.sub hH).const_smul (1 / scale)).sub_const main).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [hrect, hL, hZ] with i hi hLi hZi
  have herror : (1 / scale) • (R i - H i) - main = (1 / scale) • L i - Z i := by
    rw [hi, add_sub_cancel_right, smul_add, smul_smul, one_div_mul_cancel hscale.ne', one_smul]
    abel
  have hLn : ‖(1 / scale) • L i‖ ≤ (1 / scale) * Lbound := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfactor]
    exact mul_le_mul_of_nonneg_left hLi hfactor
  rw [herror]
  exact (norm_sub_le _ _).trans (add_le_add hLn hZi)

/-- Apply the finite contour bounds to the full right vertical integral when
the endpoint heights diverge and the right integrand is Bochner integrable. -/
theorem vertical_contour_error_le {ι E : Type*} {l : Filter ι}
    [NeBot l] [IsCountablyGenerated l] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) {lower upper : ι → ℝ}
    (hlower : Tendsto lower l atBot) (hupper : Tendsto upper l atTop)
    {L Z H : ι → E} {main : E} {Lbound Zbound : ℝ}
    (hH : Tendsto H l (𝓝 0))
    (hrect : ∀ᶠ i in l,
      (∫ t : ℝ in lower i..upper i, f t) = L i + (2 * Real.pi) • (main - Z i) + H i)
    (hL : ∀ᶠ i in l, ‖L i‖ ≤ Lbound) (hZ : ∀ᶠ i in l, ‖Z i‖ ≤ Zbound) :
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, f t) - main‖ ≤ (1 / (2 * Real.pi)) * Lbound + Zbound :=
  scaled_contour_error_le (mul_pos zero_lt_two Real.pi_pos)
    (intervalIntegral_tendsto_integral hf hlower hupper) hH hrect hL hZ

/-- The unit-scale case of `scaled_contour_error_le`: when the rectangle identities read
`R i = L i + (main - Z i) + H i`, the limit of `R` is within `Lbound + Zbound` of `main`.
This is a bound after passing to the limit along `l`.  Compare
`GoldbachCircleToolkit.LowDegreeMajorant.two_block_direct_sum`, the eventual triangle inequality
for a decomposition `P = L + H` along `𝓝 0` with no limit and no main term: neither statement
implies the other. -/
theorem contour_error_le {ι E : Type*} {l : Filter ι} [NeBot l]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R L Z H : ι → E} {fullRight main : E} {Lbound Zbound : ℝ}
    (hR : Tendsto R l (𝓝 fullRight)) (hH : Tendsto H l (𝓝 0))
    (hrect : ∀ᶠ i in l, R i = L i + (main - Z i) + H i)
    (hL : ∀ᶠ i in l, ‖L i‖ ≤ Lbound) (hZ : ∀ᶠ i in l, ‖Z i‖ ≤ Zbound) :
    ‖fullRight - main‖ ≤ Lbound + Zbound := by
  have hrect' : ∀ᶠ i in l, R i = L i + (1 : ℝ) • (main - Z i) + H i := by
    filter_upwards [hrect] with i hi
    rw [hi, one_smul]
  simpa using scaled_contour_error_le one_pos hR hH hrect' hL hZ

end GoldbachCircleToolkit.ContourError
