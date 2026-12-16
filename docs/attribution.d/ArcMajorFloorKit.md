# ArcMajorFloorKit — attribution

## Nature of the contribution

**Adapted.**  Sixteen of the eighteen public theorems carry the upstream statement and
(up to renaming and the generalisations listed below) the upstream proof; one of them
(`phase_weighted_sum_norm_le`) is a new generalisation of an upstream lemma, and one
(`prime_power_correction`) carries the upstream statement with the upstream's auxiliary
definition written out.  The remaining auxiliary lemmas, including the whole Ramanujan-sum
block, are private.

Source: `lean/Conjectures/Goldbach/ArcMajorFloor.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the licence of this repository) at
commit `1e0dc60e`, namespace `GoldbachMajorArc`.  The upstream repository is Apache-2.0; the
file carries no copyright line of its own.  Its header says, verbatim:

> # Major-arc estimates for the prime logarithmic sum
>
> For the exact logarithmic cutoff and the prime logarithmic weights, the main result
> gives the constant 1/144 for every sufficiently large even target. A small-modulus
> Siegel--Walfisz estimate and summation by parts bound the sum of the integrated
> approximation errors by o(n). The squared geometric sum gives a decreasing
> denominator weight. Finite Ramanujan sums and the evenness of the target give
> a lower bound of one third of the mass at denominator one. The two endpoint
> intervals together give the full mass at that denominator.
>
> The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
> from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
> f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
> It is specialized to the declarations required for the small-modulus estimate and
> ported from toolchain 4.34.1 to the version locked by this repository.

and, above the block that was forked into the CRT section, verbatim:

> The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0.

Only the `GoldbachMajorArc` part of the file was read (lines 3901–5562); the analytic
material of the `OAI.LargePrimeGaps` namespaces (the Siegel–Walfisz input, lines 21–3899)
was not taken.  I did not open `openai/math` or the two goldbach-proofs pull requests, so I
cannot say what notices they carry beyond the ones reproduced here.

## What was taken

| Upstream declaration (line) | What was taken | Here |
| --- | --- | --- |
| `kernel_square_twist` (4470) | statement and proof | `kernel_square_twist` |
| `kernelMass_mono` (4494) | statement and proof | `kernelMass_mono` |
| `kernelMass_floor` (4520) | statement and proof | `kernelMass_floor` |
| `shifted_sum_error` (3975) | statement; proof now goes through `phase_weighted_sum_norm_le` | `shifted_sum_error` |
| `rational_arc_error` (4013) | statement, with `cutoff n` replaced by a free parameter `Q`; proof | `rational_arc_error` |
| `squared_arc_error` (4105) | statement, with `cutoff n` replaced by a free parameter `Q`; proof | `squared_arc_error` |
| `center_prefix_eq` (4057) | statement and proof | `center_prefix_eq` |
| `center_prefix_bound` (4094) | statement and proof | `center_prefix_bound` |
| `prime_power_correction` (4191) | statement, with `residuePrefix ArithmeticFunction.vonMangoldt N q b` written out; proof (the `classMass_succ` step is inlined) | `prime_power_correction` |
| `coefficient_one` (4904) | statement and proof | `coefficient_one` |
| `coefficient_mul` (4906) | statement and proof | `coefficient_mul` |
| `coefficient_prime` (4912) | statement and proof | `coefficient_prime` |
| `coefficient_higher_power` (4920) | statement and proof | `coefficient_higher_power` |
| `sum_centers_eq_coefficient` (4926) | statement and proof | `sum_centers_eq_coefficient` |
| `product_bad_factors` (4995) | statement and proof | `product_bad_factors` |
| `negative_factors_lower` (5017) | statement and proof | `negative_factors_lower` |
| `arithmetic_floor` (5159) | statement and proof | `arithmetic_floor` |
| `RamanujanCRT.crt` (4718), `RamanujanPower.primePower` (4772) | statements and proofs, with the three-argument `phase m h a` of that namespace replaced by the one-argument `phase` of this module | private `crt`, `ram_primePower` |
| `ram_mul` (4853), `ram_prime` (4862), `ram_unit_power` (4866), `ram_unit` (4876), `unitMean_eq_ram` (4889) | statements and proofs | private, same names |
| `phase_add`, `norm_phase`, `conj_phase`, `continuous_kernel`, `kernel_on_zero_arc`, `prefix_le`, `phase_step`, `primeWeight_nonneg`, `sum_primeWeight`, `phase_nat`, `phase_modulo`, `primeWeight_le_mangoldt`, `badFactor_nonneg`, `tail_telescope`, `product_tail_le`, `coefficient_not_squarefree`, `coefficient_prime_product`, `reindex_denominators`, `signed_powerset_floor`, `unitsBelow`, `unitsBelow_card`, `phase_character`, `phase_modulus`, `phase_pair` | statements and proofs | private, same names |
| `phase`, `primeWeight`, `primeSum`, `integrand`, `kernel`, `unitMean`, `centerErrorTerm`, `prefixError`, `classMass`, `classError`, `ram`, `localCoefficient`, `coefficient`, `badFactor`, `kernelMass` (definitions) | definitions, verbatim | public definitions, same names |

How the proofs differ from upstream's:

* `phase_weighted_sum_norm_le` is new.  Upstream proves the Abel step inline inside
  `shifted_sum_error` for the one coefficient sequence `centerErrorTerm r A`; here the
  step is stated for an arbitrary `g : ℕ → ℂ` with the supremum of its initial-segment
  norms written out, and `shifted_sum_error` is its instance `g := centerErrorTerm r A`.
* `rational_arc_error` and `squared_arc_error` take the arc half-width as `Q / (q n)` for
  an arbitrary natural `Q` instead of `cutoff n = (Nat.log 2 (n + 2))²`.  The upstream
  statements are the case `Q := cutoff n`.  The proofs are upstream's with `cutoff n`
  renamed; the upstream lemmas `cutoff_positive` and `cutoff_le_log_sq` are not needed and
  not taken.
* `prime_power_correction` states the von Mangoldt class sum as
  `∑ k ∈ (Ioc 0 N).filter (fun k => k % q = b), ArithmeticFunction.vonMangoldt k` instead
  of the upstream's `residuePrefix ArithmeticFunction.vonMangoldt N q b`, which lives in
  the `OAI.LargePrimeGaps` namespace that this module does not reproduce.  The one-line
  upstream lemma `classMass_succ` is inlined.
* In the CRT block the upstream's `phase m h a` is `phase ((h : ℝ) * a / m)` of this
  module, so `phase_character` is stated for the one-argument character and
  `phase_modulus` is its congruence `ZMod.natCast_mod` instead of a rewrite of
  `ZMod.natCast_mod` on the three-argument form.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `phase_weighted_sum_norm_le` | for any `g : ℕ → ℂ`, the norm of `∑_{k ≤ n} phase (k β) * g k` is at most `(sup_{m ≤ n + 1} ‖∑_{k < m} g k‖) * (1 + 2 π n |β|)` | `Finset.sum_range_by_parts` on the phase sequence, `norm_sub_le`, the chord bound `‖phase ((k+1) β) - phase (k β)‖ ≤ 2 π |β|` (upstream's `phase_step`) |

Not taken from upstream: everything that depends on the Siegel–Walfisz theorem
(`progression_error`, `prime_progression_error`, `all_class_error`, `class_error_trivial`,
`errorEnvelope`, `uniform_prefix_error`, `envelope_saving`, `integral_error_bound`,
`totalArcError_sublinear`), the arc geometry of the specific cutoff (`cutoff`,
`cutoff_positive`, `cutoff_le_log_sq`, `cutoff_separated`, `arcs`, `width`, `window`,
`mem_window`, `center_in_unit`, `clipped_order`, `indicator_clipped`, `arc_indicator_sum`,
`center_unique`, `width_le_unit`), the assembly of the model (`modelPoint`, `modelPiece`,
`model_piece_eq`, `piece_error_le`, `model_by_denominator`, `major_error`,
`model_linear_floor`, `major_linear_floor`) and the registry statement.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a`.  Of the eighteen public
theorems, five have a theorem on `main` scoring 0.45 or more outside their module, and the
highest score is 0.61 (`phase_weighted_sum_norm_le` against
`GoldbachCircleToolkit.expPoly_sub_norm_le`, the trivial two-frequency bound
`‖S (t₁) - S (t₂)‖ ≤ 2 π M ∑ ‖c k‖ |t₁ - t₂|`).  None reaches 0.80.  The pairs worth
reading side by side are named in the docstrings and listed below.

The module imports Mathlib only.  Every result below lives in a module whose header cannot be
exported as a delivery fragment, so none of them is imported; they are named here instead.

* Ramanujan sums.  `GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum q a` (in
  `CoprimeRamanujanExponentialKit`, indexed by `a : ℤ`) is the same sum as `ram q h` for
  `a = h`, and `GoldbachCircleToolkit.ramanujanSum` (`CongruenceVarianceCircleKit`) is the
  same sum over `(ZMod q)ˣ` (`CoprimeRamanujan.ramanujanSum_eq_toolkit`).  The upstream
  facts `ram_mul`, `ram_primePower`, `ram_prime`, `ram_unit`, `unitMean_eq_ram` and
  `ram_one` are restated there as `ramanujanSum_mul_coprime`, `ramanujanSum_prime_pow`,
  `ramanujanSum_coprime_eq_moebius`, `ramanujanSum_zero_eq_totient`; for that reason they
  are private here and only the statements that main does not have are public:
  `coefficient_mul`, `coefficient_prime`, `coefficient_higher_power` and
  `sum_centers_eq_coefficient`.  Upstream's `full` lemma inside `primePower` is
  `CoprimeRamanujan.sum_exp_mod_eq` (and `KloostermanDispersionKit.sum_stdAddChar_mul`).
* Abel summation.  `phase_weighted_sum_norm_le` is the instance
  `b := fun k => phase (k β)` of
  `GoldbachCircleToolkit.VaughanWeightedBound.weighted_sum_norm_le_partial_sum_bound`
  (`‖∑ b j * a j‖ ≤ B * (‖b n‖ + ∑ ‖b (j + 1) - b j‖)`), in which `‖b n‖ = 1` and the
  chord bound `phase_step` sum to `2 π n |β|`; the supremum here is also taken over
  `n + 2` initial segments against the uniform bound `B` there.  The chord bound itself is
  `GoldbachCircleToolkit.phase_sub_norm_le` (`WeilDispersionKit`) and
  `NormalisedExp.norm_e_sub_one_le`; `phase_step` is the private special case.
  `OneSidedAbelKit.weighted_le_with_remainder` and `LogAbelEndpointsKit.weighted` are
  real-weight forms of the same summation.
* The arithmetic floor.  `prescribedSingularSeries_gt_half`
  (`PrescribedResiduePacketsAC`) says `1 / 2 < ∏_{p ≤ P, p ∤ q} goldbachLocalFactor n p`
  for every even `n`; its `ramanujanLocal n p` is the same function as `localCoefficient p n`.
  `arithmetic_floor` is a different statement: a lower bound `W 1 / 3` for the *sum* over
  squarefree denominators `q ≤ Q` of `Re (coefficient q n) * W q`, for an arbitrary
  nonnegative nonincreasing weight, obtained from `negative_factors_lower` and the
  reindexing `reindex_denominators`.  `GoldbachCircleToolkit.TwoRootSelbergLocal.powerset_prod_eq_prod_one_add`
  is Mathlib's `Finset.prod_one_add`, which `negative_factors_lower` uses.
  `MajorArcGRH.singular_sum_eq` (`TwistedPrimeSumGRH.MajorArcSingular`, tier 2) writes the
  same sum `∑ μ(q)² / φ(q)² c_q (m)` as a real number under its own names; it is not
  imported.
* Euler excess.  `DistinctRatioProduct.prod_div_sub_one_le_card_add_one` bounds
  `∏ p / (p - 1) ≤ |S| + 1`; `product_bad_factors` bounds `∏ (1 + 1 / (p - 1)²) ≤ 5 / 3`
  for odd primes, independently of `|S|`.
* Prime-power correction.  `window_correction_sub_le_two_log_mul_psi_sub_theta`
  (`WindowCorrectionKit`) bounds a Goldbach convolution difference by `ψ − θ`;
  `prime_power_correction` is the single-class, single-weight statement.
* Kernel mass.  `trigPoly_parseval` (`FareySobolevKit`) is Parseval for a general
  trigonometric polynomial; `kernel_square_twist`, `kernelMass_mono` and `kernelMass_floor`
  are specific to the geometric sum.  `circleKernelMass` (`VinogradovReciprocalKit`) is
  the mass of `circleKernel` on `AddCircle (1 : ℝ)`, a different kernel.
* The additive character.  `GoldbachCircleToolkit.phase` (`FareySobolevKit`) has the same
  definition as `phase` here; `phase_add` and `phase_nat` there are the private lemmas of
  the same names here.
* Progression sums.  `DIZeroFrequency.sum_phase_coset_of_dvd` and `sum_phase_coset_of_not_dvd`
  (`DIZeroFrequencyKit`) evaluate a complete phase sum over one coset;
  `center_prefix_eq` instead groups the prime-weighted sum of `range m` over the classes
  modulo `q` with the phase constant on each class.  `MajorArcGRH.model_Ico`
  (`TwistedPrimeSumGRH.MajorArcGRH`, tier 2) is the constant model of a prime sum on an
  interval under GRH; `rational_arc_error` is the unconditional comparison with the model
  `unitMean q a * kernel n β`.

## Upstream repetition count

Counted with the convention: declaration lines `theorem NAME` at the start of a line
(indentation allowed, the name followed by a separator or the end of the line), over the
files of `lean/Conjectures/` outside `Cuts/` and outside `Refuted*`, at commit `1e0dc60e`.
Only exact names are counted; suffixed variants are not included.

| Name | Files | Name | Files |
| --- | --- | --- | --- |
| `ram_mul` | 41 | `kernel_square_twist` | 8 |
| `ram_one` | 42 | `kernelMass_mono` | 29 |
| `ram_prime` | 39 | `kernelMass_floor` | 30 |
| `ram_primePower` | 34 | `shifted_sum_error` | 29 |
| `ram_unit` | 26 | `rational_arc_error` | 18 |
| `unitMean_eq_ram` | 24 | `squared_arc_error` | 17 |
| `coefficient_one` | 31 | `center_prefix_eq` | 29 |
| `coefficient_mul` | 27 | `center_prefix_bound` | 28 |
| `coefficient_prime` | 28 | `prime_power_correction` | 33 |
| `coefficient_higher_power` | 27 | `product_bad_factors` | 22 |
| `sum_centers_eq_coefficient` | 20 | `negative_factors_lower` | 20 |
| `arithmetic_floor` | 19 | | |

No suffixed variant (`NAME_K`, `NAME_29d`) of any of these names was looked for.  The scan
matches names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `kernel_square_twist` | `kernel n β ^ 2 * phase (-n β)` is the real number `‖kernel n β‖²` |
| `kernelMass_mono`, `kernelMass_floor` | `kernelMass n` is nondecreasing; `n / 24 ≤ kernelMass n b` for `1 / (6 n) ≤ b` |
| `phase_weighted_sum_norm_le` | Abel bound `sup ‖∑_{k < m} g k‖ * (1 + 2 π n |β|)` for a phase-weighted sum, any `g` |
| `shifted_sum_error` | the prime sum at `r + β` is within `prefixError n r A * (1 + 2 π n |β|)` of `A * kernel n β` |
| `rational_arc_error`, `squared_arc_error` | the same on an arc of half-width `Q / (q n)` around `a / q`, with the model `unitMean q a` and, squared, the integrand |
| `center_prefix_eq`, `center_prefix_bound` | exact expansion of the initial-segment discrepancy at `a / q` over the classes mod `q`; the triangle bound |
| `prime_power_correction` | one class: prime weight versus von Mangoldt weight differ by at most `ψ(N) − θ(N)` |
| `coefficient_one`, `coefficient_mul`, `coefficient_prime`, `coefficient_higher_power` | `coefficient 1 = 1`, multiplicativity, the local Euler factor at a prime, vanishing at `p ^ (k + 2)` |
| `sum_centers_eq_coefficient` | `∑_a unitMean q a ^ 2 * phase (-n a / q) = coefficient q n` |
| `product_bad_factors`, `negative_factors_lower` | `∏ (1 + 1 / (p - 1)²) ≤ 5 / 3` over odd primes; the signed powerset sum keeps a third of `W d` |
| `arithmetic_floor` | `W 1 / 3 ≤ ∑_{q ≤ Q} Re (coefficient q n) * W q` for even `n`, `W` nonnegative nonincreasing, `W q = 0` above `Q` |

## Axioms

Zero external axioms.  All eighteen public theorems depend on `propext`, `Classical.choice`
and `Quot.sound`, and on nothing else: `18/18 axiom lines, 0 non-standard, 0 missing,
sorryAx absent` on the self-contained file that the delivery pipeline assembles, with one
`#print axioms` line per theorem and no compiler warning;
`scripts/verify_full_mathlib.py` on that file ends
`PASS! Axioms verified for GoldbachCircleToolkit.ArcMajorFloor.kernel_square_twist`.
The commands and exit codes of the repository checks are in the pull request.
No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the
module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo instantiates four statements: `kernelMass_floor` at `n = 6` with the minimal
half-width (`1 / 4 ≤ kernelMass 6 (1 / 36)`), `coefficient_prime` at `p = 3`, `n = 4`
(`coefficient 3 4 = -1 / 4`), `coefficient_higher_power` at `4 = 2²` (`coefficient 4 4 = 0`)
and `arithmetic_floor` at `Q = 3`, `n = 4` with the weight `1` up to `3`.  It checks no
bound from above and enumerates nothing.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness. Review level: every public statement was
compared line by line with the upstream declaration it comes from; the proofs are
upstream's except where listed above; the Ramanujan, Abel, Euler-product and kernel
statements on main were read in source before the private/public split was made.
