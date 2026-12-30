# LinearPrefixAbelTwistKit

[Module](../../lean/GoldbachCircleToolkit/LinearPrefixAbelTwistKit.lean) · [Example](../../lean/Examples/LinearPrefixAbelTwistKitDemo.lean)

## Bound and scope

Open the namespace GoldbachCircleToolkit.LinearPrefixAbelTwist. Suppose
every positive prefix through y, for y at most X, has norm at most C*y/D,
with C nonnegative and D positive. A complex weight f with endpoint norm
at most one and k times the norm of its forward difference at most B
then costs only the factor 1+B. The sum is over 0<m<=X; X=0 is included.

The specialization to the literal phase m^(I*t)*exp(I*theta*m) costs
1+abs(t)+abs(theta)*X. The weighted derivative retains the prefix length,
so no harmonic logarithm is lost in the Mellin height. There is no
restriction on t or theta in that explicit estimate.

The example absorbs the phase cost when abs(t)<=L^B and
abs(theta)*X<=L^B, converting A+B powers of prefix saving to A powers
of saving in the twisted sum. Arbitrary high additive frequencies still
pay abs(theta)*X. The result supplies no cancellation input and proves
no unrestricted progression estimate or reflected second moment.

## Attribution and license

The weighted-prefix refinement, its phase estimates, and the example
were developed by hongwei-2026 with AI assistance using OpenAI
gpt-6.1-sol. They are released under [Apache-2.0](../../LICENSE).

The module imports the existing
[AbelSummationKit](../../lean/GoldbachCircleToolkit/AbelSummationKit.lean)
and invokes its abel_discrete_Ioc_from theorem. That theorem's upstream
copyright, license, and adaptation notices remain in the imported module;
its proof is not copied here. The logarithmic estimate uses Mathlib's
Real.log_le_sub_one_of_pos. The phase is the existing
[PhasePerturbation.phase](../../lean/GoldbachCircleToolkit/PhasePerturbationBudgetKit.lean),
and its norm is supplied directly by Mathlib's Complex.norm_exp_I_mul_ofReal.
The forward-difference estimate invokes the existing
[LocalPhaseSampling.phase_shift](../../lean/GoldbachCircleToolkit/LocalPhaseSamplingKit.lean)
after substituting the difference of the two phase arguments. The duplicate
phase definition and norm and difference lemmas are not retained.

This is a pure Mathlib tool for Lean 4.36.0. It imports no GRH closure
and no research-task-specific assumptions.
