# AnalyticLogOnBallKit

## Summary

Let `f : ℂ → ℂ`, `c : ℂ`, `R : ℝ` with `0 < R`, and suppose `f` is analytic and nowhere zero on
the open disk `Metric.ball c R`. Then `f` has an analytic logarithm on that disk: there is
`g : ℂ → ℂ`, analytic on `Metric.ball c R`, with `Complex.exp (g z) = f z` for every `z` in the
disk.

The kit proves this through a stronger middle statement, because the stronger form is what the
consumers in this repository actually want to feed into estimates. Writing `logDeriv f` for
`deriv f / f`, the first declaration produces an analytic primitive `J` of `logDeriv f` on the
disk, normalized by its value at the centre:

```
Complex.exp (J z - J c) = f z / f c
```

The second declaration normalizes at the centre instead, so that the logarithm of `f c` disappears
and the real part of the logarithm is explicit:

```
J c = 0,  HasDerivAt J (logDeriv f z) z,  Complex.exp (J z) = f z / f c,
(J z).re = Real.log ‖f z‖ - Real.log ‖f c‖
```

The third declaration is the plain existence statement quoted above, obtained from the second by
adding the constant `Complex.log (f c)`.

Hypotheses: `hf` is used twice, once for `DifferentiableOn ℂ f` and once for analyticity of
`deriv f`; `hne` is used for analyticity of the quotient and for `Complex.exp_log`. The hypothesis
`0 < R` is not needed mathematically (for `R ≤ 0` the disk is empty and every statement holds
vacuously), but it is carried so that `c` is a point of the disk without a separate nonemptiness
argument, and so that the statements match the shape used by the consumers in this repository.
Openness and preconnectedness of the disk are essential: they are what makes the constant factor
in `f = a * exp J` constant, and a disk supplies both for free.

## Origin and independent authorship

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.

This kit was written from scratch for this repository. No declaration, statement, or proof was
copied from another file in the repository, and no proof body was transported from the upstream
formalizations that motivate the statement. The mathematical route (differentiate the logarithm,
integrate, and pin the additive constant at the centre) is the classical one, and the Lean
architecture follows Mathlib's own devices: `DifferentiableOn.isExactOn_ball` for the primitive and
`logDeriv_eqOn_iff` for the constant factor. Neither device is applied elsewhere in this repository
to this statement.

A declaration-by-declaration axiom audit performed locally on that build found every public
declaration below to depend on exactly `[propext, Classical.choice, Quot.sound]`.

## Proof route

1. `logDeriv f = deriv f / f` is analytic on the disk: `deriv f` is analytic by
   `AnalyticOnNhd.deriv`, and dividing by the nowhere-zero analytic `f` preserves analyticity by
   `AnalyticOnNhd.div`. Hence it is differentiable there.
2. Morera for disks, `DifferentiableOn.isExactOn_ball`, turns that into a primitive: some `J` with
   `HasDerivAt J (logDeriv f z) z` at every point of the disk. Since `J` is differentiable on the
   disk, it is analytic there (`DifferentiableOn.analyticOnNhd`).
3. On the disk, `logDeriv (fun z => exp (J z)) = logDeriv f`. The chain rule `logDeriv_comp`
   gives `logDeriv exp (J z) * deriv J z`, which is `1 * logDeriv f z` by `Complex.logDeriv_exp`,
   `Complex.deriv_exp`, and the primitive property.
4. `logDeriv_eqOn_iff` applies: the disk is open and preconnected, both functions are differentiable
   there, `exp ∘ J` is nowhere zero, and `f` is nowhere zero by hypothesis. So there is a constant
   `a ≠ 0` with `f z = a * exp (J z)` on the disk.
5. Evaluating at the centre (`Metric.mem_ball_self`, using `0 < R`) pins the constant:
   `a = f c / exp (J c)`. Substituting and using `Complex.exp_sub` gives
   `exp (J z - J c) = f z / f c`.
6. For the normalized form, replace `J` by `z ↦ J z - J c`; analyticity survives by
   `AnalyticOnNhd.sub` against a constant, the derivative survives by `HasDerivAt.sub_const`, and
   the real part is read off from `‖exp w‖ = Real.exp w.re` together with `Real.log_div`.
7. For the plain form, take `z ↦ J z + Complex.log (f c)`. Then
   `exp (J z + log (f c)) = (f z / f c) * f c = f z`, using `Complex.exp_log` on `f c ≠ 0` and
   `div_mul_cancel₀`.

## Mathlib lemmas used

Each entry gives the file and the line where the declaration starts, as read in the Mathlib checkout
used for the build (Lean 4.36.0).

* `DifferentiableOn.isExactOn_ball` -- `Mathlib/Analysis/Complex/HasPrimitives.lean:292`,
  `theorem _root_.DifferentiableOn.isExactOn_ball (hf : DifferentiableOn ℂ f (ball c r)) : IsExactOn f (ball c r)`.
  Morera for disks: differentiability on a disk yields a primitive of the function there. This is
  the step that produces `J` from `logDeriv f`.
* `IsExactOn` -- `Mathlib/Analysis/Complex/HasPrimitives.lean:117`,
  `def IsExactOn (f : ℂ → E) (U : Set ℂ) : Prop := ∃ g, ∀ z ∈ U, HasDerivAt g (f z) z`.
  The shape of the object returned above, whose `HasDerivAt` component is the derivative conjunct
  of the first theorem.
* `AnalyticOnNhd.deriv` -- `Mathlib/Analysis/Calculus/FDeriv/Analytic.lean:459`,
  `theorem AnalyticOnNhd.deriv (hf : AnalyticOnNhd 𝕜 f s) : AnalyticOnNhd 𝕜 (deriv f) s`.
  Analyticity of the derivative, the first factor of `logDeriv f`.
* `AnalyticOnNhd.div` -- `Mathlib/Analysis/Analytic/Constructions.lean:1141`,
  `theorem AnalyticOnNhd.div (fa : AnalyticOnNhd 𝕜 f s) (ga : AnalyticOnNhd 𝕜 g s) (g0 : ∀ x ∈ s, g x ≠ 0) : AnalyticOnNhd 𝕜 (fun x => f x / g x) s`.
  Analyticity of the quotient, hence of `logDeriv f`; this is where the nowhere-zero hypothesis is
  consumed for the first time.
* `logDeriv_eqOn_iff` -- `Mathlib/Analysis/Calculus/LogDeriv.lean:153`,
  `lemma logDeriv_eqOn_iff [IsRCLikeNormedField 𝕜] {f g : 𝕜 → 𝕜'} {s : Set 𝕜} (hf : DifferentiableOn 𝕜 f s) (hg : DifferentiableOn 𝕜 g s) (hs2 : IsOpen s) (hsc : IsPreconnected s) (hgn : ∀ x ∈ s, g x ≠ 0) (hfn : ∀ x ∈ s, f x ≠ 0) : EqOn (logDeriv f) (logDeriv g) s ↔ ∃ z : 𝕜', z ≠ 0 ∧ EqOn f (z • g) s`.
  Equal log-derivatives on an open preconnected set force the functions to differ by a non-zero
  constant; this is the only place where openness and preconnectedness of the disk are used.
* `logDeriv_comp` -- `Mathlib/Analysis/Calculus/LogDeriv.lean:141`,
  `logDeriv (f ∘ g) x = logDeriv f (g x) * deriv g x`, for `DifferentiableAt` of `f` at `g x` and
  of `g` at `x`. The chain rule that computes `logDeriv (exp ∘ J)`.
* `Complex.logDeriv_exp` -- `Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean:770`,
  `@[simp] theorem Complex.logDeriv_exp : logDeriv Complex.exp = 1`.
  The exponential has log-derivative one, which collapses the chain rule above to `deriv J`.
* `Complex.deriv_exp` -- `Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean:104`,
  `theorem Complex.deriv_exp : deriv Complex.exp = Complex.exp`.
  Closes the second factor of the chain rule.
* `HasDerivAt.deriv` -- `Mathlib/Analysis/Calculus/Deriv/Basic.lean:435`,
  `theorem HasDerivAt.deriv (h : HasDerivAt f f' x) : deriv f x = f'`.
  Converts the primitive property of `J` into the value of `deriv J`, so that the chain rule
  evaluates to `logDeriv f z`.
* `DifferentiableOn.cexp` -- `Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean:178`,
  `theorem DifferentiableOn.cexp (hc : DifferentiableOn 𝕜 f s) : DifferentiableOn 𝕜 (fun x => Complex.exp (f x)) s`.
  Differentiability of `exp ∘ J`, the second function fed to `logDeriv_eqOn_iff`.
* `convex_ball` -- `Mathlib/Analysis/Normed/Module/Convex.lean:62`,
  `theorem convex_ball (a : E) (r : ℝ) : Convex ℝ (ball a r)`.
  Supplies preconnectedness of the disk (a convex set in a real vector space is preconnected).
* `Metric.mem_ball_self` -- `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:381`,
  `theorem mem_ball_self (h : 0 < ε) : x ∈ ball x ε`.
  Puts the centre inside the disk; this is the only use of `0 < R`.
* `Real.log_div` -- `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:137`,
  `theorem Real.log_div (hx : x ≠ 0) (hy : y ≠ 0) : Real.log (x / y) = Real.log x - Real.log y`.
  Splits the logarithm of the quotient in the real-part identity of the second theorem.
* `analyticOnNhd_const` -- `Mathlib/Analysis/Analytic/Constructions.lean:63`,
  `theorem analyticOnNhd_const {v : F} {s : Set E} : AnalyticOnNhd 𝕜 (fun _ => v) s`.
  Shifting `J` by its value at the centre, and adding the constant `Complex.log (f c)`.

## Relation to nearest kits

The nearest neighbour is the consumer of this statement in this repository,
`lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean:520`, theorem
`logDeriv_exp_disk_bound`. It takes the identity `Complex.exp (L z) = g z` on a closed disk as the
hypothesis `hexp`, and derives a bound for the logarithmic derivative; it never constructs `L`. The
present kit is the producer of exactly that hypothesis, and it supplies it in the stronger
normalized form (`exp (J z) = f z / f c`, with `J c = 0` and the real part of `J` identified with
`Real.log ‖f z‖ - Real.log ‖f c‖`), so a consumer can read off the growth of the logarithm instead
of reconstructing it.

* **Domain.** A disk `Metric.ball c R` with `0 < R`. The state of the art in Mathlib is
  `Complex.exists_continuousOn_eqOn_exp_comp` (`Mathlib/Analysis/Complex/BranchLogRoot.lean:39`),
  which gives a continuous logarithm on any open simply connected set; it is not used here, because
  upgrading continuity to analyticity for a function whose exponential is holomorphic is a separate
  argument that Mathlib does not currently provide, whereas the disk needs no such upgrade.
* **Conclusion.** An analytic logarithm, together with its derivative and the real part of its
  normalized form. The continuous version above concludes only `ContinuousOn g U` and
  `EqOn (exp ∘ g) f U`.

The two are complementary rather than overlapping: this kit trades generality of the domain for
analyticity and for the two normalized forms that the estimates want, while the Mathlib statement
trades analyticity for arbitrary simply connected domains.

## Reusable declarations

```lean
theorem exists_primitive_logDeriv (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt J (logDeriv f z) z) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (J z - J c) = f z / f c

theorem exists_normalizedLog_on_ball (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball c R) ∧ J c = 0 ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt J (logDeriv f z) z) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (J z) = f z / f c) ∧
      (∀ z ∈ Metric.ball c R, (J z).re = Real.log ‖f z‖ - Real.log ‖f c‖)

theorem exists_analyticLog_on_ball (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z
```

A consumer holding `hexp : ∀ z ∈ Metric.closedBall c R, Complex.exp (L z) = g z` obtains `L` from
the third declaration and then discards the difference `L - g` as a constant of modulus `1`, or
works with the second declaration directly when the normalized value at the centre is wanted. The
first declaration is the one to use when only the derivative of the logarithm matters, for example
in a Hadamard factorization argument where the additive constant is fixed separately.

## Verification evidence

* Toolchain: Lean 4.36.0 at `J:\goldbach\toolchain\lean-4.36.0\lean-4.36.0-windows\bin`; Mathlib
  oleans from the lake project at `J:\goldbach\work\goldbach-proofs\lean`, Mathlib checkout
  `J:\goldbach\work\goldbach-proofs\lean\.lake\packages\mathlib`.
* Build of `lean/GoldbachCircleToolkit/AnalyticLogOnBallKit.lean` with
  `lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -R <lean root> -o <build>/GoldbachCircleToolkit/AnalyticLogOnBallKit.olean`:
  exit code 0, wall clock 57.0 s, 116 lines.
* Build of `lean/Examples/AnalyticLogOnBallKitDemo.lean` (four named theorems,
  `exists_log_one_add_unitDisk`, `exists_log_one_add_halfDisk`, `primitive_logDeriv_one_add`,
  `normalized_log_re_one_add`): exit code 0, wall clock 55.5 s, 86 lines.
* Axiom audit, performed declaration by declaration on that build with `#print axioms`: the three
  declarations above depend on exactly `[propext, Classical.choice, Quot.sound]`.
* Source hygiene, checked on the shipped bytes: UTF-8 without BOM, LF line endings, no tab
  characters, a single `import Mathlib` at column zero, no `sorry`, no `axiom`, no `opaque`, no
  `unsafe`, no `native_decide`, no `bv_decide`, no `notation`, no `attribute` other than `@[simp]`,
  and no string literals.
