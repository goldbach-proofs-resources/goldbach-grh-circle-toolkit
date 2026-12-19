# Attribution Shard: `ZeroFreeLogDerivBoundKit`

- **Component paths**: `lean/GoldbachCircleToolkit/ZeroFreeLogDerivBoundKit.lean` and
  `lean/Examples/ZeroFreeLogDerivBoundKitDemo.lean`, together with a declaration-by-declaration
  axiom audit performed locally on that build (standard axioms `[propext, Classical.choice,
  Quot.sound]` only). The audit script is a local artifact and is deliberately not part of this
  shard.
- **Nature and licence**: an independently written Lean 4.36.0 module, released under Apache-2.0.
  Its dependencies are Mathlib and two modules of this repository, imported directly at lines 3–4
  as `import GoldbachCircleToolkit.AnalyticDiskDivisorLogDerivKit` and
  `import GoldbachCircleToolkit.AnalyticLogOnBallKit`; both are reused rather than re-proved, and
  no other project is involved. Independently authored by @Dr-HeartBeat.
- **Content**: one-line summary: an analytic function that is nowhere zero on a closed disk has a
  holomorphic logarithm on the interior disk, and its logarithmic derivative on the smaller disk of
  radius `83/100` is bounded by `2736` times the logarithm of the normalized supremum on the disk of
  radius `22/25`. Concretely, for `0 < r < R`, `g` analytic on `Metric.ball 0 R` and `g z ≠ 0` on
  `Metric.closedBall 0 r`, the module proves
  `∃ L, DiffContOnCl ℂ L (Metric.ball 0 r) ∧ ∀ z ∈ Metric.closedBall 0 r, Complex.exp (L z) = g z`.
  For `g` analytic on the unit disk, non-zero and with `‖g z‖ ≤ M` on the closed disk of radius
  `22/25`, and for `‖z‖ ≤ 83/100`, it proves
  `‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g 0‖)`; the corollary
  `norm_logDeriv_le_of_zeroFree_of_norm_ge_one` replaces the quotient by `M` under the hypothesis
  `1 ≤ ‖g 0‖`, and `norm_logDeriv_le_of_zeroFree_log_bound` turns a hypothesis
  `M / ‖g 0‖ ≤ B ^ 29` into `‖logDeriv g z‖ ≤ 79344 * Real.log B`, using `2736 * 29 = 79344`. The
  factor `2736` is exactly `4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2`, the coefficient of the
  disk bound at those two radii. The logarithm is produced by a compactness argument: the set
  `Metric.ball 0 R ∩ g ⁻¹' {0}ᶜ` is open (continuity of `g` on the ball) and contains the compact
  set `Metric.closedBall 0 r`, so some thickening `thickening δ (closedBall 0 r)` stays inside it;
  a disk of radius `R₂ = min (r + δ / 2) ((r + R) / 2)` lies in that thickening, because a point
  `z` with `r < ‖z‖` is within distance `‖z‖ - r < δ / 2` of its radial projection
  `(r / ‖z‖) • z`. On that disk `g` is analytic and non-zero, so the toolkit's existence theorem
  for analytic logarithms applies. The module contains no Goldbach statement, no platform task
  proof and no third-party mathematical source.
- **Sources and duplicate check**: the inputs are Mathlib lemmas and two declarations of this
  repository. `IsCompact.exists_thickening_subset_open`
  (`Mathlib/Topology/MetricSpace/Thickening.lean:438`) produces the thickening and
  `Metric.mem_thickening_iff` (`Mathlib/Topology/MetricSpace/Thickening.lean:142`) unfolds it;
  `ContinuousOn.isOpen_inter_preimage` (`Mathlib/Topology/ContinuousOn.lean:193`),
  `isOpen_compl_singleton` (`Mathlib/Topology/Separation/Basic.lean:371`) and
  `AnalyticOnNhd.continuousOn` (`Mathlib/Analysis/Analytic/Basic.lean:1059`) give openness of the
  zero-free part of the ball; `closure_ball`
  (`Mathlib/Analysis/Normed/Module/RCLike/Real.lean:59`) rewrites the closure of the inner ball, and
  `Metric.closedBall_subset_ball` (`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:557`) handles the
  disk inclusions. The quantitative half is `logDeriv_exp_disk_bound`
  (`lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean:520`), and the logarithm comes
  from `exists_analyticLog_on_ball`
  (`lean/GoldbachCircleToolkit/AnalyticLogOnBallKit.lean:104`). For the arithmetic steps the module
  uses `Real.log_le_self` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:315`),
  `Real.log_le_log` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:150`) and `Real.log_pow`
  (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:287`). No third-party source was copied; the
  statement was distilled from a hand-written partial-fraction argument in the author's own
  planning notes, and the formal proof here is written for this module. A search of the repository
  snapshot shows no declaration named `exists_log_on_closedBall`, `norm_logDeriv_le_of_zeroFree` or
  `ZeroFreeLogDerivBound`, and no occurrence of the constant `79344`; the only occurrence of
  `logDeriv_exp_disk_bound` outside this module is the source declaration itself.
- **Relation to the nearest neighbours**: `logDeriv_exp_disk_bound`
  (`lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean:520`) assumes a logarithm `L`
  with `Complex.exp (L z) = g z` on the disk of radius `R` and concludes
  `‖logDeriv g z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖g c‖)`; the present module supplies
  that logarithm from non-vanishing on a closed disk, which is the step the disk bound does not
  cover, and then instantiates the radii at `r = 83/100`, `R = 22/25`, `c = 0`. That reuse is
  literal: the call at line 128 of the module is the only quantitative input.
  `exists_analyticLog_on_ball`
  (`lean/GoldbachCircleToolkit/AnalyticLogOnBallKit.lean:104`) is reused verbatim at line 107 for
  the analytic-logarithm existence on the thickened disk. `exists_divisorPoly_factor`
  (`lean/GoldbachCircleToolkit/DivisorMultiplicityFactorKit.lean:125`) is the adjacent toolkit
  statement: it factors a function on a disk into a product over its zeros and a non-vanishing
  factor, which is how the downstream assembly normalizes a function to satisfy `1 ≤ ‖g 0‖`; this
  module does not import it, because the zero-free hypothesis is taken as an assumption here rather
  than derived. The Mathlib neighbours are the compactness interface
  `IsCompact.exists_thickening_subset_open`
  (`Mathlib/Topology/MetricSpace/Thickening.lean:438`) and the real-analysis bounds
  `Real.log_le_self` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:315`) and
  `Real.log_pow` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:287`). Mathlib has no
  declaration that turns non-vanishing on a closed disk into a logarithmic-derivative bound, and
  `Complex.exists_log`-style statements are pointwise rather than disk-uniform, so the two halves
  are joined here for this toolkit; the auxiliary compactness step,
  the radial projection estimate and the numerical specializations are written for this module.
- **Reusable declarations**: `exists_log_on_closedBall` is a general disk statement about
  holomorphic logarithms and is independent of the Goldbach setting;
  `norm_logDeriv_le_of_zeroFree` is the quantitative form with the central quotient, which is the
  natural interface for any argument that controls a supremum and the value at the centre;
  `norm_logDeriv_le_of_zeroFree_of_norm_ge_one` is its normalized corollary, and
  `norm_logDeriv_le_of_zeroFree_log_bound` is the exponential-growth form with the constant `79344`.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement comparison against the intended display, an
  independent re-run of both compiles, a `#print axioms` audit, and the revision that replaced the
  literal `2736 * M` display by the quotient form plus the two corollaries, because a scaling
  counterexample shows that `M` alone does not control the logarithmic derivative without a lower
  bound on `‖g 0‖`. The submitter (@Dr-HeartBeat) is responsible for the content.
