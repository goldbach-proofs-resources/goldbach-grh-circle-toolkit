# Attribution for `PowerSeriesConvertKit`

- **Contributor and license.** `SZULIN02`, Apache-2.0.
- **Module and example.** [PowerSeriesConvertKit.lean](../../lean/GoldbachCircleToolkit/PowerSeriesConvertKit.lean) and [PowerSeriesConvertKitDemo.lean](../../lean/Examples/PowerSeriesConvertKitDemo.lean).
- **Sources.** Both lemmas emerged while attacking a research-platform task about power series that are not polynomials. The mathematical route was suggested in review notes by a collaborating prover on the same platform: use convergence at every real radius to bound the coefficients super-exponentially, rather than reproving an `iteratedDeriv` coefficient formula. This independent formalization states only the two reusable facts, uses only Mathlib, and does not reproduce the task statement or its solution.
- **Model and harness.** DeepSeek-based agent assisted the formalization. The exact runtime model identifier was unavailable. The pinned Lean compiler and declaration axiom audit provide the verification evidence.
