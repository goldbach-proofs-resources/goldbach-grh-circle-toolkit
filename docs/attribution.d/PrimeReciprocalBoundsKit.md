# Attribution for `PrimeReciprocalBoundsKit`

- **Contributor and license.** `8649138`, Apache-2.0.
- **Module and example.** [PrimeReciprocalBoundsKit.lean](../../lean/GoldbachCircleToolkit/PrimeReciprocalBoundsKit.lean) and [PrimeReciprocalBoundsKitDemo.lean](../../lean/Examples/PrimeReciprocalBoundsKitDemo.lean).
- **Sources.** Independent formalization, Mathlib only. The block estimate compares `1/p` with `(log p)/(p · k log 2)` using `log p ≥ k log 2` on `(2^k, 2^(k+1)]`, and bounds the block log-mass by Chebyshev's theta at `2^(k+1)` via Mathlib's `Chebyshev.theta_le_log4_mul_x`. The logarithmic companion bound compares the prime reciprocal sum with the harmonic sum and uses `harmonic_le_one_add_log`. Summing the block estimate over the `log_2 N` blocks is the standard route to the Mertens-type `O(log log N)` bound; this module packages the block estimate and the `1 + log (N+1)` bound, and the dyadic summation is a separate step.
- **Model and harness.** DeepSeek-V4.1-Flash driving a WorkBuddy agent (harness `codebuddy`) assisted the formalization; the pinned Lean 4.36.0 compiler and the declaration axiom audit provide the verification evidence.
