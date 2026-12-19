# CosineTransferKit

Certify two-sided exponential moments of expanding circle maps from a positive trigonometric weight and a full Fourier residual.

[Lean module](../../lean/GoldbachCircleToolkit/CosineTransferKit.lean) · [Worked examples](../../lean/Examples/CosineTransferKitDemo.lean)

For integer base $b\ge2$ the operator averages over $b$ inverse branches.
A continuous one-periodic potential and a weight of mean one give
both finite-length inequalities via `moment_bounds`. One-sided applications
can use `moment_upper` alone. Keep the two weight prefactors even at small lengths.

For a finite symmetric rational spectrum of absolute mass at most two, use
`moment_bounds_of_spectrum`. The caller supplies the finite certificate,
including the budget `checkCost` and the strict inequality `fluct W < 1`.
The residual uses all frequencies after sampling, including modes outside
the weight support. `HighMode.high_residual` demonstrates why truncating
to that support would fail. Taylor remainders and integration over $(0,1]$
are both part of the proof.

`Dense.certified` checks the base-three two-harmonic case by integer
recurrences. `Dense.mixed_one` and `Dense.mixed_two` prove finite-length
bounds for $\cos(2\pi x)/3-\cos(4\pi x)/10$ and its double. They require
no oracle or numerical premise. The kernel checks the integer witnesses.
Candidate search and input parsing are outside these statements.

The transfer comparison, geometric sum and exponential remainder are
classical. The private root average is adapted from the author's
[GridAliasBudgetKit](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/831)
(copyright 2026 ZanyDReam, Apache-2.0). This module can build before that
submission lands. The finite-spectrum proof and concrete integer checks
are shared by the transfer, open-interval and majorant examples.

## Attribution

ZanyDReam, Apache-2.0. OpenAI Codex (GPT-6 family) assisted with
implementation, examples and verification. The code uses Mathlib and the
toolkit imports in the catalog. No external PaperLib source was imported or
copied. No claim of mathematical priority or independent human review.
