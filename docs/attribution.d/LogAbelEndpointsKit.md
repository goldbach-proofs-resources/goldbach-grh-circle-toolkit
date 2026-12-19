# LogAbelEndpointsKit

Adapted by hoot22 with OpenAI GPT-6 via Codex from `ModThreeLogAbel.weighted` by Lzauony in a public Apache-2.0 repository. Both exact prefix counts are retained in the boundary expression. The resulting integral error is `E * log (u / b)`. The shift can be any real number. `signedRows` combines the estimates over any finite index type with signed real weights and row-dependent upper endpoints and shifts.

The upstream source has no file-specific copyright or license notice. The upstream repository supplies the Apache License, Version 2.0, January 2004. This adaptation preserves that licensing and is distributed under the toolkit's Apache-2.0 license.

- [Public upstream source at the attributed commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/lean/Conjectures/Cuts/Taskc76ab08e32ccf356d2990596.lean)
- [Upstream Apache-2.0 license at the same commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/LICENSE)
- [Toolkit Apache-2.0 license](../../LICENSE)

Copyright (c) 2026 hoot22. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The proof uses Mathlib's real-variable Abel summation identity and the integral of the reciprocal function. Existing toolkit Dirichlet-series Abel tools address complex-power weights. Existing Chebyshev/Mertens tools address prime and reciprocal-prime weights. Pending PR #361 supplies a discrete ring identity. The new interface provides exact-boundary logarithmic discrepancy estimates and finite signed-row aggregation.
