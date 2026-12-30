# DominatedMeasureExtensionKit

Contributed by @allezgavin under [Apache-2.0](../../LICENSE) with OpenAI GPT-6.3 Astra in Codex 0.180.0. [Module](../../lean/GoldbachCircleToolkit/DominatedMeasureExtensionKit.lean) · [Examples](../../lean/Examples/DominatedMeasureExtensionKitDemo.lean)

The positive extension and cutoff arguments adapt the author's [public proof in Resolve.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f02dbc6195f3a3ba3c3965ed3fefb9f68a59a167/lean/Conjectures/TriangleLogSaving/Zl04/Resolve.lean), published through [merge train #15675](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15675). The original file credits the Mathlib authors named below and has no separate license header.

The new version accepts any linear evaluation map on a locally compact Hausdorff space. A strictly positive test and the relative tail estimate yield a countable compact exhaustion. For algebras, a single nonnegative test with compact sublevel sets suffices. Taking the sum of squares of the coordinates gives the Riesz–Haviland criterion on closed subsets of finite-dimensional real coordinate spaces.

The probability version proves that the polynomials whose squares have zero expectation are exactly the ones that vanish on the support. The examples derive the compact case for linear test families and a common zero for an arbitrary family of equations.

The only dependency is Mathlib. The proofs need no additional axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

```text
Adapted from Resolve.lean by @allezgavin at CGandGameEngineLearner/goldbach-proofs
commit f02dbc6195f3a3ba3c3965ed3fefb9f68a59a167 (merge train #15675).
This version permits arbitrary linear evaluations on a locally compact Hausdorff
space and adds the polynomial moment criterion with a support characterization.

Uses Mathlib's Riesz extension theorem (Yury Kudryashov and Frédéric Dupuis)
and the real Riesz–Markov–Kakutani representation theorem (Yoh Tanimoto and Oliver Butterley).

Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
```
