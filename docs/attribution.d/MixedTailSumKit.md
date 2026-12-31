# MixedTailSumKit

Contributed by @allezgavin under [Apache-2.0](../../LICENSE) with OpenAI GPT-6.3 Astra in Codex 0.180.0. [Lean source](../../lean/GoldbachCircleToolkit/MixedTailSumKit.lean) · [Examples](../../lean/Examples/MixedTailSumKitDemo.lean)

The argument adapts the threshold allocation from the author's published [Geo.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3a1f66270f028db4390d82f0a9c4fd6b3b027c93/lean/Conjectures/TriangleLogSaving/Wp02/Geo.lean). The kit allows arbitrary finite sample and index types, independent coefficients on the two terms of the tail bound and a different set of active indices at each sample.

The finite estimate uses the union bound. For a geometric weight, the index scale can be chosen geometrically as well. The examples give explicit constants for a weight of one eighth per step and a uniform estimate for a stopped dyadic sum with quadratic losses.

The only dependency is Mathlib.

```text
Adapted from Geo.lean by @allezgavin at CGandGameEngineLearner/goldbach-proofs
commit 3a1f66270f028db4390d82f0a9c4fd6b3b027c93.
This version treats arbitrary finite families with point-dependent support.
It tracks two independent tail coefficients, with different scaling for each,
and allows arbitrary summable geometric profiles.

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
