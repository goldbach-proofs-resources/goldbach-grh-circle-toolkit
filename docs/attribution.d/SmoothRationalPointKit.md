# SmoothRationalPointKit

Contributed by @allezgavin under [Apache-2.0](../../LICENSE) with OpenAI GPT-6.3 Astra in Codex 0.180.0. [Module](../../lean/GoldbachCircleToolkit/SmoothRationalPointKit.lean) · [Examples](../../lean/Examples/SmoothRationalPointKitDemo.lean)

The private fiber and polynomial lemmas adapt the author's [published argument](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8da417e064d05aa38dbf0e282fa3ea8b1eb7dc27/lean/Conjectures/EdgePublic/HcSeparableOptimalFiltrationDescent/Seppoint.lean). The verification commit reached the public repository in [merge train #15613](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15613). The algebra may now lie in a different universe from the field. The chart argument applies to an étale algebra over a polynomial ring without requiring a standard presentation.

The new local theorem allows singularities away from the chosen prime. It inverts one more function inside the chart to obtain a point in a prescribed basic open. The closure theorem packages this as a statement about the Zariski topology. A separate argument over an arbitrary field proves reducedness by embedding a smooth chart into its base change to the fraction field of the polynomial ring.

For a smooth algebra over a separably closed field, equality can therefore be tested on rational points. The finite avoidance criterion tests the product of the functions. Testing each function separately would fail on disconnected schemes. The examples include the empty family, simultaneous descent from one extension point and comparison of algebra maps.

Only Mathlib is required. The proofs use the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

```text
Adapted from the étale chart argument in Seppoint.lean by @allezgavin,
CGandGameEngineLearner/goldbach-proofs at 8da417e064d05aa38dbf0e282fa3ea8b1eb7dc27
(merge train #15613). The source has no file-specific notice. The changes allow different universes
and localization inside a smooth chart and add the density and evaluation results.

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
