# FinitePackingKit

## Scope

The [module](../../lean/GoldbachCircleToolkit/FinitePackingKit.lean) treats two finite packing estimates. Its only dependency is Mathlib.

* `exists_partition_with_tail_bounds` tries the first capacity, then the second, and keeps all remaining items in a third list. For each position, subtract the sum of all subsequent weights from the current weight multiplied by \(c\). The maximum of zero and these differences is `tailExcess v c xs`. If any item misses the first list, \(c=1\) bounds the unused space there. If any item misses both, \(c=2\) bounds their combined unused space. Weights are real, capacities are nonnegative, and no sorting is required.
* `sum_lengths_le_of_ordered` bounds the total length of finitely many intervals in \([a,b]\) by \(b-a\). The right endpoint of each interval must lie at or before the left endpoint of every later interval. Equality at endpoints is allowed.

The [example](../../lean/Examples/FinitePackingKitDemo.lean) uses the index order for the geometric estimate and a possibly different list order for the greedy step. A strict margin above the length bound plus the tail excess ensures that the remainder is empty.

## Provenance

**Adapted** from @vege114514's [verified contribution](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea9979e591f37e44d600f4aecd85e29d1fb0379c) in [Goldbach-Proofs PR #11384](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11384), released under [Apache-2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea9979e591f37e44d600f4aecd85e29d1fb0379c/LICENSE).

* [TailBalance.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea9979e591f37e44d600f4aecd85e29d1fb0379c/lean/Conjectures/Goldbach/SynthTwf5over8CompressedWindowParityReduction/TailBalance.lean#L13-L15) defines the excess. [The greedy proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea9979e591f37e44d600f4aecd85e29d1fb0379c/lean/Conjectures/Goldbach/SynthTwf5over8CompressedWindowParityReduction/TailBalance.lean#L76-L124) uses the sum of a mapped list via a project-specific helper. The adaptation writes those sums directly and puts the remainder last in the permutation.
* [Regular.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea9979e591f37e44d600f4aecd85e29d1fb0379c/lean/Conjectures/Goldbach/SynthTwf5over8CompressedWindowParityReduction/Regular.lean#L16-L31) proves the length bound for natural number indices. The adaptation works over any linear order. The combined application in the example is new.

The cited files carry no separate copyright notices. The adapted module and example are distributed under the repository's [Apache License 2.0](../../LICENSE). They require no additional axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

Developed with gpt-6 in codex 0.177.1.

```
Copyright 2026 vege114514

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
