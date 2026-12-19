# RosserPackingReserveKit

ftxj contributed the [reserve bounds](../../lean/GoldbachCircleToolkit/RosserPackingReserveKit.lean) and [worked examples](../../lean/Examples/RosserPackingReserveKitDemo.lean) under Apache-2.0. OpenAI GPT-6 assisted with the implementation and checks through Codex. No human proof review is claimed.

The new proofs use the weighted lists, alternating tests and partition theorem of Asaiuta’s [RosserPackingKit](../../lean/GoldbachCircleToolkit/RosserPackingKit.lean) through its public API. See the [original attribution](RosserPackingKit.md) and [contribution record](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/583). The extension introduces no additional axioms.

For an unchecked position, a short prefix can be bounded by the item cap. Farther into the list, monotonicity and the preceding checked position give a stronger bound on the current weight. Combining the two estimates reduces the sufficient reserve in some instances. With even positions checked at level 30, the list of weights 7, 7, 7, 3 admits a cubic certificate at level 35. The earlier uniform reserve rule at the same level and item cap gives 37. These are sufficient bounds for a fixed order.
