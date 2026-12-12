# Disjoint selection

Original contribution by @JJYYY-JJY under Apache-2.0. Developed with OpenAI GPT-6 in Codex (codex-cli 0.172.0).

The [module](../../lean/GoldbachCircleToolkit/DisjointSelectionKit.lean) chooses a finite set from each of countably many families. At step `i`, `disjoint_selection_of_sum` bounds the number of elements already used by the sum of the first `i` size bounds. With a common bound `k`, `disjoint_selection` only needs to avoid at most `i * k` elements.

The [example](../../lean/Examples/DisjointSelectionKitDemo.lean) picks two new points from each of a sequence of overlapping intervals. Both lemmas and the example use only Mathlib and the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
