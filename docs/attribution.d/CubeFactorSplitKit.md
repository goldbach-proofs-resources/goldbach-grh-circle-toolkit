# CubeFactorSplitKit

ftxj contributed the [Lean module](../../lean/GoldbachCircleToolkit/CubeFactorSplitKit.lean) and [worked examples](../../lean/Examples/CubeFactorSplitKitDemo.lean) under Apache-2.0. OpenAI GPT-6 assisted with implementation and verification through Codex. No human proof review is claimed.

The proofs use Mathlib’s least prime factor lemmas. For a composite below `N`, if the least prime factor has cube greater than `N`, a composite cofactor would force the product to exceed `N`. The two prime factors are then unique in nondecreasing order, including the case of a square.

For triples, each eligible position appears first in exactly two of the six orders. Counting by position preserves the normalization even when entries coincide. For `(3, 3, 5)` at `N = 64`, four orders receive weight `1 / 4` each and two receive zero.
