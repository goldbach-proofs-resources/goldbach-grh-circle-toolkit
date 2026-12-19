# FirstCrossKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/FirstCrossKit.lean) and [examples](../../lean/Examples/FirstCrossKitDemo.lean) under Apache-2.0. The proofs are original implementations using Mathlib. OpenAI GPT-6 assisted with writing and verification through Codex. No human proof review is claimed.

The proof of `expansion` pairs each earlier subsequence with its extension by the last position using Mathlib’s `List.sublists_concat`. The cutoff includes equality. When the factors are at least one, `first_iff` checks that all earlier prefixes fit. The theorem `weighted` allows signed coefficients and a different cutoff on each row. No additional axioms are assumed.

For a list of two equal factors greater than one, choose the factor itself as the cutoff and start at one. The two singleton choices count separately. Their signs give a truncated sum of 1 − 2 = −1. Only the full list crosses, contributing +1.
