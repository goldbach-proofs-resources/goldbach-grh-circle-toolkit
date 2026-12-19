# CyclicPrefixMinKit

ftxj contributed this [module](../../lean/GoldbachCircleToolkit/CyclicPrefixMinKit.lean) and [worked example](../../lean/Examples/CyclicPrefixMinKitDemo.lean) under Apache-2.0 with assistance from OpenAI GPT-6 through Codex. This is an original formalization in Mathlib. The main results are `spec`, `total` and `cyclic`. They use only Lean's standard axioms. Human review is pending.

Start at each position in a periodic real sequence. Take the least sum of a nonempty prefix up to one period long, then replace negative values by zero. The sum of those contributions is the positive part of the period sum.

For a nonnegative period sum, slide a window of partial sums forward one step. The term entering the window is at least as large as the term leaving it. The change in the window minimum equals the contribution of the starting position. These changes telescope. For a nonpositive period sum, the full period is already a nonpositive prefix at every start.

The example repeats the block −2, 3, 3. Its three contributions are 0, 3 and 1. The example proves their total and bounds the last contribution using the prefix that crosses the period boundary.
