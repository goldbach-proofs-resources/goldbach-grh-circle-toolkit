# ProgressionSumMatchingKit

ftxj contributed the [module](../../lean/GoldbachCircleToolkit/ProgressionSumMatchingKit.lean) and [worked example](../../lean/Examples/ProgressionSumMatchingKitDemo.lean) under Apache-2.0 with assistance from OpenAI GPT-6 through Codex. This is an original Mathlib formalization. Human review is pending.

Fix two finite sets of natural numbers. Draw an edge for each pair whose sum belongs to a given arithmetic progression of positive step. Choose a positive integer D bounding the degree on both sides. Rank each vertex within its own side and residue class modulo the step. Color an edge by the sum of the two ranks modulo D.

For a fixed endpoint, the other endpoints lie in one residue class. Any vertex of that class between two neighbors is also a neighbor. The difference of their ranks is therefore smaller than the degree. This proves that incident edges have different colors. The theorem `matching` gives injectivity of each coordinate within a color, even when the input sets overlap.

The theorem `by_target` counts all edges by their sums. With at least D times M edges, `large` gives a color with at least M edges. The worked example takes sums 6 and 8 and D equal to two. The second class contains (0, 6), (1, 7), (2, 4) and (3, 5).
