# SignedLevelSetKit

ftxj contributed this [module](../../lean/GoldbachCircleToolkit/SignedLevelSetKit.lean) and [worked example](../../lean/Examples/SignedLevelSetKitDemo.lean) under Apache-2.0. OpenAI GPT-6 assisted through Codex. The proofs were written for Mathlib. Human review is pending.

For an observation of height u and score z between −1 and 1, consider its contribution −u z. At each height threshold retain the entire upper level set, including ties. Within that set count scores at most −s and subtract the number at least s. An affine upper bound on this difference gives an upper bound on the total weighted contribution.

The proof uses finite induction on the observations. It first removes a common height, then repeats on a smaller set. Applying this argument to the absolute scores above a cutoff and then to the heights proves the result with real thresholds. Only the observed levels and upper endpoints need to be checked.

The demo gives heights 3, 1, 1 to scores −1, −1, 1. The two entries of equal height always cancel. An excess of at most one at every tested pair of levels gives a sharp upper bound of three.
