# RankedRecursionKit

Expand weighted recurrences over a semiring on finitely branching graphs and recover a solution locally when natural ranks strictly decrease along edges.

[Lean module](../../lean/GoldbachCircleToolkit/RankedRecursionKit.lean) · [Worked example](../../lean/Examples/RankedRecursionKitDemo.lean)

For an equation f = g + P f, define P with `pull` from finite child sets
and left edge weights. The semiring may be noncommutative.
`expand` retains Pⁿ f as an exact remainder at any depth.
A decreasing rank makes that remainder vanish at a vertex x as soon
as n exceeds its rank. Use `expand_rank` for the resulting finite sum
or `expand_leaves` to replace the source at leaves by prescribed data.

`recover` iterates the affine update from arbitrary initial data.
The demo identifies this iteration with the path sum including boundary
values. A solution is assumed in both formulas. There is no global
finite depth assumption or convergence argument.

## Attribution

The method is repeated substitution with local nilpotence proved by induction on depth.

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
