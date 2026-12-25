# DirectedWeightedSchurKit

Original Lean formalization for @hongwei-2026, released under Apache-2.0.
Developed with AI assistance from Warp, powered by gpt-6.1-sol. No external
proof code was copied or adapted. The argument uses the classical weighted
Young inequality and finite Schur estimate; no new general inequality or
human mathematical review is claimed.

The [module](../../lean/GoldbachCircleToolkit/DirectedWeightedSchurKit.lean)
keeps the row and column degree bounds of a finite directed relation separate.
With row degree at most A*e(i) and column degree at most B*e(j), it bounds
2*t times the directed absolute mass by (A+t^2*B) times the weighted square
energy. Taking A=K*C, B=K and t=sqrt(C), then adjoining the transpose, gives
coefficient 2*K*sqrt(C). The relation and signed coefficient are arbitrary.
The application must prove the degree estimates.

The [examples](../../lean/Examples/DirectedWeightedSchurKitDemo.lean) show
the improvement from degree bounds 100*K and K to coefficient 20*K, and
a symbolic squared degree ratio. This tool supplies an absolute mass bound,
not an arithmetic cancellation estimate.

Only Mathlib is imported, with Lean 4.36.0. The allowed axioms are propext,
Classical.choice and Quot.sound. Compilation, declaration-level audits and
repository checks are recorded in the associated pull request.
