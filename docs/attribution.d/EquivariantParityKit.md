# EquivariantParityKit

Split the even part of a graded complex into the kernel of a coefficient operator and the odd part, compatibly with symmetries.

## How to use it

Import `GoldbachCircleToolkit.EquivariantParityKit` and open
`GoldbachCircleToolkit.EquivariantParity`. The [module](../../lean/GoldbachCircleToolkit/EquivariantParityKit.lean)
uses tuples of coefficient functions indexed by a family `ι r`. The space
`piece n K p` consists of tuples supported in parity `p` below the cutoff `n`
whose components lie in the prescribed subspaces `K r`.

* Use `bijOn_split` when the degree-raising and degree-lowering maps preserve
  the chosen spaces, square to zero, and satisfy the Cartan identity
  `b d + d b = C` on coefficients (at degree zero, `b d = C`).
  The map `splitMap` pairs the kernel projection of the degree-zero value
  with the tuple obtained by applying `d + b`.
* Use `split_act` with that same map for each coefficient endomorphism
  commuting with `C` and each coordinate reindexing fixing the chosen
  degree-zero index. The combined action must intertwine both differentials
  on `K`. The identity holds in the ambient space. For an action on the
  restricted pieces, check preservation of `K` too.

## Scope

Work over any field. For bijectivity, the zero degree has one index and
is unrestricted, `n` is positive, and `K n = ⊥`. The kernel and range of
`C` must be complementary. Positive-degree values must lie in its range.
This makes `(d + b)²` injective on the odd part. Finite dimensionality of
that part gives surjectivity there. A correction supported in degree zero
then realizes the prescribed kernel coordinate. No finite-dimensionality
hypothesis on the full coefficient space is needed.

If the kernel is given as a joint kernel, rewrite the first output factor
using that equality. The [example](../../lean/Examples/EquivariantParityKitDemo.lean)
`alternatingPairsDemo` constructs the maps for every positive even cutoff
and proves equivariance for every endomorphism commuting with `C`.

## Attribution

ZanyDReam generalized an independent Lean argument developed while studying
[the Casimir residue insertion problem](https://www.goldbach.tech/api/v1/tasks/L-langlands-bridges-casimir-residue-insertion-decomposition)
on the function-field research desk. The module isolates a conditional
linear-algebra result. Applications must establish the Cartan and range
conditions. The original problem was solved by a different submission.
No code was taken from that submission. No claim of mathematical priority is made.

The Mathlib dependencies are listed in the [catalog](../catalog.d/EquivariantParityKit.json).
Released under Apache-2.0. Assisted by OpenAI Codex (GPT-6) in Codex Desktop 26.1218.14179.0.
