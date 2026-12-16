# DegreeFourLeafExtension attribution and scope

This contribution adapts and consolidates the original verified proof authored
by xsyg490423 in the fixed source commit
[fa5012f](https://github.com/xsyg490423/erdos811-rainbow-leaf-extension/commit/fa5012ff8cba74e176f179c762b048ac1e79cee9).
The source proof was split across finite-counting, Hall, geometry, averaging,
and assembly modules. This toolkit version places their dependency closure in
one reusable Pure-Mathlib module and adds a compiled example. The proof uses
Mathlib's Hall marriage theorem and finite permutation/counting APIs; no
third-party proof source is copied.

Copyright (c) 2026 xsyg490423. All rights reserved. Released under Apache 2.0
as described in the repository LICENSE.

## Mathematical scope

For an exactly balanced coloring c : Sym2 V → Fin 6 × Bool with four
neighbors of every paired color at every vertex, and a given six-cycle whose
six projected palette colors are distinct, the theorem reassigns the six
complementary colors and finds six distinct outside leaves. Together, the
cycle and leaf edges have twelve pairwise-distinct paired colors. The core
cycle is an explicit hypothesis: this module does not prove its existence or
claim an unconditional solution of Erdős #811.

The score argument averages over all 720 permutations. Each cell is selected
120 times, while each compatible pair is selected 24 times. A cross-row
overlap bound of 24 yields a permutation of score at most 24. Every Hall
obstruction has score at least 25, so Hall's theorem supplies the six leaves.

The implementation was generated with OpenAI GPT-6 in the Codex desktop
harness. The exact harness build is not exposed. Lean compilation, the
standard-axiom audit, and kernel replay are recorded in the source commit's
verification artifacts; no human line-by-line proof review is claimed.
