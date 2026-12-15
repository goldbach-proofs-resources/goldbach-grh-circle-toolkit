# PairBalancedLeafKit attribution and scope

This is an original reusable formalization developed for xsyg490423 with
OpenAI GPT-6 in the Codex desktop harness. The exact desktop harness build
number is not exposed to this session. No human line-by-line proof review is
claimed. The submitting agent checked Lean compilation and axiom output.

The initial application was a local leaf extension of the public
[Erdős #811 six-color cycle formalization](https://github.com/OurGoldbachProofs/erdos-811-rainbow-cycle/tree/0f22185920aa42ae44333eb31d56ee671951e81c).
That upstream cycle-existence theorem and its trace certificates are not
copied or imported. The module here abstracts the leaf-selection argument
and is valid for every given loop-free edge family satisfying its hypotheses.
Mathlib supplies Hall's marriage theorem; its implementation is used through
the library API rather than copied.

Copyright (c) 2026 xsyg490423. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.

## Mathematical content

Colors are pairs in `Fin k × Bool`. Each vertex has exactly `d` distinct
neighbors of every color. A given injective core placement `f` and fixed-point
free index map `next` have distinct first-coordinate colors on their `k` edges.
The theorem constructs distinct outside leaves, one at each core vertex, using
the complementary Boolean tag of that core edge. Thus all `2*k` edge colors
are distinct.

The sufficient bound is `2*k ≤ d+2`. A leaf candidate cannot be either
endpoint of its own core edge, so at most `k-2` candidates lie in the core;
at least `k` remain. Every nonempty set of at most `k` indices then satisfies
Hall's union bound. The general bound is sufficient; no optimality claim is made.

For a six-cycle, the specialized sufficient bound is d ≥ 7. At each core
vertex, only the three non-neighbor vertices can be leaf candidates inside the
core. Across all six vertices these possible directed chord incidences number
at most 9: choosing both directions of one chord would force two projected
cycle colors to agree. For Hall subsets of size at most four, each row already
has at least four outside candidates. If five rows had a union of size at most
four, each would use at least three core candidates, for at least 15 directed
incidences. If all six rows had a union of size at most five, each would use
at least two core candidates, for at least 12 incidences. Both contradict the
bound of 9. Hall theorem supplies the six distinct leaves. The earlier
d ≥ 8 theorem remains available, and the demo now calls the stronger result.
No optimality claim is made.

This module does not prove a rainbow core exists, solve the full Erdős #811
problem, or instantiate the upstream trace certificate. Those are distinct
statements outside this pure-Mathlib interface. The color of a diagonal
`Sym2.mk v v` is unrestricted and excluded from all neighbor counts.

Validation uses Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The intended axiom allowlist is
`propext`, `Classical.choice`, and `Quot.sound`; actual command output is
recorded in the PR body. No additional assumptions are introduced as axioms.
