---
task: L-goldbach-cut-0bcdba874af5d18083535dda
outcome: blocked
route: "Second moment of shifted cubic fibers and an exception-window count"
blocker: "Hua gives a power saving for fixed positive eta. The moment method leaves the threshold N and the pointwise bound unresolved."
---

# Exception-window saturation in shifted cubic counts

Let m(δ) count ordered quadruples in a set s ⊆ [1,N] with
a³+b³−c³−d³=δ, subject to cross-disjointness between the two pairs.
In particular it is bounded by the unrestricted ordered count. Its support lies in
[−2N³,2N³]. Assume uniformly that its second moment is at most C N^κ,
including the contribution at shift zero when the fiber definition includes it.

For η≥0, every exceptional fiber of size at least N^(1+η) contributes at
least N^(2+2η) to that moment. The exceptional count is bounded by the smaller
of 4N³+1 and C N^(κ−2−2η). The exponent obtained in this way is
min(3,κ−2−2η), strictly below 3 exactly when κ<5+2η.

| Assumed κ | Range where the exponent remains 3 |
| --- | --- |
| 6 | 0≤η≤1/2 |
| 8 | 0≤η≤3/2 |

These two rows describe the estimates used in the linked research report.
The current toolkit provides a stronger unconditional input through
[`hua_cubic_eighth_moment`](../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean).
The unrestricted second moment counts ordered eight-tuples with equal
four-cube sums, by expanding the square and moving terms across the equality.
It bounds the second moment of m. Hua's bound with the subpower divisor cap
gives κ = 5 + ε for every ε > 0. For fixed η > 0, choose ε < 2η
to obtain an exceptional count O(N^(3−2η+ε)). At η = 0 this input
provides no power saving over the full support.

For s = [1,N], there are at least N(N−1)(N−2)(N−3) eligible ordered
quadruples. Their shifts occupy O(N³) labels, so Cauchy–Schwarz gives a
second moment Ω(N⁵). This rules out any uniform exponent κ < 5.

The finite-support and moment assumptions alone also give an exact ceiling.
If the support has at most W labels, the budget is B≥0, and the exceptional
threshold for integer counts is t≥1, the upper bound is
min(W,⌊B/t²⌋). In the class of arbitrary nonnegative integer sequences
subject to these assumptions it is achieved by assigning t to that many
labels and zero elsewhere. This is a sharpness example for the information
used by the estimate. It does not assert that a cubic fiber can realize that
sequence.

The pointwise divisor-weighted correlation in the underlying route asks
for a bound linear in the size of the input set, with the divisor count of
the fixed shift allowed as a factor to a fixed power. Limiting how many
fibers meet one window-scale threshold leaves the pointwise input unresolved.
A one-way reduction from a pointwise hypothesis does not show that the target
theorem implies that hypothesis.

The [public research report](https://github.com/tfdbwv565-hash/goldbach-proofs/blob/results-0bcdba874-en/research/notes/results-0bcdba874-conditional-closure-2026-12-05.md)
records the wider route. This note checks the support and second-moment
calculation on paper.

The initial handoff and this review revision were developed with OpenAI Codex assistance.
