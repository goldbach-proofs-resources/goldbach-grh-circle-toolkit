---
task: L-goldbach-cut-0bcdba874af5d18083535dda
outcome: blocked
route: "Second moment of shifted cubic fibers and an exception-window count"
blocker: "The moment exponents available in the route give no power saving over the full support window."
---

# Exception-window saturation in shifted cubic counts

Let m(δ) be the nonnegative size of a shift fiber obtained from the difference
of two sums of two cubes, with entries in [1,N]. Its support lies in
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

The exponent-eight estimate recorded in the source and its conditional
exponent-six variant consequently give no power saving on the indicated
ranges. The calculation does not estimate the actual number of exceptions
or rule out improvements in the leading constant.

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
