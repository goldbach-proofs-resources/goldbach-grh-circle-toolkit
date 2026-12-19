# BlaschkeEnvelopeKit

Build a nonnegative trigonometric majorant with simultaneous bandwidth, absolute Fourier mass and mean control.

[Lean module](../../lean/GoldbachCircleToolkit/BlaschkeEnvelopeKit.lean) · [Worked examples](../../lean/Examples/BlaschkeEnvelopeKitDemo.lean)

`envelope` takes a normalized Fourier budget, real roots below the threshold,
positive weights, tangent coverage and exponential moment bounds at the given
slopes. It produces the majorant at all sufficiently large lengths. The
explicit mean exponent yields decay when positive. `TrigCost.collect`
identifies the mean with the zero Fourier mode and merges repeated frequencies.

For $T_L=L^{-1}\sum_{i<L}\cos(2\pi 3^i x)$, two roots $\pm1/4$ of weight
$1/10$ and threshold $1/2$, `Example.all_lengths` proves for **every** $L\ge1$
$$
P_L\ge {\bf1}_{T_L\ge1/2},\quad
B(P_L)\le 2 L^2 3^{L-1},\quad
\|\widehat P_L\|_1\le (441/4)(L^2+1)^2 e^{0.1658228076604 L},\quad
\int P_L\le (1339/2)e^{-0.1114360645636 L}.
$$
The degree-$L^2$ Taylor proof starts at 20. For shorter lengths the constant
one works and the bound can be uninformative. This instance checks the
moments inside Lean using [CosineTransferKit](CosineTransferKit.md).
The two exterior rates are bounded by 1.0808211783893. The final estimate
uses the weaker 1.1 since the central tangent determines the decay.
`Example.ternary_tail` in the demo integrates the majorant on the event.

Finite Blaschke products, Cauchy estimates, tangent inequalities and
positive transfer operators are classical. The contribution combines their
budgets, including rounding, the outer radius and short lengths. The
[original report](../../research_handoff/reports/blaschke_envelope.md)
describes the separate parameter checker. Its implementation is outside Lean.

## Attribution

ZanyDReam, Apache-2.0. OpenAI Codex (GPT-6 family) assisted with
implementation, examples and verification. The code uses Mathlib and the
toolkit imports in the catalog. No external PaperLib source was imported or
copied. No claim of mathematical priority or independent human review.
