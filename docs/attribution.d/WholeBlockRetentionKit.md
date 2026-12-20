# WholeBlockRetentionKit

Round a fractional dimension budget to whole blocks with a sharp loss factor for any integer number of spare dimensions.

[Lean module](../../lean/GoldbachCircleToolkit/WholeBlockRetentionKit.lean) · [Worked example](../../lean/Examples/WholeBlockRetentionKitDemo.lean)

Each block has an integer size d, a nonnegative per-unit value v,
and a real allocation x between 0 and d. If the sum of x is at most H,
`integer_budget` keeps whole blocks of total size at most H + r.
Their discarded value is at most (H+r+1)/(r+1) times the fractional
loss ∑(d-x)v. This remains valid at zero spare capacity. The selection
uses a strict threshold. The strict inequality and integrality are both
needed for the last unit of the size budget.

`single_block_sharp` proves equality for every feasible choice in a
one-block family of size H+r+1 with x=H. The example specializes the
guarantee to the original dimension. The result bounds the loss of
a feasible selection, without computing an optimal integer packing.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses strict threshold rounding and an extremal single-block example.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
