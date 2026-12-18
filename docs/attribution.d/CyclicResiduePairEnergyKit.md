# Cyclic residue pair energy

Author: hongwei-2026, with OpenAI Codex assistance. The exact model version was
not available in the execution context. Released under Apache-2.0.

[Module](../../lean/GoldbachCircleToolkit/CyclicResiduePairEnergyKit.lean) ·
[Examples](../../lean/Examples/CyclicResiduePairEnergyKitDemo.lean)

This is a standalone formalization of elementary finite counting, cyclic
group scaling and the inequality `2|ab| <= a^2+b^2`. It makes no claim of
mathematical novelty and has no analytic or prime-distribution premise.
The proof uses Mathlib's `ZMod.valMinAbs`, additive quotient maps and finite
sum/counting lemmas. No third-party proof source was copied.

For a positive modulus `M`, put `g=gcd(j,M)`. The module proves the exact
equivalence between the centered residue conditions

    |j*(t-q)|_M <= H
    |(j/g)*(t-q)|_(M/g) <= floor(H/g).

It then bounds the corresponding weighted pair sum by

    (floor(Q/(M/g))+1)*(2*floor(H/g)+1) * sum_(q=1..Q) f(q)^2.

The multiplier need not be coprime to `M`, and may be zero. A signed variant
allows any additional pair selector: it proves an independent absolute bound
for that selected sum, rather than restricting a bound on a signed total.
The example `M=12`, `j=8`, `H=3` gives the coefficient `floor(Q/3)+1`.

These are complete finite arithmetic tools. They do not assert cancellation
on the complementary residue region, a prime-pair asymptotic, or a solution
of a Goldbach research task.
