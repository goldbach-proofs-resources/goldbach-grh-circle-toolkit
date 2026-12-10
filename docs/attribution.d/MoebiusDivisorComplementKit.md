# Attribution: MoebiusDivisorComplementKit

- Contributor: [hongwei-2026](https://github.com/hongwei-2026).
- Copyright (c) 2026 hongwei-2026. Released under the Apache 2.0 license.
- The elementary squarefree Moebius-complement calculation is **adapted** from
  [MobiusComplementaryCutoffs at c2321e4](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c2321e47738ca1f0980e34e7055bc75dba82180e/lean/Conjectures/Goldbach/MobiusComplementaryCutoffs.lean).
  Its source SHA-256 is
  `51a23708472f3fdea8875e25bd79d7e9759e464ff5b2f23bface2193c446a843`.
  The source's full provenance notice is retained here and in the module header:

  > Adapted from the reference proof published in the fork sxrzh/goldbach-proofs, research/reference-proofs/L_goldbach_mobius_complementary_cutoffs.lean (Apache-2.0), which proves the identical statement; the task source is the Mathlib VonMangoldt module. Self-contained here under the assigned module name.

  The reference to an identical statement belongs to the quoted upstream notice.
  The present module has a different, generic interface and preserves the
  upstream attribution to sxrzh/goldbach-proofs.
- Additional development here: weights in any commutative ring, arbitrary
  decidable predicates on divisors, a radical restriction for every nonzero
  natural input, and a strict integer cutoff expressed as `k * (D + 1) <= rad(n)`.
  The whole input need not be squarefree; its radical is squarefree.
- Mathematical dependencies are existing Mathlib results: squarefree divisors
  divide the product of the distinct prime factors; Moebius is multiplicative
  on coprime factors and has square one on squarefree inputs; and
  `Nat.sum_div_divisors` permutes a divisor sum by complementation.
- Relationship to
  [ComplementaryDivisorSumKit](../../lean/GoldbachCircleToolkit/ComplementaryDivisorSumKit.lean):
  that module switches factor-pair sums over intervals with arbitrary additive
  weights. This module supplies Moebius parity and radical reduction, so it
  does not duplicate or replace its interval/Fubini theorem.
- The [example](../../lean/Examples/MoebiusDivisorComplementKitDemo.lean) uses
  arbitrary complex weights on the nonsquarefree input 12, whose radical is 6.
  The input zero is excluded from the radical-complement interface.
- Scope: exact finite arithmetic identities. No analytic cancellation bound,
  moment saving, or unproved conjecture is asserted. The public module contains
  no task-specific proof or Fourier specialization.
- Generated with OpenAI Codex. Formal validation uses Lean 4.36.0 and Mathlib
  revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
