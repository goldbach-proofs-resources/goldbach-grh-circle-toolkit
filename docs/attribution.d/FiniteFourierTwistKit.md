# Multiplicative twists of finite Fourier polynomials

Contributed by @allezgavin. The proofs were written independently in Lean 4.36.0 using OpenAI GPT-6 with Codex 0.178.0. Released under Apache-2.0.

For a finite polynomial `F`, the identity `F_mul` expresses `F a N (u * z)` using the prefixes at `u`. The proof uses induction on the length. The second identity, `F_mul_sub`, combines this formula with Mathlib's finite geometric sum to factor the difference through `z - 1`. Both statements hold over any commutative ring, including when `z = 1` or the sum is empty. Neither proof requires additional axioms.

[Module](../../lean/GoldbachCircleToolkit/FiniteFourierTwistKit.lean) · [Example with z raised to N equal to one](../../lean/Examples/FiniteFourierTwistKitDemo.lean)
