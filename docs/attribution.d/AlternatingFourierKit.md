# AlternatingFourierKit

For a finite additive abelian group G and an alternating bicharacter b, let H(x,y) = b(x,y). Character orthogonality gives H²(x,z) = |G| when x − z belongs to the radical and zero otherwise. Hence H³ = |G| |rad b| H even for a degenerate pairing. To deduce H² = |G| I use the additional trivial-radical hypothesis.

These are standard finite Fourier identities. The contribution is their direct Lean formulation with the radical retained through the matrix calculation. `planeSquareDemo` verifies the determinant sign on the binary plane, including nondegeneracy.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
