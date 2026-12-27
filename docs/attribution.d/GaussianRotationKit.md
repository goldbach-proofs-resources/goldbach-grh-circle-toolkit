# GaussianRotationKit

Contributed by @dhw1225 under Apache-2.0. The formalization and example
were written with OpenAI GPT-6 in Codex. The only dependency is Mathlib.

The lattice consists of pairs satisfying `d ∣ x - t*y`. Gaussian division produces a short vector. Multiplication by the formal square root of `D` supplies an independent second vector. Reducing an initial representative with respect to both vectors controls the complementary factor in the norm. Recording the images of two basis elements modulo that factor proves the principal power result. The same exponent bound works for all split moduli with the given `S` and `D`.

The example produces arbitrarily large exponents with representatives congruent to the identity when roots are available to all precisions.
