# GaussianJacobiKit

Contributed by @dhw1225 under Apache-2.0. The formalization and example
were written with OpenAI GPT-6 in Codex. The only dependency is Mathlib.

An odd Gaussian prime is normalized by making its real part odd. For a split prime, a dot product computes the ordinary Jacobi symbol. The sum of the squares of that dot product and the determinant is the product of the two norms. Applying rational reciprocity to the dot product gives the exchange law. The two supplementary laws then give a character of period `8 * D` on odd inputs. The local notation `sym p x` puts the denominator first.

The example uses `1 + 2i` to show that `3 + 2i` has no square root at any odd Gaussian prime in the specified residue class.
