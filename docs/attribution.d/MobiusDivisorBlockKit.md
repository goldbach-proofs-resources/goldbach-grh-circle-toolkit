# MobiusDivisorBlockKit

Formalization by hongwei-2026 with assistance from OpenAI gpt-6.1-sol. Released under the repository's Apache-2.0 license. This extracts elementary finite identities from the author's local work; it does not claim a new analytic cancellation theorem. Mathlib results are invoked through imports, with no copied third-party implementation.

For coprime positive integers s,t with s>1, a complete logarithmic divisor block equals μ(b)Λ(s) for b dividing t. The proof uses the standard identities μ * 1 = ε and μ * log = Λ, multiplicativity of μ, and the product formula for real logarithms.

The divisor-product reindexing is reused directly from DivisorFilterReindexKit.sum_divisors_mul_of_coprime, and quotient products use Mathlib's Nat.div_mul_div_comm. No duplicate declarations for those identities are introduced.

When Λ(s)=0, the truncated divisor sum over st is supported exactly on boundary blocks b dividing t with b≤Z<sb. For squarefree composite st and composite s, its complementary logarithmic tail is the negative boundary sum. The cutoff Z is arbitrary, including zero. No condition about a least prime factor is required.

Each partial block is also the negative sum over its omitted divisors. Its absolute value is bounded by the smaller of the included and omitted divisor populations times log(st). Twice that smaller population is at most the full divisor count. Summing only over boundary blocks gives the boundary-mass bound; if no block crosses the cutoff, cancellation is exact.

These statements retain their explicit coprimality and vanishing conditions. They supply pointwise finite bounds, not a logarithmic saving in a prime average, a full outer second moment, or a proof of Goldbach's conjecture.

The [module](../../lean/GoldbachCircleToolkit/MobiusDivisorBlockKit.lean) and [worked examples](../../lean/Examples/MobiusDivisorBlockKitDemo.lean) include a nonzero partial block and a comparison of the complementary populations.
