# SumProductMomentKit

Bound the mixed fourth moment of two finite systems whose products factor through labels determining coordinatewise sums and products. An upper frame bound on the labels incurs at most a factor of two per integral domain.

[Lean module](../../lean/GoldbachCircleToolkit/SumProductMomentKit.lean) · [Worked example](../../lean/Examples/SumProductMomentKitDemo.lean)

Use `sumProductBound` with two injective encodings into a finite
product of integral domains. The two index sets may differ. For each
ordered pair, supply a label, decoders for both tags and a factorization
of the product of the two measurement functions through the label.
With counting measure and squared operator bound C for label synthesis,
the estimate is C times 2 to the number of coordinates times the two
coefficient energies. No bound on C follows from the encodings alone.

`card_le_of_tags` works on a finite candidate set even over infinite
domains. `merged_bound` retains cancellation within each label when
one has more information than a cardinality bound. For orthogonal
label rows of common squared norm C, use `orthogonalBound`.
The example uses `product_orthogonal` for two additive systems on a
finite field of odd characteristic. For the parabola the two tags are
recovered from s = x + y and t = x² + y² via xy = (s² − t)/2.
This division requires the characteristic restriction in the example.

## Attribution

The proof uses the elementary quadratic root identity, finite Cauchy–Schwarz and the finite Parseval identity.

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports only Mathlib
and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
