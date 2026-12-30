# A reweighting obstruction for odd boundary multipliers in Z[√26]

**Task** L-goldbach-agoc-real-zsqrt-twentysix-tp-prime-binary-conjecture

**Status** Research note and limitation of an inference from distribution estimates. The original prime-element representation question remains open. The accompanying project discussion gives context for the analytic estimates used as inputs. [Goldbach discussion 11687](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11687)

## Coordinate calculation

Write w = 26 + 5√26 and V(j,d) = w(j − d/√26). This integer change of coordinates has determinant −1. Its inverse sends (a,b) to (a−5b, 5a−26b), and the norm is 26j²−d². At a target hw with h odd, the summands have opposite row indices and opposite j parities. The conclusion concerns a compact window inside the totally positive cone, with both summand norms comparable to X².

## Reweighting and distribution

Let f be a nonnegative smoothed prime-norm weight supported in a box of side O(X), with supremum bounded by a fixed power of log X. Choose independent uniform signs ε_r and multiply f(V(j,d)) by 1 + ε_|d| (−1)^j. Thus each row pair retains only one parity, and all odd boundary convolutions of the modified weight vanish.

For an ideal modulus of norm n≤X, points in one residue class are separated by ≫√n. The box contains O(X²/n) points of a given class, and each pair of lines d=±r contains O(X/√n). Grouping the change of weight by sign gives a variance bound O(X³ n^(−3/2)) times a fixed power of log X. Hoeffding's inequality and a union bound over the polynomially many classes therefore give a total weighted discrepancy of X^(7/4+o(1)) over n≤X. The ideal divisor moment used here follows from the quadratic splitting bound of at most τ(n) ideals of norm n, with each ideal divisor count bounded by τ(n)².

With n=1 the same estimate applies to complex additive twists, using real and imaginary parts. A polynomial grid on the frequency torus and the derivative bound extend the normalized estimate X^(−1/2+o(1)) to all frequencies. Parseval then bounds the X²-scaled squared L² change in the Fourier convolution by X^(−1+o(1)).

## Keeping unit and conjugation symmetries

For each prime norm p, collect the distinct labels |d| of totally positive representatives with 0<j≤√p exp(√log p). For any fixed p and |d| the positive j is unique. Give every representative of norm p the product of the factors 1+ε_|d|(−1)^j over that set. Distinct labels have independent signs, so the mean multiplier is one. Any compact norm window as above is covered for large X. When two representatives sum to an odd boundary target, the shared label still makes the product vanish.

The representatives of a prime norm fall into at most two orbits under totally positive units, exchanged by conjugation when both occur. The cutoff allows O(√log X) powers of the fundamental unit for points in the fixed window. A given label thus restricts the point to O(√log X) lines. The product of the factors is bounded by exp(O(√log X)). Bounded differences therefore gives the same discrepancy exponents up to X^o(1). The estimates are relative to the original weight and do not require a prime distribution theorem to construct the perturbation.

## Scope

These constructions identify information lost in linear ideal-modulus averages, Fourier approximation, and global convolution error. The norm-dependent weights preserve unit and conjugation symmetries but can correlate across distinct norms that share a label. In particular the argument does not transfer the original prime-ideal convolution identities to the modified sequence. Extending the analysis to exact arithmetic correlations, or to representations near the boundary of the positive cone, requires additional work.
