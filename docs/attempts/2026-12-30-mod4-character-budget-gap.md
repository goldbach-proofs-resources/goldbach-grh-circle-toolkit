# Modulo-four character splitting and its error budget

For odd m and odd a, restrict a weighted sum to odd n congruent to a modulo m.
On this set the indicator of the narrower class modulo 4m equals
(1 + χ₄(a)χ₄(n))/2, where χ₄ is +1 on the class 1 modulo 4 and −1 on
the class 3 modulo 4. The two odd residue classes give the indicator modulo
4, and coprimality of m and 4 gives the class modulo 4m. Multiplying by an
arbitrary weight and summing yields the half-sum of the ordinary and signed
sums. Any corrections for the discarded even terms must be counted separately.

Suppose the ordinary and signed errors in this split are bounded by M and K
on a common scale. The triangle inequality bounds their combined error
by (M+K)/2. Using the handoff inputs M=10.7369 and T=7.4169, the budget
(M+K)/2≤T allows K≤2T−M=4.0969. Separate corrections would reduce the
allowance.

The upstream [candidate twisted-sum estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4cf1f4e7ce6bc29047b171ca9ca34feec41615d9/lean/Conjectures/TwinPrimes/ChenTailGrh.lean#L19509) requires 200≤log x,
among other hypotheses including primitivity and GRH. At x=10^12,
log x≈27.63. The formal coefficient 1.8(log x)^2 is about 1374.25,
or about 335 times the allowance. This is a comparison of expressions only.
The stated estimate has no application at that x.

A bound for |u+v| alone cannot replace the separate signed estimate. Taking
v=−u makes |u+v| vanish with |u| unrestricted. The missing step in this
particular budget is an independent estimate for the signed component at the
required scale, or a change in the error allocation. The budget calculation
and applicability check were carried out on paper.
