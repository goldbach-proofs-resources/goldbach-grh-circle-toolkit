# A fixed-norm row-shift obstruction in the square-root-26 coordinates

Let s=√26 and w=26+5s. Write V(j,d)=26j−5d+(5j−d)s=w(j−d/s). The inverse coordinates for coefficients a,b are j=a−5b and d=5a−26b. Their determinant is −1. The norm of V(j,d) is 26j²−d².

Suppose X≥10, X/2≤j≤51X/100, |d|≤2X, and p=26j²−d² is a rational prime. Let V(J,E) have the same norm, with integer J,E, 0<J≤2X and both real embeddings positive. Then J=j and E=±d.

In fact p≥5X²/2>26 and 0<j,J<p. Dividing the two norm equations modulo p gives (E/J)²=(d/j)², so jE≡δdJ (mod p) for δ in {1,−1}. Multiplying this congruence by δd and using d²≡26j² gives δdE≡26jJ. Consequently the quotient V(J,E)/V(j,δd) has integral coordinates
(26jJ−δdE)/p and (δdJ−jE)/p. Its norm is one and both embeddings are positive. Here V(j,δd) is totally positive because 26j²−d²>0 and j>0.

Positivity for V(J,E) gives |E|<sJ. The second coordinate of the quotient has magnitude at most (4+2·0.51·5.1)/2.5<4. If its absolute value is 1, 2 or 3 then its first coordinate squared must be 27, 105 or 235. None is a square. Thus the second coordinate is zero and positivity forces the quotient to be 1.

Now take two such input labels with distinct absolute rows. Any totally positive representatives of their respective norms that add to hw, where 0<h≤2X, have positive J coordinates with sum h, so the preceding argument applies to each. Their row coordinates would need to sum to zero, which distinct absolute rows exclude. This applies only within the specified norm window and does not exclude representations using other norms. The [earlier odd-boundary note](../attempts/2026-12-30-sqrt26-boundary-parity.md) concerns a reweighting and its analytic loss, while the present audit concerns changing representatives at fixed norms.
