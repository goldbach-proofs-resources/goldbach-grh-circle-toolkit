# Two-sided witnesses for cosine transfer operators

Use the [standard-library verifier](../tools/cosine_transfer_bounds.py) to bound every length of an exponential moment from a single positive trigonometric polynomial. The [Lean module](../../lean/GoldbachCircleToolkit/CosineTransferKit.lean) proves the transfer comparison and checks the mixed-sign example independently. Python proposes and checks candidate data. It makes no floating-point comparisons.

## A mixed-sign example

Run from the repository root.

~~~sh
python research_handoff/tools/cosine_transfer_bounds.py --self-test
python research_handoff/tools/cosine_transfer_bounds.py --base 3 --cos 1/3 -1/10
python research_handoff/tools/cosine_transfer_bounds.py --base 3 --cos 1/3 -1/10 --witness 1 -7023811369/1000000000000 -324191/50000000000 27867/1000000000000 -1/250000000000 0
~~~

The last command skips candidate search. Both certificate commands give the same rational output. In this example, rounding the lower rate down and the upper rate up gives 1.02687932953 and 1.02687932955. The two prefactors below must still be applied.

## Bound and normalization

On the circle with normalized Lebesgue measure, take an integer base $b\ge 2$ and
$V(x)=\sum_{j=1}^d a_j\cos(2\pi jx)$ with rational coefficients and $R=\sum |a_j|\le 2$.
For every integer $L\ge 0$, a successful check certifies

$$
\frac{\rho_-^L}{M}
\le \int_0^1 \exp\left(\sum_{i=0}^{L-1} V(b^i x)\right) dx
\le \frac{\rho_+^L}{m}.
$$

Here the JSON fields “lower_rate”, “upper_rate”, “weight_min”, “weight_max” are $\rho_-,\rho_+,m,M$ respectively.
The witness is $W(x)=1+2\sum_{k=1}^N w_k\cos(2\pi kx)$.
Set $M=1+2\sum_{k>0}|w_k|$, $m=2-M$. Check $m>0$, so $m\le W\le M$ and $\int W=1$.

Define the positive operator $Tf(y)=b^{-1}\sum_{bx=y}\exp(V(x))f(x)$.
Substitution on the inverse branches gives $\int g Tf=\int (g\circ b)\exp(V)f$, where $b$ in the composition denotes multiplication modulo one. Iterating gives the displayed moment as $\int T^L1$.

## Finite verification

Replace the exponential by its Taylor polynomial through degree $p$. Its uniform error is at most $8R^{p+1}/(p+1)!$, since $\exp(2)<8$. For instance, the series up to degree four sums to 7, and the tail from degree five is at most $(2^5/5!)/(1-1/3)$.

Convolve the Taylor polynomial's Fourier coefficients with those of $W$. Averaging over the inverse branches retains exactly frequencies divisible by $b$ and divides their indices by $b$. Call the resulting even real coefficient array $Z$. With $c=Z_0$ use

$$
r=\frac{2\sum_{k\ge1}|Z_k-cw_k|+8MR^{p+1}/(p+1)!}{m}.
$$

Both arrays are extended by zero to the larger support. Thus $|TW-cW|\le rm\le rW$ pointwise. Check $\rho_-=c-r>0$ and put $\rho_+=c+r$. Positivity gives $\rho_-^L W\le T^L W\le \rho_+^L W$. Use $W/M\le1\le W/m$ and integrate to obtain the claim.

The search uses truncated, rounded power iteration only to suggest a witness. Verification recomputes all frequencies with exact fractions. Failure to certify a candidate is inconclusive. The self-test includes out-of-band coefficients, unmatched witness frequencies, zero potential, invalid parameters and a mixed-sign example.
