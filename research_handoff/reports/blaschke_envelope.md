# Positive trigonometric majorants from Blaschke products

Given a tail event for a trigonometric polynomial, one often needs a small
constant Fourier coefficient **and** a bound on the sum of the absolute Fourier
coefficients. Squaring a truncated, normalized finite Blaschke product gives a
way to budget these two costs separately. The individual Fourier coefficients
may have either sign.

The [rational verifier](../tools/blaschke_envelope.py) checks a finite set of
inequalities for a family of cosine averages. The [Lean module](../../lean/GoldbachCircleToolkit/BlaschkeEnvelopeKit.lean)
proves the construction and the general asymptotic estimate. For the
ternary example it gives explicit prefactors at every positive length.

## A portable bound

Use normalized Lebesgue measure on the circle. Let $T_L$ be real trigonometric
polynomials of bandwidth $B_L$, with $\sum_h|\widehat T_L(h)|\le1$.
Fix a threshold $-1<s<1$, distinct real roots $-1<a<s$ and positive weights
$w_a$. Put
$$
 b_a(z)=\frac{z-a}{1-az},\qquad
 g(t)=\sum_a w_a\log|b_a(t)/b_a(s)|,\qquad
 c=-\sum_a w_a\log b_a(s).
$$
At a root take $g=-\infty$. Pick a point $t_i$ inside each interval cut out by
the roots in $[-1,1]$. Write $\lambda_i=g'(t_i)$. Assume that for each point
there is a bound
$$
 \int e^{L\lambda_i T_L}\le C_i\rho_i^L,\qquad
 d=\min_i\{\lambda_i t_i-g(t_i)-\log\rho_i\}.
$$
All parameters and prefactors are independent of $L$. For every sufficiently
large integer $L$, there is a real trigonometric polynomial $P_L$ satisfying
$$
 P_L\ge {\bf1}_{T_L\ge s},\qquad
 \operatorname{bandwidth}(P_L)\le 2 L^2 B_L,\qquad
 \widehat P_L(0)\ll e^{-dL},\qquad
 \sum_h|\widehat P_L(h)|\ll (L^2+1)^2 e^{cL}.
$$
A positive $d$ is needed for exponential decay. The last estimate retains its
polynomial factor. The program does not compute a starting length or the
implicit constants.

### Construction and proof

Let $R(z)=\prod_a (b_a(z)/b_a(s))^{\lceil w_a L/2\rceil}$ and let $A$ be its
Taylor polynomial at zero through degree $L^2$. Use $P_L=4 A(T_L)^2$.

1. On the unit circle, $|b_a|=1$. Cauchy's estimate bounds every coefficient of
   $A$ by $\exp(cL/2+O(1))$. The Fourier absolute sum is submultiplicative by
   convolution, giving the claimed cost. The bandwidth follows from the degree.
2. Choose a fixed radius $r>1$ below the modulus of every pole. On that circle
   $|R|\le e^{O(L)}$. The geometric tail bound on the closed unit disk is
   $e^{O(L)}r^{-L^2}/(r-1)$. Each normalized factor is real and at least one on
   $[s,1]$, since $b_a$ is increasing. Once the error is at most $1/2$, the
   square majorizes the indicator. It is everywhere nonnegative.
3. On $[-1,1]$, $|b_a|\le1$. Rounding the exponents upwards costs at most a
   fixed factor $\prod_a b_a(s)^{-2}$ in $|R|^2$. Thus
   $P_L\ll e^{Lg(T_L)}+e^{-\Omega(L^2)}$. On every root-free interval
   $$(\log|b_a(t)|)''=-1/(t-a)^2+a^2/(1-at)^2<0.$$
   This follows from $|t-a|\le |1-at|$ and $|a|<1$.
   Bound $g$ by its tangent on each interval and extend the integral of the
   resulting positive exponential to the full circle. The assumed moment
   bounds now give the mean estimate, including the endpoints by continuity.

## What the verifier checks

For integer $b\ge2$ use $T_L=L^{-1}\sum_{j=0}^{L-1}\cos(2\pi b^j x)$.
For each tangent the input supplies a real even Fourier witness
$W=1+2\sum_{k=1}^N w_k\cos(2\pi kx)$. Let
$M=1+2\sum_{k>0}|w_k|<2$, so $2-M\le W\le M$.
For the positive operator
$$
 (Uf)(y)=b^{-1}\sum_{bx=y}e^{\lambda\cos(2\pi x)} f(x)
$$
the moment is $\int U^L1$, by substitution on the inverse branches.
Replace the exponential by its degree 24 Taylor polynomial. For
$|\lambda|\le2$ the uniform error is at most $E=8|\lambda|^{25}/25!$,
using $e^2<8$ by summing its series. Binomial expansion gives the Laurent
coefficients. Multiply by $W$, retain frequencies divisible by $b$, and
divide their indices by $b$ to get $Z$. With $w_0=1$ and zero extensions,
$$
 \rho=Z_0+\frac{2\sum_{k\ge1}|Z_k-Z_0w_k|+EM}{2-M}
$$
satisfies $UW\le\rho W$. The sum extends through
$\max(N,\lfloor(24+N)/b\rfloor)$, including terms present on just one side.
Positivity and $\int W=1$ give the moment bound with $C=1/(2-M)$.

The checker rounds $\rho$ upwards before taking its logarithm. It reduces
positive arguments to $u\,2^e$ with $1\le u<2$, using the same log bound at
2 and reversing interval endpoints for negative exponents. For
$v=(u-1)/(u+1)$ the log series through the power 41 has remainder between
zero and $2v^{43}/(43(1-v^2))$. All calculations use rational arithmetic.
The reported bounds for $c,d$ are outward rounded in natural logarithms per
digit. A negative decay bound is a valid but uninformative result.

## Reproduce or change the example

~~~sh
python research_handoff/tools/blaschke_envelope.py --self-test
python research_handoff/tools/blaschke_envelope.py --example
python research_handoff/tools/blaschke_envelope.py
~~~

The base-three example uses $s=1/2$, roots $\pm1/4$, weights $1/10$, and
constant witnesses. It gives $c<0.166$ and $d>0.111$. The central tangent
has zero slope. The other slopes are $-34/63$ and $34/63$.

Pass the JSON printed by `--example` as a single `--spec` argument to
replay a modified example. Use integers or rational strings. Roots must be
strictly increasing. Supply one interior tangent and one witness array per
interval, ordered from left to right. Each array starts with 1 and has degree
at most 32. The checker can use the Fourier witnesses from
[the cosine transfer tool](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/832)
at the indicated slopes. It checks them directly and needs no other package.
The geometric construction works with any family meeting the displayed
moment assumptions. Only the single-cosine case is implemented.
