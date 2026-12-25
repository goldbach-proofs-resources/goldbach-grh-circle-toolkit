# Equal power spectra with different representation counts at a prescribed sum

**Status.** An elementary construction for artificial integer sets. This note has not been formalized. All counts of differences and sums are ordered.

For an unbounded sequence of even $N$, we construct two subsets of the odd integers in $(1,N-1)$ with the same size, endpoints, centroid, full aperiodic difference counts and exact reduced-class counts for every modulus up to $(1/2+o(1))\log N$. Both have density asymptotic to $1/\log N$. One set has no pair summing to $N$. For the other, the count is asymptotic to $\mathfrak S(N)N/\log^2 N$, with the product defined below.

## A finite example

Use the classical homometric construction with direct sums $X+Y$ and $X-Y$. See [Averkov and Langfeld, Homometry and direct-sum decompositions of lattice-convex sets](https://arxiv.org/abs/1412.7676) for the method and background. Take
$$
X=\{-3,-2,5\},\qquad Y=\{-13,-11,4,7,13\}.
$$
Here are the two sets in increasing order.

    A = X + Y = {-16,-15,-14,-13,-8,-6,1,2,4,5,9,10,11,12,18}
    B = X - Y = {-16,-15,-10,-9,-8,-7,-6,-2,1,8,9,10,11,16,18}

Each list has 15 distinct entries and mean zero. The map
$$
(x+y,x'+y')\longmapsto(x-y',x'-y)
$$
is a bijection between ordered pairs preserving each difference. Thus for $F_C(\xi)=\sum_{c\in C}\exp(2\pi i c\xi)$, the two values of $|F_C(\xi)|^2$ agree at every real frequency. But $A\cap(-A)$ is empty and $B\cap(-B)=\{\pm8,\pm9,\pm10,\pm16\}$.

## Blocks with exact residue counts

Fix integers $k\ge3,\ t\ge4,\ 0\le h\le b$ with $b-h$ even. Put
$$
P=\operatorname{lcm}(1,\ldots,k),\quad M=tP,\quad
N=40(2b+1)M,\quad T=N/2,\quad Z=\{z\in\mathbb Z: |z|<P/2,\ (z,P)=1\}.
$$
As $P\ge6$ is even, $Z$ is a symmetric reduced residue system. Define shifts for $-b\le i\le b$ by
$$
s_i=\begin{cases}
0 & |i|\le h,\\
P & h<|i|\le(b+h)/2,\\
-P & (b+h)/2<|i|\le b.
\end{cases}
$$
For each $C\in\{A,B\}$ take
$$
S_C=\{T+(40i+c)M+z+s_i:\ -b\le i\le b,\ c\in C,\ z\in Z\}.
$$

**Distinctness and location.** Since $|z+s_i|<3P/2<M/2$, the choices of $c$ occupy disjoint intervals within a block. Block $i$ lies strictly inside $[40(i+b)M,40(i+b+1)M)$, at distance greater than one from its endpoints. Each set consists of odd integers of mean $T$ since $\sum_i s_i=0$. The extrema coincide between sets. Their sizes are $D=15(2b+1)\varphi(P)$.

**Differences and classes.** The same bijection as above preserves differences on the full sets, keeping each point's $i,x,z$ fixed while exchanging and negating the two $Y$ entries. For every $q\le k$, reduction of the units modulo $P$ onto the units modulo $q$ has equal fibers, since $q\mid P$. Each reduced class occurs exactly $D/\varphi(q)$ times and every other class is empty. For any interval $I\subset[0,N)$ the count in any reduced class differs from $D|I|/(N\varphi(q))$ by at most $30\varphi(P)/\varphi(q)$. Complete blocks give equality, and at most two boundary blocks contribute an error.

**Sums.** For two points summing to $N$, the number $z+z'+s_i+s_{i'}$ is divisible by $M$ and has absolute value less than $3P<M$. Hence it vanishes. Then $|c+c'|\le36<40$ forces $i'=-i$ and $c'=-c$. Since $s_{-i}=s_i$ and $|z+z'|<P$, we need $|i|\le h$ and $z'=-z$. These conditions also suffice. The counts are exactly
$$
R_A(N)=0,\qquad R_B(N)=8(2h+1)\varphi(P).
$$
For example, $k=t=5,\ b=2,\ h=0$ gives $N=60000$, two sets of size 1200 and counts 0 and 128.

## Matching the two scales

Let $k$ tend to infinity, set $b=P$ and round $t$ to the nearest integer to $\frac34(\varphi(P)/P)\log P$. By the prime number theorem, $\log P=\sum_{p^j\le k}\log p\sim k$. By [Mertens' product theorem](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/), $\varphi(P)/P\sim e^{-\gamma}/\log k$. Thus $t\to\infty$, $\log N\sim2\log P$, and
$$
D/N=\frac{3\varphi(P)}{8tP}\sim\frac{1}{\log N}.
$$
The interval error above is $O(\sqrt N/\varphi(q))$ since $N\ge80P^2$.

Define
$$
\mathfrak S(N)=\prod_{p\mid N}\frac p{p-1}
             \prod_{p\nmid N}\left(1-\frac1{(p-1)^2}\right),\qquad
U=\mathfrak S(N)N/\log^2 N.
$$
The factors for $p\le k$ give $P/\varphi(P)$. Primes above $k$ dividing $N$ have reciprocal sum at most $\log N/(k\log k)=o(1)$. The remaining product differs from one by $O(1/k)$. Thus $\mathfrak S(N)\sim e^\gamma\log k$. Choose $h$ of the same parity as $b$ nearest to $U/(16\varphi(P))-1/2$. This target tends to infinity and is $o(b)$ because
$$
\frac{U}{16b\varphi(P)}\sim\frac{15}{8}\frac{\mathfrak S(N)}{\log N},\qquad b=P.
$$
The choice is eventually admissible. Rounding changes the desired count by at most $16\varphi(P)$, so $R_B(N)\sim U$.

## Scope

These observables cannot by themselves force a pair at the prescribed sum. The power spectrum determines differences. Detecting a fixed sum uses a coefficient of the square of the Fourier sum, which retains phase information. The interval result gives a common error bound. Actual interval counts may differ. The sets have visible block structure and no claim is made about stronger short-interval estimates, distribution over large moduli or the multiplicative structure of primes.

Written by ftxj with OpenAI GPT-6 via Codex. The direct-sum method is credited above. The parameters and counting argument are given here in full. No claim of priority or human proof review is made.
