# Three-term progression averages on residue classes

Original argument and Lean formalization contributed by @dhw1225 under Apache-2.0.
OpenAI GPT-6 in Codex Desktop 26.1218.6710.0 assisted with the proof, implementation
and checks. The [module](../../lean/GoldbachCircleToolkit/ThreeTermSliceKit.lean)
depends only on Mathlib.

## Using the estimate

Let $f,g,u$ be real functions bounded in absolute value by one on a finite abelian
group $G$. Choose the middle and last entries $a,b$ independently and uniformly.
Write $T$ for the mean of $f(2a-b)g(a)u(b)$. Given a family of homomorphisms
$p_i:G\to H_i$, write $T_{i,r}$ for the same mean conditional on
$p_i(a)=p_i(b)=r$. This also forces the first entry to have image $r$.

Assume each coordinate can be shifted by any amount with all the other coordinates
held fixed. The theorem `slice_variance_le` gives

$$
\sum_i \frac{1}{|H_i|}\sum_{r\in H_i}(T_{i,r}-T)^2\le 12.
$$

For $G=\mathbb Z/M\mathbb Z$, use `cyclic_slice_variance_le` with any pairwise
coprime family of positive divisors $q_i$ of $M$. Composite divisors and even $M$
are allowed. The [example](../../lean/Examples/ThreeTermSliceKitDemo.lean)
selects a divisor with mean square discrepancy at most $12$ divided by the size
of the family.

If one residue $r_i$ is prescribed for each quotient, `selected_slice_sq_le`
bounds the square of $\sum_i b_i(T_{i,r_i}-T)$ by $12\sum_i |H_i|b_i^2$.
For instance, with $L=\sum_i 1/q_i>0$, take $b_i$ equal to the sign of the
discrepancy divided by $Lq_i$. The resulting weighted mean absolute discrepancy
is at most $\sqrt{12/L}$.

## Why the sum stays bounded

The proof splits a weighted average into a term depending on the middle entry
alone and a term containing the centered equality constraint
$|H_i|\mathbf 1_{p_i(a)=p_i(b)}-1$. Independent coordinates give orthogonality
in the first term.

For the second term, apply Cauchy–Schwarz in $b$. In the expanded square write
the two middle entries as $a,a+h$ and set $x=2a-b$. The two first entries become
$x,x+2h$. At fixed $h$, every pair of distinct coordinates gives a function of
$x$ centered in each of those coordinates. Two different unordered pairs are
orthogonal. The cost of reversing a pair is at most a factor of two in the
squared norm. Restoring the uncentered densities gives an averaging operator
that bounds the norm for each pair. These estimates are uniform in the size of
the ambient group.
