# Uniform marginals on a restricted Latin square

Suppose three people each choose a label. Each person has a different list of allowed labels. We want a joint law that is uniform on each list, respects a prescribed group sum, and gives positive mass to every legal triple.

Use [finite_product_coupling.py](../../scripts/finite_product_coupling.py) to compute exact integer weights. For example, take labels modulo seven, require $x+y+z=0$, and forbid $0$ in the first two positions and $1$ in the third.

~~~sh
python scripts/finite_product_coupling.py --orders 7 --omit-a 0 --omit-b 0 --omit-c 1 > weights.json
python scripts/finite_product_coupling.py --orders 7 --omit-a 0 --omit-b 0 --omit-c 1 --check weights.json
~~~

The 31 legal triples have total weight 168. Each of the six allowed labels in each position occurs with weight 28. A row $[x,y,z,w]$ in the JSON field **triples** has probability $w$ divided by **total**. To sample exactly, pick a uniform integer from $1$ to **total** and use the cumulative weights.

## Input and guarantees

- Use **--orders 2 4** for $\mathbb Z/2\times\mathbb Z/4$. Labels start at zero in lexicographic order. Thus label $4i+j$ denotes $(i,j)$. The optional **--target** is a label in this same order and defaults to zero. Any number of cyclic factors is allowed.
- Alternatively, **--latin table.json** reads a square array of integers. Entry $L[x][y]$ gives the required $z$. Every row and column must permute $0,\dots,n-1$. This covers group products $xyz=t$ by setting $L[x][y]=(xy)^{-1}t$ and also allows Latin squares without a group structure.
- Supply the labels excluded from each position separately, for example **--omit-b 1 4**. Duplicate labels in one exclusion list are invalid. All three retained lists must be nonempty.
- For order $1\le n\le 96$ the script accepts up to $n-1$ exclusions per position. The theorem below guarantees success if each list excludes at most $\lfloor n/7\rfloor$ labels. The order limit bounds the dense computation and is absent from the theorem.
- Exit code 0 indicates a constructed or checked certificate. Exit code 1 indicates an inconclusive solve outside the guarantee. Exit code 2 indicates invalid input or a failed certificate check. **--check** verifies the exact set of triples, positive integer weights and every marginal by summation alone. It can verify a certificate even when the solver is inconclusive.

## Lean interface

The [Lean module](../../lean/GoldbachCircleToolkit/FiniteProductCoupling.lean) proves the existence result over the rationals using Mathlib. In the namespace `GoldbachCircleToolkit.FiniteProductCoupling`, use `exists_product_coupling` for ordered group products, `exists_latin_coupling` for a ternary relation with unique completion in each coordinate, or `exists_coupling` directly with cyclic `RowBounds` on a finite edge type. The [examples](../../lean/Examples/FiniteProductCouplingDemo.lean) derive a uniform expectation identity and specialize the group result to order seven.

Lean checks existence from the stated hypotheses. The Python solver constructs weights and checks each certificate by integer arithmetic. The implementation itself has no formal correctness proof.

## Density theorem

Let $L$ be a Latin square of order $n>0$. Delete at most $d$ labels separately from the row, column and symbol sets, leaving $A,B,C$. Write $E$ for the retained triples $(x,y,L[x][y])$ with $x\in A,y\in B,L[x][y]\in C$.

**If $n\ge 7d$, there is a rational probability distribution on $E$ with full support and all three marginals uniform on their respective sets.**

To prove this, take rational functions $f,g,h$ on $A,B,C$, each with mean zero. Give a triple the tentative weight

$$
1+f(x)+g(y)+h(z).
$$

For each coordinate, compute the incident weight sum at each label, divide by $n$, then subtract the mean over that part. This defines an affine map on the space of three mean-zero functions. Write it as $b+(I+T)(f,g,h)$. A zero of this map makes all incident sums constant within each part.

Use the maximum of the three oscillations as norm, where $\operatorname{osc}(f)=\max f-\min f$. Centering preserves oscillation. We claim

$$
\lVert b\rVert\le d/n,\qquad \lVert Tu\rVert\le(4d/n)\lVert u\rVert.
$$

Fix a row $x$. Before deletion its entries give a bijection from columns to symbols. If $b_0,c_0$ columns and symbols were deleted, the retained degree $r_x$ is $n-b_0-c_0$ plus an overlap between $0$ and $\min(b_0,c_0)$. Thus $n-2d\le r_x\le n$, and the degrees vary by at most $d$. The same reasoning works in both other parts, proving the bound on $b$.

For the first component of $Tu$, before centering, the diagonal term is $(r_x/n-1)f(x)$. Its values lie between $-(2d/n)\max f$ and $-(2d/n)\min f$, since $\min f\le0\le\max f$. The $g$ term is a sum over distinct retained columns, divided by $n$. At most $d$ retained columns are missing because of deleted symbols. Since $g$ has mean zero, its contribution equals the negative sum over those missing columns divided by $n$. Padding this sum with zeros up to $d$ terms bounds its oscillation by $(d/n)\operatorname{osc}(g)$. The $h$ term obeys the same bound for missing symbols. Adding the three estimates and permuting coordinates proves the claim.

As $4d<n$, the rational linear map $I+T$ has trivial kernel, hence is surjective in finite dimension. The solution $u$ to $(I+T)u=-b$ satisfies

$$
\lVert u\rVert\le \frac{d}{n-4d}\le\frac13.
$$

Every nonzero mean-zero function takes both signs, so each of its values has absolute value strictly less than its oscillation. This gives **strictly positive** weights even at $n=7d$. Divide by their sum to obtain the desired probability law.

## Why the executable finds the law

Let $D$ be the vertex-by-triple incidence matrix after dropping the final row of the second and third parts. The dropped equations follow from total mass. Set $s=\operatorname{lcm}(|A|,|B|,|C|)$ and give each retained equation the right side $s$ divided by its part size. Call this vector $q$. The solver computes

$$
DD^{\mathsf T}v=q,\qquad w=D^{\mathsf T}v.
$$

The positive solution constructed above, scaled to total $s$, is a sum of three label potentials. We can make the last potentials in the second and third parts zero by subtracting constants there and adding their sum in the first part. Thus this solution is in the image of $D^{\mathsf T}$.

To see that $D^{\mathsf T}$ is injective, suppose three potentials, extended by the two fixed zeros, sum to zero on every legal triple. Taking expectation against the uniform-marginal law just proved shows that the three means sum to zero. Subtracting the separate means therefore preserves the zero triple sums. The centered potentials lie in the kernel of $I+T$, so they vanish. The original potentials are constant, and the two fixed zeros force all three constants to be zero. Thus $DD^{\mathsf T}$ is positive definite, and the solve recovers exactly the positive solution.

The script uses integer elimination followed by rational back substitution. It clears denominators, divides out the common divisor, and checks the result. The solve uses $O(n^3)$ arithmetic operations and $O(n^2)$ entries, with integer sizes depending on the input. If a sparse instance has dependent rows or a nonpositive solution of these equations, another distribution may still exist.

## Attribution

Original proof presentation, implementation and tests by @allezgavin with OpenAI GPT-6.3 Astra in Codex CLI 0.179.0, under Apache-2.0. The proof uses elementary finite-dimensional linear algebra. No claim of mathematical priority or independent human review is made.
