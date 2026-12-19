# Selecting a common layer of a signed pairing

ZanyDReam, Apache-2.0. Independent Lean implementation prepared with
OpenAI Codex (GPT-6 family) assistance. Only Mathlib is imported.
Verification is automated, with model review. No claim of mathematical
priority or independent human review is made.

## Use

For finite complex arrays put $p_i=\Re(\overline{a_i}c_i)$.
Let $A,B$ bound their squared norms summed over the sample $S$.
Let $U,V$ bound the maximum modulus and the sum of moduli of $c$.
Suppose $\epsilon\ge0$, $\tau,m>0$, $A+B\le 2\epsilon 2^J$, and

$$
 \sum_{i\in S}p_i>|S|\epsilon+\tau(A+B)+Jm.
$$

[`select_complex`](../../lean/GoldbachCircleToolkit/DyadicPairingKit.lean)
returns $j<J$ and a nonempty $T\subseteq S$ of size $N$ with
$\sum_{i\in T}p_i>m$. At each selected index,

$$
 \epsilon2^j < p_i \le 2\epsilon2^j,\qquad
 p_i>2\tau |a_i||c_i|,\qquad
 \frac{\tau m}{2N}< |z|^2 < \frac{A+B}{\tau N}
 \quad(z\in\{a_i,c_i\}).
$$

Also $\tau m<2NU^2$ and $N\tau m<2V^2$. The conclusion on phases is
relative to the positive real axis. A large sum of absolute values
alone does not provide the hypothesis. The strict score inequality
forces a feasible angular threshold whenever the hypotheses hold.

## Argument

First discard scores below or equal to the pointwise budget
$\epsilon+\tau(|a_i|^2+|c_i|^2)$. The total discarded signed contribution
is at most the sum of these budgets. The inequality
$2|a_i||c_i|\le |a_i|^2+|c_i|^2$ gives the factor $2\tau$ and a common
ceiling for the survivors. Apply weighted pigeonholing once to the real
scores. Within that interval each score controls the average within a
factor two. Comparing it with each squared magnitude gives both pointwise
bounds. The supremum and first moment of $c$ then bound the size of the
same set. The real version `select` only needs a one-sided product bound
for its scores and nonnegativity of the second envelope.

The proof uses standard dyadic pigeonholing and elementary inequalities.
The reusable part is the simultaneous conclusion with one factor $J$.
The [example](../../lean/Examples/DyadicPairingKitDemo.lean) includes a
negative term and rules out its index from the selected sample.
