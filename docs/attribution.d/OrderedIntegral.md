# Bounding ordered integrals one interval at a time

Take a list $w$ of continuous real weights, with the outermost weight first. In the Lean API the list contains labels and $f_i$ is the weight at label $i$. Define

$$
I_{[]}(a,t)=1,\qquad
I_{i::w}(a,t)=\int_a^t f_i(x) I_w(a,x)\,dx.
$$

For example, choosing $f_1(x)=1-x$ and $f_2(y)=y$ makes $I_{[1,2]}(0,1)$ the integral of $(1-x)y$ on $0\le y\le x\le 1$. Bounding each weight by one gives $1/2$. Splitting at $1/2$ gives a smaller bound without evaluating the polynomial primitives.

| Region | Bound for the integrand | Area | Contribution at most |
|---|---|---|---|
| Both variables in the left half | $1/2$ | $1/8$ | $1/16$ |
| $y$ in the left half and $x$ in the right | $1/4$ | $1/4$ | $1/16$ |
| Both variables in the right half | $1/2$ | $1/8$ | $1/16$ |

[The worked example](../../lean/Examples/OrderedIntegralDemo.lean) gives $3/16$ by calling `propagate`. It also shows how `iter_scaled` evaluates repeated integration of one signed density.

## How to use the estimates

Use `GoldbachCircleToolkit.OrderedIntegral` and write `iter f a w t`. The identity `iter_split` holds at any intermediate endpoint $b$, even on oriented intervals. If $n$ is the length of $w$, it reads

$$
I_w(a,t)=\sum_{j=0}^n I_{w[:j]}(b,t) I_{w[j:]}(a,b).
$$

Here $w[:j]$ consists of the first $j$ labels. The term $j=0$ carries the previous endpoint value forward. The term $j=n$ uses only the new interval.

For an upper bound on $[b,t]$ with $b\le t$, choose a continuous density $g$ and constants $C_i$ such that $|f_i(x)|\le C_i g(x)$ there. In practice one takes nonnegative constants and a nonnegative density. Let $m=\int_b^t g(x)\,dx$. The lemma `abs_iter_le` gives

$$
|I_w(b,t)|\le \left(\prod_{i\in w} C_i\right)\frac{m^n}{n!},
$$

where repeated labels contribute repeatedly. The exact scaled-density formula follows from the fundamental theorem of calculus applied to powers of the cumulative mass. The general estimate then follows by comparison.

If $B(v)$ bounds $|I_v(a,b)|$ for every suffix $v$ of $w$, the lemma `propagate` gives

$$
|I_w(a,t)|\le\sum_{j=0}^n
   \left(\prod_{i\in w[:j]} C_i\right) \frac{m^j}{j!} B(w[j:]).
$$

Start with one for the empty suffix and zero for each nonempty suffix at $b=a$. Apply the update to each suffix on successive intervals. The density and constants may change at every step. The continuity assumptions are global on the individual functions. The comparison inequalities are local to the current interval.

## Attribution

Original Lean implementation and examples by @allezgavin with OpenAI GPT-6.3 Astra in Codex CLI 0.179.0, under Apache-2.0. The motivation came from the author's [published integral estimates](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5b0109aadce9d4a044e8e5be68d29a08a1a0b35e). The module gives a new general implementation of the classical concatenation formula and elementary calculus estimates. It uses Mathlib and no external axioms. No mathematical priority or independent human review is claimed.
