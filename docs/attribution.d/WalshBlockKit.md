# WalshBlockKit

Contributed by @allezgavin under [Apache-2.0](../../LICENSE), with OpenAI GPT-6.3 Astra in Codex 0.180.0. [Module](../../lean/GoldbachCircleToolkit/WalshBlockKit.lean) · [Examples](../../lean/Examples/WalshBlockKitDemo.lean)

For a product of functions with no coefficients below their respective minimum degrees, the first surviving degree is at least the sum of those minima. At that degree the coefficients factor into the leading coefficients of the individual functions. The lemma `cutoff_tensor` proves this statement for finite blocks with arbitrary real tests and natural number degrees.

For three independent uniform signs $a,b,c$, the majority function is $(a+b+c-abc)/2$. Its degree-one part $(a+b+c)/2$ has fourth moment $21/16$. With $k$ independent triples, keeping the Walsh characters of total degree at most $k$ sends the product of the majorities to the product of these linear parts. The result has fourth moment $(21/16)^k$ even though the input takes only the values $1$ and $-1$.

This example rules out a dimension-independent fourth-moment bound for these sharp cutoffs when the degree grows with the number of blocks. It makes no claim about smoother multipliers, a fixed cutoff degree or the optimal growth rate. The coefficient identities, inversion formula and example were written directly in Lean using Mathlib. No external proof source was copied.
