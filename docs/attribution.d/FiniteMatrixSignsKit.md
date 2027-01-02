# FiniteMatrixSignsKit

[The module](../../lean/GoldbachCircleToolkit/FiniteMatrixSignsKit.lean) selects one sign for each column of a finite matrix. All rows use that same choice. Let $m$ be the number of rows.

- For real entries, `exists_signs_real` bounds the absolute value of each signed row sum by $\log(2m)+\tfrac12\sum_j f_{ij}^2$.
- For complex entries, `exists_signs_complex` takes a positive upper bound $\sigma_i$ on each row's Euclidean norm and gives the bound $2\sigma_i(\log(4m)+1)$. The [example](../../lean/Examples/FiniteMatrixSignsKitDemo.lean) uses $\sigma_i=\sqrt{\#J}$ when the column set $J$ is nonempty and all entries have norm at most one.
- `exists_signs_real_scaled` runs the same argument on $c\cdot f$ for one scale $c>0$, giving $\log(2m)/c+\tfrac c2\sum_j f_{ij}^2$. With $c=\sqrt{2\log(4m)}$, `exists_signs_complex_sqrt` improves the complex bound to $2\sigma_i\sqrt{2\log(4m)}$. These two theorems and `boundedEntriesSqrtDemo` were added by JasperHuwww with Claude Code (Claude Opus 5.5) as a follow-up to the review of [#998](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/998), under Apache-2.0.

The proof starts with potential $m$. At each column, Mathlib's `Real.cosh_le_exp_half_sq` bounds the average of the two possible next potentials by the current potential. Choosing the smaller value keeps the total at most $m$. Applying the real result to the normalized real and imaginary parts together preserves a common set of signs.

Solitude1312 contributed this independent Lean formalization of a standard exponential potential argument under [Apache-2.0](../../LICENSE). OpenAI GPT-6 in Codex assisted with the implementation, example and verification. The module imports only Mathlib and introduces no additional axioms. No independent human proof review is claimed.
