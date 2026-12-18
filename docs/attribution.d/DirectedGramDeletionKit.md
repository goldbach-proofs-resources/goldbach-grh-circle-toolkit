# Directed deletions in weighted complex Gram sums

ZanyDReam, Apache-2.0. Independent Lean implementation prepared with
OpenAI Codex (GPT-6 family) assistance. Only Mathlib is imported.
Automated checks and model review. No claim of priority or independent
human review is made.

## What to use

Suppose an argument gives a large correlation between one input $u_r$ and
the row sums of a complex array $v_{rp}$. For each row choose any ordered
off-diagonal pairs $D_r$ to delete. They can vary with the data and need
not be symmetric. The [module](../../lean/GoldbachCircleToolkit/DirectedGramDeletionKit.lean)
bounds how much signed correlation must remain.

Put $E_r=\sum_p |v_{rp}|^2$. Let $O_r$ and $I_r$ count the energy at the
source and target of each deleted edge, with multiplicity. For example
$O_r=\sum_{(p,q)\in D_r}|v_{rp}|^2$. Write $R_r$ for the sum of
$\Re(v_{rp}\overline{v_{rq}})$ over the remaining ordered off-diagonal
pairs. With $w_r\ge0$, `pairing_sq_le` gives

$$
 \left|\sum_r w_r\bar u_r \sum_p v_{rp}\right|^2
 \le \left(\sum_r w_r |u_r|^2\right)
 \sum_r w_r\left(R_r+E_r+
 \min\{\sqrt{|D_r|}E_r,\sqrt{O_r I_r}\}\right).
$$

There is no division by the energy of $u$. Loops are excluded from the
deletion set because the diagonal is already charged exactly as $E_r$.

## Argument and examples

Cauchy–Schwarz on the edge products and the constant vector gives the
edge-count estimate. Applying it to the two endpoint arrays gives the
other estimate. Both bound even the sum of absolute values on the deleted
edges (`deleted_le_cost`). Expand the squared modulus of the row sum,
keeping all the surviving real parts signed. A further weighted
Cauchy–Schwarz proves the displayed bound. The elementary inequalities
are standard. The contribution is a joint interface choosing a cost per
row before summation.

`endpointEnergy_eq` rewrites the second cost using incident degrees.
With both directed degrees at most $d$, `cost_le_degree` bounds the loss
by $dE_r$. The [examples](../../lean/Examples/DirectedGramDeletionKitDemo.lean)
delete a directed two-edge path for one energy unit and show that a
sufficiently large weighted pairing forces strictly positive correlation
outside every directed matching.
