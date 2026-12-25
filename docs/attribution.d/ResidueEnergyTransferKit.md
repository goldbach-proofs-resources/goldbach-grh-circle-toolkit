# Energy bounds for a two-sided residue kernel

The [module](../../lean/GoldbachCircleToolkit/ResidueEnergyTransferKit.lean)
controls a rectangular array of sums. Fix $q\ge 2$ and $t\ge 1$. For $0\le a<t$
and $1\le h<q$ write

$$
s=(aq+ht)\bmod qt,\qquad W_{ah}=\frac1{t+s}+\frac1{t+qt-s}.
$$

If $\lVert z_{ah}\rVert\le W_{ah} c_{ah}$, the row estimate and weighted
Cauchy–Schwarz give

$$
\sum_a\left\lVert\sum_h z_{ah}\right\rVert^2
\le \frac{2(1+\log q)}{t}\sum_{a,h}W_{ah}c_{ah}^2.
$$

The Lean theorem `energy_le_of_envelope` works for arbitrary moduli and values
in a normed additive commutative group. If $\gcd(q,t)=1$ and
$c_{ah}^2\le C\gcd(h,q)$ with $C\ge0$, then `energy_le` bounds the same sum by

$$
\frac{4 C \tau(q)(1+\log q)\log(1+q)}{t}.
$$

Here $\tau(q)$ counts the positive divisors of $q$. The [example](../../lean/Examples/ResidueEnergyTransferKitDemo.lean)
applies the estimate to complex coefficients with $t=q+1$. Each row can keep
an arbitrary subset of the columns.

## Why the logarithm is uniform

For a positive shift $x$ and distinct integers $1\le f_i\le N$, choose
$d_i\mid f_i$ from a finite set $D$. The lemma `divisor_sum_le` gives

$$
\sum_i \frac{d_i}{x+f_i}\le |D|\log(1+N/x).
$$

For each fixed $d$, write $f_i=kd$. The summand is at most the increase
of $\log(x+u)$ from $(k-1)d$ to $kd$. These intervals have disjoint interiors
and lie in $[0,N]$. Apply this argument to $s$ and $qt-s$ with $d_i=\gcd(h,q)$.
Coprimality ensures that the sampled residues are distinct and nonzero.
Setting $x=t$ and $N=qt$ gives $\log(1+q)$ on both sides of the grid.

## Attribution

Adapted by allezgavin with OpenAI Codex from the author's published
[Defs.lean, Kernel.lean and Row.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/9d4c94c16bc2a1b2fbc3c1570a75d17630c895ba/lean/Conjectures/Goldbach/RoughHybridResidueEnergyOfCenteredInversePhases)
under [Apache-2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9d4c94c16bc2a1b2fbc3c1570a75d17630c895ba/LICENSE).
The original work with GPT-6.3 Astra supplied the residue injection and the
row argument. This version replaces the harmonic majorant by a shifted
logarithmic sum, removes the $t\le q$ condition and gives an envelope
inequality for normed groups.

```text
Copyright 2026 allezgavin
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
```
