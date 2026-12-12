# PowerRangeSieveKit

Contributed by `darkzark1` under the [Apache-2.0 license](../../LICENSE).

The [module](../../lean/GoldbachCircleToolkit/PowerRangeSieveKit.lean) and
[interval example](../../lean/Examples/PowerRangeSieveKitDemo.lean) are an independent
formalization using Mathlib. The mathematical ingredients are the Chinese remainder
theorem, Legendre’s formula for the exponent of a prime in a factorial, elementary
logarithmic estimates and the primorial bound. The proofs use Mathlib’s
`Nat.chineseRemainder`, `Nat.sub_one_mul_factorization_factorial` and
`primorial_le_four_pow`. No third-party proof files were copied. No additional
axioms or analytic distribution hypotheses are used.

## Results and scope

For each prime $p$, discard $k_p$ residue classes, with $k_p \le 4$ and $k_p < p$.
The theorem `PowerRangeSieve.estimate` counts the survivors below $N$ in a progression of
step $d$ coprime to the primes through $B$. For $X=N/d \ge 1$, the predicted count is
$X\prod_{p\le B}(1-k_p/p)$ and the relative error is at most

$$
\left(\frac{20(1+\sum_{p\le B}\log(p)/(p-1))}{\log(2X)}\right)^{20}.
$$

For $B\ge 24$ and $B^{25}<2N$, `PowerRangeSieve.exists_free` gives a survivor
in $[0,N)$. The example takes one forbidden class per prime to handle an arbitrary
interval offset. These bounds concern residue avoidance. They give no primality
guarantee for a survivor.

## Tooling

OpenAI GPT-6 via Codex (ChatGPT Work Mode, harness build unavailable) assisted
with the formalization, example, catalog and documentation. The finite initial
range uses integer comparisons checked by the kernel. The verification target is
Lean 4.36.0 with the pinned Mathlib and the standard axiom allowlist
`propext`, `Classical.choice`, `Quot.sound`.
