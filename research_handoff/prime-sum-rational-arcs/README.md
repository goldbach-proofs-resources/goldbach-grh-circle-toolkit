# A uniform bound outside rational arcs

Write `S(n,t) = ∑_{p ≤ n} log(p) exp(2πipt)`, with the sum over primes. For all sufficiently large natural numbers `n`, the same bound holds for every positive integer `H` and every real `0 ≤ t ≤ 1`:

    |S(n,t)| ≤ n / (log n)² + 4n / √H.

The hypothesis is that for every reduced fraction `a/q` with `1 ≤ q ≤ H` and `0 ≤ a ≤ q`, the distance from `t` to `a/q` exceeds `H/(qn)`. In particular the threshold on `n` is independent of `H`. For instance, taking `H ≥ (log n)⁴` gives `|S(n,t)| ≤ 5n/(log n)²` on the corresponding complement.

## Proof and dependencies

The proof first uses the published minor-arc estimate off a polylogarithmic family of rational arcs. Inside that family, partial summation estimates the error of the rational-arc model. The Ramanujan coefficient controls large denominators, while geometric-sum decay controls the displacement from centers of small denominator.

The Lean file imports two published [Goldbach proof modules](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e55f64b25/lean/Conjectures/Goldbach): SaladDay’s `EstermannAlmostAllPolylog` ([PR 3615](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3615)) and nameoverflow’s `DynThinWindowExceptions` ([PR 3775](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3775)). The latter supplies the existing bound on the rational coefficient. The theorem and its proof are in `PrimeSumRationalArcs.lean`.

## Reproduce

Use Lean 4.36.0 and the upstream checkout above, with Mathlib and both imported modules built. From the toolkit root run:

```sh
python scripts/verify_full_mathlib.py research_handoff/prime-sum-rational-arcs/PrimeSumRationalArcs.lean PrimeSumRationalArcs.eventually_prime_cap --repo /path/to/goldbach-proofs --allowed-axioms propext,Classical.choice,Quot.sound
```
