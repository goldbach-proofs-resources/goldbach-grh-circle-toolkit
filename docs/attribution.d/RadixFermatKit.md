# RadixFermatKit

Contributed by @allezgavin under [Apache-2.0](../../LICENSE), with OpenAI GPT-6.3 Astra in Codex 0.180.0. [Module](../../lean/GoldbachCircleToolkit/RadixFermatKit.lean) · [Examples](../../lean/Examples/RadixFermatKitDemo.lean)

For prime $p$, the identity $b^p=b$ modulo $p$ makes $b^{e+1}$ periodic in $e$ with period $p-1$. Shifting the exponent by one also covers $p\mid b$. The theorem `rejects_iff` gives the exact logical meaning of the Boolean result. The theorem `not_prime` turns any discrepancy between two such residues into a proof of nonprimality, provided the unshifted exponents agree modulo $p-1$. Equality of residues alone gives no primality conclusion. For instance, 341 passes the displayed base-two test.

Each block $(r,w,d)$ replaces the exponent $e$ by $e r^w+d$. The theorem `fold_spec` proves that the corresponding residue computation respects this update. Use small radices and digits because the evaluator forms each single power before taking its remainder. A long run of zero digits only needs one width. The evaluator checks the congruence of the exponents using their natural number values.

This is a new formalization of a classical test. The motivation came from the modular power chains in [Dev Pratap Singh’s A234309 work](https://github.com/DevSingh05/oeis-a234309) and [guojx1998’s published checker](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/684d9162c6015750ae22a36ae04260e93d5a1931/lean/Conjectures/Cuts/Refute138f391adec347e131e024a8/Verifier.lean). The mixed radix fold and shifted periodicity proof use Mathlib directly. No third-party proof code was copied. The declarations use only standard axioms.
