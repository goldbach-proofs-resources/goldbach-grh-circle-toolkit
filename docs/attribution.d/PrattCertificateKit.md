# PrattCertificateKit — attribution

## Nature of the contribution

**Adapted** from upstream, plus new parameterisation and new statements.

Adapted from two proofs in `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same
licence as this repository):

| Upstream | What was taken |
| --- | --- |
| `lean/Conjectures/Goldbach/FiniteStandardMiddle2p56NextBlock.lean` (private checker) | the design of `modPowAux`, `stripPow`, `checkNode`, `checkNodes`, and the proofs of `modPowAux_lt`, `modPowAux_cast`, `dvd_stripPow`, `dvd_foldl_stripPow`, `checkNode_prime`, `checkNodes_prime` |
| `lean/Conjectures/Goldbach/FiniteSharedLucasCertificates.lean` (`Conjectures.Goldbach.FiniteSharedLucasCertificates`) | the idea of a shared node list in which each node may only cite primes certified by earlier nodes |

Both upstream versions belong to a single task each and hard-code the fuel (`60`).  New here:

- the fuel is an explicit argument of `checkNode` and `checkNodes`;
- each node records `p < 2 ^ fuel`, which is what lets the soundness theorem hold for every fuel
  rather than for one fixed value;
- `checkNodes_prime_of` takes a list of already-certified primes, so separate runs can be chained;
- `checkNodes_prime` is the plain starting-from-nothing form.

No whole third-party file was copied, and no `simp` set or attribute is redeclared.

## Key declarations

| Declaration | Content |
| --- | --- |
| `modPowAux` | fuelled modular exponentiation `acc * a ^ e` modulo `m` |
| `modPowAux_lt` | every intermediate value stays below `m` |
| `modPowAux_cast` | it computes `acc * a ^ e` in `ZMod m` when `e < 2 ^ fuel` |
| `dvd_stripPow`, `dvd_foldl_stripPow` | stripping primes keeps every other prime factor |
| `checkNode`, `checkNodes` | the `Bool`-valued certificate checker |
| `checkNode_prime` | a node whose cited primes are prime certifies its own `p` |
| `checkNodes_prime_of`, `checkNodes_prime` | a list that reduces to `true` certifies every node |

## Axioms

Zero external axioms.  All seven theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`; `modPowAux_lt` depends on no axiom at all.  No `sorry`, `admit`, `axiom`,
`unsafe`, `native_decide` or `implemented_by` appears in the code of the module or of the demo.

## Numerical evidence, and what it is not

The demo `lean/Examples/PrattCertificateKitDemo.lean` is machine-checked, not numerical: the
kernel reduces `checkNodes 80 [] chain13` to `true` and thereby proves `Nat.Prime 565523789603`.
The three `rejects_*` theorems are likewise kernel-checked and show the checker is not vacuous.

Off-line, with Python, the same checker was re-implemented and run on the same inputs to
predict the outcome before compiling; one predicted factorisation in an early draft was wrong
and was corrected from that run.  That Python check is a sanity aid only and is not evidence.

A single twelve-digit node is checked by the kernel in a time that is not perceptible next to
loading Mathlib, whereas `decide` on `Nat.Prime` at the same size did not finish within twelve
minutes and then failed with the default recursion depth exceeded.  That comparison was observed
on one machine and is not part of the correctness claim; no per-node timing figure is asserted.

## Generation and review

Generated with DeepSeek V4.1 Flash inside DeepSeek Harness, compiled against the pinned
Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.
Review level: every proof term was read as it was written, and the `#print axioms` line of each
of the seven declarations was inspected in the compiler output.
