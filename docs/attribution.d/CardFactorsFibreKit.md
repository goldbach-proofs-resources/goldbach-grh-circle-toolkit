# CardFactorsFibreKit — attribution

## Nature of the contribution

Mixed: partly **adapted** from the upstream proof repository, partly new.

- `minFac_pow_cardFactors_le` and `cardFactors_lt_of_minFac_pow_lt` are **adapted** from
  `Conjectures.Goldbach.RoughFifthBridge_aux.minFac_pow_cardFactors_le` and
  `...RoughFifthBridge_aux.cardFactors_le_four` in
  `CGandGameEngineLearner/goldbach-proofs` (`lean/Conjectures/Goldbach/RoughFifthBridge.lean`,
  Apache-2.0, same licence as this repository). The upstream statements are specialised to the
  fifth-root sieve (`N < minFac m ^ 5`); here they are stated for a general power `K`, and the
  list induction is kept in the same shape as upstream.
- `sum_fibre_cardFactors` (fibre decomposition over `Ω`) and `sum_pow_cardFactors`
  (the `Ω ∈ {1,2,3,4}` damped expansion) are **new** in this repository.

No third-party source file was copied wholesale; no `simp` set or attribute from upstream is
redeclared here.

## Key declarations

| Declaration | Content |
| --- | --- |
| `minFac_pow_cardFactors_le` | `minFac n ^ Ω n ≤ n` for `1 < n` |
| `cardFactors_lt_of_minFac_pow_lt` | `n < minFac n ^ K → Ω n < K` |
| `sum_fibre_cardFactors` | `∑ n ∈ s, f (Ω n) = ∑ k ∈ range (K+1), #{n ∈ s | Ω n = k} • f k` |
| `sum_pow_cardFactors` | the same at `f k = t ^ k`, `K = 4`, with the `Ω = 0` fibre dropped |

## Axioms

Zero external axioms: the module compiles against `Mathlib` alone and the audited declarations
depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom`,
`unsafe`, `native_decide` or `implemented_by` is used anywhere in the file.

## Generation and review

- Generated with DeepSeek V4.1 Flash inside DeepSeek Harness; the local Lean 4.36.0 toolchain
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib `fc4f59e5…`) was used to compile the
  module and the demo, and `#print axioms` was checked by hand for the four declarations above.
- Human review level: the submitter read every proof term and checked the statements against the
  upstream originals for the two adapted lemmas. The fibre decomposition was written from scratch
  for this PR.
