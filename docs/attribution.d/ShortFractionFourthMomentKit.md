# Fourth moments for short fractions

Adapted by @zzgtzsgm from the author's [verified proof, sections Energy, Diagonal and Average](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/36dfdf9da2eaae9b152854383713b64c004ac6e8/lean/Conjectures/TriangleLogSaving/Mv08/Distribution.lean#L11-L376), merged in [goldbach-proofs PR #17170](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/17170). The source commit is `36dfdf9da2eaae9b152854383713b64c004ac6e8`. The original and this adaptation are licensed under Apache-2.0.

The module isolates the weighted Fourier identity `fourth_eval` and its absolute bounds. The estimate `diagonal_bound` separates the two permutations of a pair from the case of four equal denominators. Off the diagonal, a contributing modulus divides the nonzero difference after clearing denominators. The adaptation states the divisor hypothesis only for nonzero differences and factors out `mean_fourth_complete` before deriving the sampled estimate `mean_fourth`.

The [worked example](../../lean/Examples/ShortFractionFourthMomentKitDemo.lean) treats 1/3 and 1/5 on all moduli up to an arbitrary bound. The module uses only Mathlib and introduces no additional axioms. It does not require a hypothesis on zeros of L-functions.

The original proof and this adaptation used OpenAI GPT-6 with Codex CLI 0.180.0-alpha.5.1.

## Original source notice

```text
/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/
```
