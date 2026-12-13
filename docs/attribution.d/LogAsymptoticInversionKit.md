# LogAsymptoticInversionKit

[Module](../../lean/GoldbachCircleToolkit/LogAsymptoticInversionKit.lean) · [Worked example](../../lean/Examples/LogAsymptoticInversionKitDemo.lean)

## Source and changes

TBBnozomi adapted the private lemma [`TF022E.log_scale_limit`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0ff01d8b93712b72a3c284d9d4fcbcf30c288cac/lean/Conjectures/Tfc/Tf022Part05.lean#L622-L656)
by TBBnozomi, published in [goldbach-proofs PR #10198](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10198).
The source file carries no separate copyright notice. The original lemma concerns positive sequences.
This version works along any filter and allows signed inputs, using the convention
`Real.log |x| = Real.log x` in Mathlib.

- `tendsto_log_div_log_inv` proves that the ratio of log d to log(1/a) tends to −1.
  It uses the identity log d = −L + log L − log X with L = log(1/a) and X = a L / d.
- `tendsto_log_inversion` recovers a ~ C d / |log d| when a → 0 and X → C ≠ 0.
  The small-branch assumption matters because a log(1/a) also vanishes as a approaches 1.
- `smallSolutionDemo` applies the result to the local equation a(x) log(1/a(x)) = 2x near 0 from the right.

The module depends only on Mathlib and uses the standard axioms `propext`, `Classical.choice`
and `Quot.sound`. No additional axioms are needed. The adaptation, example and documentation
were produced with GPT-6 via Codex CLI 0.177.3.

## License

The [upstream license](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0ff01d8b93712b72a3c284d9d4fcbcf30c288cac/LICENSE)
and [toolkit license](../../LICENSE) are Apache-2.0.

```text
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
