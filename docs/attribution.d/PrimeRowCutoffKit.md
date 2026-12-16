# PrimeRowCutoffKit

[Lean module](../../lean/GoldbachCircleToolkit/PrimeRowCutoffKit.lean) · [Dirichlet character example](../../lean/Examples/PrimeRowCutoffKitDemo.lean)

## How to use the bounds

Open `GoldbachCircleToolkit.PrimeRowCutoff`. The module uses Mathlib alone.
The input values may belong to any seminormed additive commutative group.

- `norm_coprime_sub_le` bounds the change in a sum over a finite set of primes
  at least `L > 1`. For coefficients of norm at most `C` and a positive integer
  `b`, imposing coprimality with `b` costs at most `C * log b / log L`.
  The product of the deleted primes divides `b`.
- `moving_rows_le` allows any decidable filter on the columns. Each row has
  its own endpoint in `[Y, Y + D]`. For step `w > 0`, supply a sum of row norms
  bounded by `B` at each positive grid index, counting just the rows that reach
  that point. Supply a bound `R` for the sum of entry norms on any subset of
  at most `s.card * (w - 1)` eligible pairs. The result is at most
  `floor(D / w) * B + R`. A step of one leaves an empty remainder.
  If `w > D`, only the remainder contributes.
- `moving_coprime_primes_le` applies the two estimates to primes in
  `(Y, X i]`. Each row pays the deletion cost once, with
  `L = max 2 (Y + 1)` and its own modulus and coefficient bound.
  `characterRowsDemo` uses the unit bound on Dirichlet characters for the
  sparse remainder and accepts fixed bounds over the entire set of rows.

The lemmas transfer estimates supplied by the caller. They require no
hypotheses on zeros of L-functions.

## Attribution and verification

TBBnozomi adapted the prime product argument in
[logtrusoul's `abl_primeFactors_card_le_log`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ff8607e35d06ec684a7780f05b7d294d93a72f90/lean/Conjectures/Goldbach/Dyadic2kLitHighModulusGhClosure/Part008.lean#L389-L401)
from [goldbach-proofs PR #9882](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9882).
The adapted count uses a subset of prime factors with a variable lower bound.
The finite row estimates and the example are original contributions.
The source file carries no separate copyright notice.

The module and example use Lean 4.36.0 with the standard axioms
`propext`, `Classical.choice` and `Quot.sound` only. Developed with GPT-6
via Codex CLI 0.177.3. Compilation and axiom checks are automated.

## License

The [source license](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ff8607e35d06ec684a7780f05b7d294d93a72f90/LICENSE)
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
