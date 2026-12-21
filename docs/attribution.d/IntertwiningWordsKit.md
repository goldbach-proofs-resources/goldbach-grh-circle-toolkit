# IntertwiningWordsKit

Pass from one-letter discrepancies of two nonexpansive actions to a mean-square bound for words with correlated letters.

[Lean module](../../lean/GoldbachCircleToolkit/IntertwiningWordsKit.lean) · [Worked example](../../lean/Examples/IntertwiningWordsKitDemo.lean)

For a word w, the left action is `w.foldr L J` and the right action is
`w.foldl (flip R) J`. These folds preserve the written product order.

Use `mean_word_sq` on a pseudometric space and a fixed base point J.
Every left action must commute with every right action. The order
within each side matters. For words of length n drawn from a finite
weighted sample with identical position marginals, the mean squared
word discrepancy is at most n² times the single-letter mean square.
The sample weights need not sum to one. For matrices, nonexpansiveness
of the chosen actions in the chosen metric must be proved separately.

The example allows a single random letter to occupy every position.
Another example uses a translation and a reflection to show that
dropping the cross-commutation condition can invalidate the estimate
even when every single-letter discrepancy vanishes.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The mathematics
uses metric telescoping, Cauchy–Schwarz and finite marginal identities.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. The module imports only Mathlib and uses only the standard
kernel axiom allowance. No independent human verification is claimed.
