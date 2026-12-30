# IntegerIntervalUnionKit

Copyright (c) 2026 heyishengrou. Released under Apache-2.0.

Original formalization by heyishengrou with OpenAI GPT-6 in Codex. It uses only Mathlib and the standard kernel axioms. No code was adapted from another repository.

For equal-width half-open intervals with integer endpoints, `card_insert_least` splits off the part strictly before the next start. This gives the capped-gap formula in `card_of_pairwise` and `card_eq`. The exact increment in `card_succ` counts gaps strictly larger than the old width, which yields `marginal_antitone`. The examples evaluate a list with a repeated negative start and show that unit growth persists.
