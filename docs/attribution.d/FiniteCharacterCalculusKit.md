# FiniteCharacterCalculusKit

Contributed by @dhw1225 under Apache-2.0. The formalization and example were written with OpenAI GPT-6 in Codex. The only dependency is Mathlib.

An orthonormal eigenbasis first gives the formula on every eigenvector, including in a multiple eigenspace. Character orthogonality gives the Parseval pairing. `char_cfc_pair` moves the operator across this pairing with Mathlib’s `Matrix.IsHermitian.star_dotProduct_mulVec_comm` and `star_dotProduct`. Counting measure is used on the group and probability measure on the character group. The example bounds the energy retained by a sharp spectral cutoff.
