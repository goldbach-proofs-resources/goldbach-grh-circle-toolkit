# Residue bounds for additive submonoids

Original formalization and example by @allezgavin with OpenAI Codex (gpt-6.3-astra), under Apache-2.0. The proof uses Mathlib’s `ZMod.cauchy_davenport` and `FrobeniusNumber`. No external proof code is used.

A list of representatives contributes one unit of growth per distinct nonzero residue until all residues occur. Each list can use a different bound on the cost of its representatives. This lets the last list be shorter when only a few more residues are needed.

The [worked example](../../lean/Examples/ResidueBudgetKitDemo.lean) uses the integers from 11 to 15. Two lists bounded by 15 and a third bounded by 13 give a total cost of 43. Every integer from 33 onward is a sum of generators. A separate bound on the number of summands rules out 32.
