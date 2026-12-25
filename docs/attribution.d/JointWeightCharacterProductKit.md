# JointWeightCharacterProductKit

Adapted from the verified proof of Conjectures.Goldbach.WeightedCharacterJointProductMoment
by GitHub contributor **nanexist**, in CGandGameEngineLearner/goldbach-proofs, commit
0c21506ea1160b2f62a21e5d7f29b02c6dfbb8a3.

Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0c21506ea1160b2f62a21e5d7f29b02c6dfbb8a3/lean/Conjectures/Goldbach/WeightedCharacterJointProductMoment.lean

The upstream source is released under **Apache License 2.0**, as is this repository;
the complete license is retained in [LICENSE](../../LICENSE). The upstream Lean file
does not contain a separate copyright or license header. Its congruent-displacement
count, character orthogonality expansion, integer-fiber expansion and axis reindexing
are adapted here with explicit attribution. This is not an independently authored
replacement for those helper proofs.

The added interfaces allow arbitrary joint amplitudes W(u,x), arbitrary joint
selectors, row envelopes M(u), and fully character-dependent amplitudes in a
separate pointwise/family estimate. Implementation assistance: OpenAI
gpt-6.1-sol, harness warp; submitted on behalf of hongwei-2026.

The averaged identity and discrepancy estimate still sum over all Dirichlet
characters and require one character-independent amplitude. The pointwise and
coupled-family estimates remove that requirement, but include the explicit
number of distinct products as a multiplier of the exact-product fiber energy.
The demonstration includes a nonseparable diagonal selector and a principal
character example proving that the multiplier cannot simply be replaced by one.
These statements do not supply a new signed prime-correlation cancellation bound
or close an upstream open proof obligation.
