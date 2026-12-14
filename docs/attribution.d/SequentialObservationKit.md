# SequentialObservationKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Consider a nonempty finite set X. There are n stages in a linear order.
At stage i the observation uᵢ determines the earlier coordinates vⱼ on X.
The full tuple of coordinates has at most R values. Suppose uᵢ takes
at most Lᵢ values and each joint fibre of (uᵢ, vᵢ) contains at most Mᵢ
points. Then

```text
|X|ⁿ ≤ R ∏ᵢ (Lᵢ Mᵢ).
```

The observation may contain additional data and the tuple may repeat.
For a uniform sample from X, conditioning on uᵢ bounds the entropy
increment by that of revealing vᵢ after its predecessors. Summing
the increments gives the entropy of the tuple. The proof only needs
the finite entropy inequalities in ProjectionEntropyKit.

The subset version allows the lower bounds on observation fibres to
hold on a larger set D. If Y is a positive lower bound there and M
bounds the joint fibres on X, then (Y |X|)ⁿ ≤ R (M |D|)ⁿ for n ≥ 1.
The example takes the three coordinate planes of a finite set of
triples and deduces the three-dimensional Loomis–Whitney inequality.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
