# Involution pairing for natural-valued sums

**Author:** Li Gonglin. **License:** Apache-2.0.

The [module](../../lean/GoldbachCircleToolkit/InvolutionPairingKit.lean) is an
original Lean formalization of an elementary pairing argument. The proof was
authored for this contribution and uses Mathlib's finite-sum reindexing theorem.

For an involution `τ` and an invariant weight `f : α → ℕ`, `pairedTerm` doubles
the weight at the lower-ranked endpoint and sets the higher-ranked weight to
zero. Equal ranks retain their original weights; this includes fixed points.
The rank need not be injective. `sum_pairedTerm` proves that the total is
unchanged by reindexing the sum and cancelling a factor of two in `ℕ`.
Any modular reduction can then be applied to the resulting equality without
requiring two to be invertible in the quotient.

`sum_group_pairedTerm` uses the involution `a ↦ a⁻¹ * c` on a finite commutative
group and any symmetric binary natural-valued weight. The
[examples](../../lean/Examples/InvolutionPairingKitDemo.lean) exercise a
two-element orbit, a fixed point, a non-injective rank, and a convolution square.

## Tools and review scope

- AI assistance: OpenAI Codex; the runtime does not expose an exact model ID.
- Harness: Codex desktop app; the exact harness version is not exposed.
- Human review: the author authorized this public contribution; no line-by-line
  human proof review has been recorded.
- Foundation: pure Mathlib under Lean 4.36.0. The allowed axiom set for the
  declaration audit is `propext`, `Classical.choice`, and `Quot.sound`.
- Executed validation results and declaration-level axiom reports accompany
  the pull request.
