# SynchronizedGramWeightsKit

[Lean source](../../lean/GoldbachCircleToolkit/SynchronizedGramWeightsKit.lean) · [Example](../../lean/Examples/SynchronizedGramWeightsKitDemo.lean) · builds on [SynchronizedGramKit](SynchronizedGramKit.md)

## Nature of the contribution

This is an original formalization by JasperHuwww (ProofMesh member), written with Claude (Anthropic, Claude Opus 5.5 in Claude Code), under Apache-2.0. No third-party proof text was incorporated.

The module imports `SynchronizedGramKit` (by @Asaiuta) and leaves it unchanged.

The mathematical source is a provisional hand-proof note from the ProofMesh project for Erdős problem 1157, titled "Localizing unsigned reversals with positive semidefinite weights". The note uses `SynchronizedGramKit` as its starting point.

Only the finite statements are formalized here. The note's asymptotic conclusions also depend on host inputs from that project: a pair-Gram estimate, triangle exclusion and a switching theorem. These are not part of the toolkit, and the module makes no claim about them.

## What the module adds to SynchronizedGramKit

`SynchronizedGramKit` proves two facts about factors `1 + gram v` applied to a kernel: they keep the quadratic form nonnegative (`tilt_list`), and they never decrease the total mass. Its `common_count` turns a mass budget into a count. The note makes four improvements, and all of them are formalized here.

1. **Halving gives genuine weights.** `halfWeight V` is the entrywise product of `(1 + gram v) / 2`.
   - For rows of norm at most one, every entry lies in `[0, 1]`, by Cauchy–Schwarz on each factor (`abs_gram_le_one`, `halfWeight_mem_Icc`).
   - Scaling `tilt_list` gives `mass K ≤ 2 ^ m * mass (K * halfWeight V)` for every kernel `K` with nonnegative form (`mass_le_mul_halfWeight`).
   - With `K = 1`, the mean weight is at least `2 ^ (-m)` (`card_sq_le_mass_halfWeight`). The mass bound does not need the norm condition.
2. **Arbitrary positive semidefinite weights.** The note does not stop at Gram products. It localizes on any symmetric positive semidefinite `0 ≤ W ≤ 1` through a top eigenvector. The finite steps are:
   - `sq_le_diag_of_sub_rankOne`: a rank-one minorant `b bᵀ ≤ W` has `b i ^ 2 ≤ W i i`;
   - `sq_sum_le_mass_on`: the mass of `W` on `S × S` is at least `(∑ i ∈ S, b i) ^ 2`;
   - `sq_entry_le`: the two-point Cauchy–Schwarz inequality;
   - `comp_le_of_dominated`: if `W * W ≤ c W`, every completion weight `∑ k, W i k * W k j` is at most `c`;
   - `triangle_mass`: the union bound that charges each triangle with a side outside `D` to the mass outside `D`.

   The spectral inputs (the top eigenvalue and `tr W³ ≥ λ³ n³`) are hypotheses.
3. **Cuts.** For any sign vector, the uncut mass is `(mass W + σᵀ W σ) / 2 ≥ mass W / 2` (`mass_le_two_mul_uncut`).
4. **Combinatorial consequences.**
   - `heavy_points_span`: if every side of every nonzero parity test has mass at least `η`, the points of mass at least `η / 2 ^ (b + 1)` affinely span `𝔽₂^b`.
   - `exists_exact_sum`: every word is then a sum of exactly as many such points as there are spanning differences.
   - `coherent_list_card_abs`: at most `(1 - ξ) / (r ^ 2 - ξ)` vectors with pairwise absolute coherence at most `ξ` respond at level `r` to a common unit probe. It flips signs and applies the one-sided bound `WeightedScoreCover.CommonPacking.packing_gap`, which is already on main. `CoherentAtomListKit.ListBound.card_mul_sub_le` gives the weaker `card · (t² − η) ≤ 1`.
   - `frame_count` and `frame_count_subspace`: the counts `L / r ^ 2` and `h L / r ^ 2` under a frame bound `L`.

## Strengthenings beyond the note

- **Partitions into `q` parts** (`mass_le_card_mul_parts`).
  - If `f c`, for `c` in a set of size `q`, is a partition of unity, then `∑ c, f cᵀ W f c ≥ mass W / q` for every kernel with nonnegative form.
  - Proof: sum `(f c - f d)ᵀ W (f c - f d) ≥ 0` over all pairs of pieces.
  - The cut bound is the case `q = 2`. A `q`-colouring keeps at least a `1 / q` share of the mass on monochromatic pairs (`mass_le_card_mul_monochromatic`).
- **Weighted Mantel inequality for completely positive weights** (`weighted_mantel`, `mass_le_two_mul_off_of_completelyPositive`).
  - For nonnegative vertex weights `v` and a symmetric triangle-free relation `D`, `2 ∑_{D(i,j)} v i v j ≤ (∑ v) ^ 2`.
  - Proof: an edge `ij` has disjoint neighbourhoods, so `d i + d j ≤ ∑ v`. Charge each edge to its endpoints and apply Cauchy–Schwarz.
  - Summing over features: every completely positive kernel `W = ∑_x v_x v_xᵀ` with `v_x ≥ 0` keeps at least half of its mass off `D`.
  - Halved Gram products of nonnegative feature vectors are completely positive (`completelyPositive_halfWeight`).
  - Signed tests are covered too (`BoundedProfile`, `completelyPositive_half_one_add_gram`, `completelyPositive_halfWeight_of_bounded_profiles`). Suppose `v i x ^ 2 ≤ μ x` with `μ ≥ 0` and `∑ μ ≤ 1`, for instance `v = √μ · s` with tests `s i x ∈ [-1, 1]` and `μ` a probability. Then the features `(√μ x ± v i x) / 2` are nonnegative, and their Gram kernel is `(∑ μ + gram v) / 2`. So `(1 + gram v) / 2` is completely positive, and so is any finite product of such factors mixed with nonnegative-feature factors. This covers matched product tests with values in `{-1, 0, 1}`. A Codex review of this PR suggested the extension.
  - So for all these weights the note's "half of the weight on good pairs" follows from triangle exclusion alone. A triangle removal step handles relations with `o(n³)` triangles; that step is not formalized here. The note's general bound from triangle exclusion is only `λ² / 3`, and its half bound needs the switching theorem.
- **Positive semidefinite is not enough** (`cycleWeight_counterexample`).
  - The 5-point weight with `1` on the diagonal and `3 / 5` between neighbours on the 5-cycle is nonnegative, positive semidefinite and takes values in `[0, 1]`. A rational `L D Lᵀ` decomposition certifies positive semidefiniteness.
  - It keeps only `5 / 11` of its mass off the triangle-free 5-cycle, so it is not completely positive.
  - This sharpens the note's pentagon example, which keeps about `0.476` of its mass off the cycle; here the share is `5 / 11 ≈ 0.455`. Among circulant weights with unit diagonal on the 5-cycle the best share is `1 / √5 ≈ 0.447`, at neighbour weight `(√5 - 1) / 2`. This optimum is not formalized.
  - Remark, not formalized: take `W = I + A / μ` for a triangle-free `d`-regular pseudorandom graph whose smallest eigenvalue is `-μ` with `μ = O(√d)`, such as Alon's construction. Then the share of mass kept off the edges tends to `0`. So for general positive semidefinite weights, triangle exclusion gives no constant share, and the note needs its spectral or switching inputs there.

## Validation

All declarations compile against Lean 4.36.0 and Mathlib. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every declaration. The proofs use `decide` only on `Fin 5` and use no `native_decide`.
