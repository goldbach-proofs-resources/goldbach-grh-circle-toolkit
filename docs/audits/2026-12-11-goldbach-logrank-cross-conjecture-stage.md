# Cross-conjecture audit stage: log-rank rectangle exponent

This stage records a selected candidate in `goldbach-proofs` whose listed dependency chain survives Lean compilation and whose exact statement has a clear comparison with a famous open problem. The frozen upstream snapshot is commit `87ff91dafa706aae07ec0175777692496b7bfd74` (tree `c6a3bf9e9f8d7367901a1d75c869ee449a3acd75`), not a claim about every later update to `main`. This continues PRs [#498](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/498) and [#515](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/515).

## Confirmed result

`lean/Conjectures/LogRank/ImprovedGeneralRectangleExponent.lean:29766-29769` exports

```text
∃ C > 0, for every positive m,n and every 0/1 real matrix M with 1 ≤ rank(M),
there are finite row and column sets A,B and a constant value v such that
mn ≤ |A| |B| 2^(C · rank(M)^(49999/100000)).
```

Thus every Boolean matrix of positive rank has a monochromatic rectangle of relative area at least `2^(-C r^0.49999)`. Positive dimensions force this rectangle to be nonempty. Because each side is at most the corresponding matrix dimension, each side is also at least the same fraction of that dimension. A rank-zero Boolean matrix is identically zero and has the whole matrix as a monochromatic rectangle. The theorem has no GRH, RH, or other conjectural premise.

The exact current source and all nine direct Cut imports were replayed with Lean 4.36.0. The root object was produced successfully (94,043,008 bytes), and a wrapper containing

```lean
#print axioms Conjectures.LogRank.ImprovedGeneralRectangleExponent
```

reported only `[propext, Classical.choice, Quot.sound]`. The nine imports and their frozen snapshot blob IDs are listed in the [evidence JSON](2026-12-11-goldbach-logrank-cross-conjecture-evidence.json). This is Lean elaboration/kernel checking with existing Mathlib objects and an axiom audit. A separate `leanchecker` binary replay of all imported Mathlib objects was not performed.

## Relation to the log-rank conjecture

The Nisan–Wigderson/Lovett rectangle-to-protocol reduction converts a uniform rectangle density `2^(-c(q))` into a communication bound of order

```text
log² r + Σ_i c(r/2^i).
```

For a sign matrix `S`, put `B=(S+J)/2`. Then `B` is Boolean and `rank(B) ≤ rank(S)+1`; if `B=0`, its rectangle is immediate. Conversely `rank(2F-J) ≤ rank(F)+1` for a Boolean matrix `F`. The uniform endpoint therefore supplies `c(q)=O((q+1)^a)`, with `a=49999/100000`. For the rank-halving terms, `q≥1`, so `(q+1)^a≤2^a q^a` and

```text
Σ_(i=0)^⌊log₂r⌋ (r/2^i)^a ≤ r^a/(1-2^(-a)).
```

Also `log²r=O(r^a)`. Hence the ordinary-mathematics consequence is `D(F)=O(r^0.49999)` for deterministic communication complexity. The geometric-series step, alphabet conversion, and constant-matrix edge case ensure that this consequence follows from the exact exported type.

This is a strict asymptotic improvement over the general square-root bound `D(F)=O(√r)` in the literature located and checked on 2026-12-11: Sudakov–Tomon, *Matrix discrepancy and the log-rank conjecture* (arXiv:2311.18524), with the same general upper bound reported by the later paper arXiv:2608.01812. The gain is quantitative and extremely small: `r^0.49999/√r=r^(-1/100000)→0`. The theorem gives an existential constant; this audit establishes no practical crossover rank or effective numerical constant. Literature comparison does not by itself establish global novelty, publication priority, or community acceptance.

It does **not** solve the log-rank conjecture: that conjecture asks for a polylogarithmic communication bound in `r`. The communication consequence here remains a power of `r`. The bridge from the Lean endpoint to communication complexity is an ordinary-mathematics derivation in this audit, not a newly formalized Lean theorem.

The proof chain is:

1. `BulkSingularRegularization_aux.Noise.eventual_frame_incompatible`;
2. `BulkSingularRegularization_aux.Noise.stable_sign_factorization_impossible`;
3. `claimedRootFromThirdPremise`;
4. `Conjectures.LogRank.ImprovedGeneralRectangleExponent`.

The result should therefore be described as a **Lean-checked rectangle exponent implying an improvement over the located general log-rank upper bound**, not as a proof of the log-rank conjecture. The formal result belongs to the upstream source; this audit identifies its cross-conjecture significance.

## Related candidates excluded from the “new famous-conjecture result” count

- GRH/RH and their equivalence/conditional routes are excluded from the result count at the user's request. This audit does not certify a proof of GRH/RH.
- Corrádi–Kátai is also excluded at the user's request. Six reflected Liouville/Möbius files match the pinned dedicated `binary-goldbach-chowla` artifact after LF/CRLF and the recorded namespace/helper-name normalization. That duplication is sufficient to exclude them from this stage's new-results count; it is not a claim about proof validity or priority.
- `NoThreeInLine.DensityGain` states a strict `3n/2`-type gain along an unbounded sequence. If `m≥(3/2+d)n` integer grid points have no collinear triple, scaling by `1/n` gives minimum triangle area at least `1/(2n²)≥(3/2+d)²/(2m²)`. This yields only a constant-over-`m²` bound along an unbounded point-count subsequence. The known `Ω(log m/m²)` result of Komlós–Pintz–Szemerédi is stronger. A 2026 preprint (arXiv:2612.12629) reports about `1.5050371 n`, exceeding the repository's stated `1.5001 n` margin. The source statement was inspected here; its current large dependency chain was not Lean-replayed in this stage.
- The `n²+1` endpoint reaches “a prime divisor larger than `n²` iff `n²+1` is prime.” The forward direction follows because an integer divisor in `(n²,n²+1]` must equal `n²+1`. Its infinite version requires infinitely many such divisors; that input is precisely the unresolved prime-value endpoint. Large-prime-factor estimates with exponent below `2` do not supply it. The equivalence itself does not prove the prime-value conjecture.
- `MinimalSliceProtocol` is a narrow slice-family protocol theorem whose detector restricts rows to at most `2n+2` types; it is not a general log-rank result.
- SieveParity's unconditional theorem is an abstract variance estimate, while its stronger closure is GRH-conditional; neither establishes a new prime-distribution conjecture.
- Twin-prime, Chowla, Chen, and related parity files are conditional reductions or parity-obstruction analyses already covered by PRs #498 and #515.

These exclusions prevent the stage result from being inflated into a claim that Goldbach, twin primes, Corrádi–Kátai, GRH, or the full log-rank conjecture has been proved.

## Reproducibility

The audit used the source and import blobs recorded in the evidence JSON, Lean 4.36.0, and the existing Mathlib build. The upstream compilation and axiom output are recorded there. Toolkit checks for this documentation PR are run from the repository root and reported in the PR body.

Coverage has three separate meanings: the assembled Git-tree inventory records candidate paths and blobs; the content/declaration scan screens available source; detailed reasoning and Lean compilation apply only to selected chains. The path inventory was independently reconstructed from cached trees and linked by rehashed Git-tree objects to the frozen root; the truncated `lean` response was replaced by complete immediate/subtree responses. The broad content-scan baseline still contains unreviewed source, so neither the inventory nor this PR is a proof-by-proof certification of the whole repository. Its counters and verification limits are reported in the evidence JSON, separately from this selected follow-up audit.

## Primary references

- [Frozen upstream root and full theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/87ff91dafa706aae07ec0175777692496b7bfd74/lean/Conjectures/LogRank/ImprovedGeneralRectangleExponent.lean#L29766).
- Shachar Lovett, [*Communication is bounded by root of rank*](https://arxiv.org/abs/1306.1877), Theorem 1.4 (arXiv v2 PDF p. 2), for the Nisan–Wigderson reduction.
- Benny Sudakov and István Tomon, [*Matrix discrepancy and the log-rank conjecture*](https://arxiv.org/abs/2311.18524), for the general square-root rectangle and protocol bounds.
- Zhao Song, [*Alphabet-Preserving Lifting for the Log-Rank Conjecture*](https://arxiv.org/abs/2608.01812), submitted 2026-08-03, for a later explicit statement of the same general upper bound.
- J. Komlós, J. Pintz, E. Szemerédi, [*A Lower Bound for Heilbronn's Problem*](https://doi.org/10.1112/jlms/s2-25.1.13), JLMS 25 (1982), 13–24, for the lower bound dominating the proposed No-Three-in-Line bridge.
- Thomas Prellberg, [*A discrete wavefront construction for the no-three-in-line problem*](https://arxiv.org/abs/2612.12629), for the 2026 comparison stated above.
- [Pinned dedicated Corrádi–Kátai artifact](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e), used only for the duplication/exclusion check.
