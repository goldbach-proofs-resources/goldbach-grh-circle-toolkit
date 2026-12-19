# Attribution for `HermitianFormKit`

## Nature of the contribution

**Adapted.**  Every statement and every proof in this module is taken from the upstream
repository `CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0, the
same licence as this one).  Nothing in the module is a new statement or a new proof.  What
changed is the namespace, the module header and documentation, one bound variable name
(`R` instead of `K` for the coefficient ring of `skew_kernel_square_entry`, to avoid a
clash with the real constant `K` of `finite_matrix_duality`), the name
`finite_finset_duality` for the finite-set form of the duality (upstream reuses the name
`finite_matrix_duality` for it), and the variable names of that finite-set statement
(`κ ν` instead of `ι ν`, `C` kept).

Module: [HermitianFormKit.lean](../../lean/GoldbachCircleToolkit/HermitianFormKit.lean).
Example: [HermitianFormKitDemo.lean](../../lean/Examples/HermitianFormKitDemo.lean).

## Sources

Two non-`Cuts/` upstream files, both read in full around the quoted lines.

**Source A.**  `lean/Conjectures/Goldbach/CosetBlockModelL1.lean`, namespace `OAI.Ostmann`.
The file header says, verbatim:

> The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
> revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

Each block carries a one-line comment naming its own upstream module; those comments are
reproduced in the table.

**Source B.**  `lean/Conjectures/Goldbach/BlueKloostermanModulationV2/Pack14.lean`,
namespace `Erdos287.HolomorphicSieve`.  The file header says, verbatim:

> Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 14 of 64).
> Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
> licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
> unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
> The licence text is the file LICENSE at the root of this repository.
> Third-party copyright notices of the segments in this file:
>   Copyright 2026 UyNewNas. Licensed under Apache-2.0; see LICENSE in this directory.

and the segment used carries the comment
`-- Source: Erdos287/HolomorphicSieve/FiniteDuality.lean (github.com/Galuisss/erdos-287-lean) ; modified`.
I did not open `github.com/Galuisss/erdos-287-lean`; I reproduce the notice that
`goldbach-proofs` carries, and I cannot say whether that repository carries a copyright
line of its own.

## Declaration by declaration

| Upstream declaration | Source, line | Upstream module comment | Taken | Here |
| --- | --- | --- | --- | --- |
| `skew_kernel_square_entry` | A, 5081 | `Upstream module SkewKernelSquare` | statement and proof | `skew_kernel_square_entry` |
| `hermitian_eigenvector_left` | A, 5129 | `Upstream module HermitianEigenvector` | statement and proof | `hermitian_eigenvector_left` |
| `hermitian_eigenvector_commutator` | A, 5138 | `Upstream module HermitianEigenvector` | statement and proof | `hermitian_eigenvector_commutator` |
| `real_symmetric_quadratic_upper` | A, 5235 | `Upstream module SymmetricQuadraticBound` | statement and proof | `real_symmetric_quadratic_upper` |
| `complex_diagonal_quadratic` | A, 5298 | `Upstream module KernelEigenvalueBound` | statement and proof | `complex_diagonal_quadratic` |
| `complex_self_quadratic` | A, 5309 | `Upstream module KernelEigenvalueBound` | statement and proof | `complex_self_quadratic` |
| `hermitian_norm_bound` | A, 5389 | `Upstream module HermitianNormBound` | statement and proof | `hermitian_norm_bound` |
| `matrix_quadratic_norm_bound` | A, 5398 | `Upstream module HermitianNormBound` | statement and proof | `matrix_quadratic_norm_bound` |
| `finite_complex_cauchy_schwarz` | A, 5668 | `Upstream module FiniteMatrixDuality` | statement and proof | `finite_complex_cauchy_schwarz` |
| `finite_matrix_duality` (matrix form) | A, 5679 | `Upstream module FiniteMatrixDuality` | statement and proof | `finite_matrix_duality` |
| `norm_sum_mul_sq_le` | B, 61 | (segment comment above) | statement and proof | `norm_sum_mul_sq_le` |
| `finite_matrix_duality` (finite-set form) | B, 69 | (segment comment above) | statement and proof | `finite_finset_duality` |

Not restated from the same two files, because they depend on task-specific definitions
(`imaginaryKernelMatrix`, `cosecantKernel`, `cotangentKernel`, `sieveHalfPhase`,
`CircleSeparated`) or on hypotheses of a specific task: `imaginaryKernelMatrix` and its
three lemmas (A, 5161–5217), `kernel_eigenvalue_bound` (A, 5316), `cosecantMatrix` and
the cosecant bounds (A, 5435–5478), `sievePhaseMatrix` and `separated_additive_sieve`
(A, 5717–5742), and everything in `Pack14.lean` outside the `FiniteDuality` segment.

Which norm.  Upstream opens `Matrix.Norms.L2Operator`, so `‖A‖` in `hermitian_norm_bound`
and `matrix_quadratic_norm_bound` is the L2 operator norm
`Matrix.instL2OpNormedAddCommGroup`, a scoped instance that needs `[DecidableEq ι]`.  This
module opens the same scope at file level, so the two statements carry exactly that
instance; without the scope no `Norm (Matrix ι ι ℂ)` is synthesizable at all (checked by
`inferInstance`), so there is no other instance the statement could mean.

## How this module relates to what was already on main

`scripts/lemma_index.py dupcheck` against `main` at `55e977b` (table in the pull request):
twelve new public theorems, nine with a theorem on `main` scoring 0.45 or more outside
their module, highest score 0.79, none at 0.80 or more.  I read every hit at 0.45 or more;
none states the same thing.  They share the shape `‖∑ _ * _‖² ≤ (∑‖_‖²) · …`, which is
what the scorer sees.  The ones worth reading side by side, named in the docstrings or the
module header:

* `GoldbachCircleToolkit.SwappedSquareAndCRT3.am_gm_factorized_bound` is the single-sum
  weighted AM-GM step; `real_symmetric_quadratic_upper` is its double-sum form for a
  symmetric kernel, where symmetry is what turns the two halves into one row sum.
* `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg` is the same symmetrisation trick
  (`2 fg ≤ f² + g²`, then swap the two indices) for a nonnegative symmetric majorant;
  `cross_gram` and `cross_pairing` in that kit bound an energy by an entrywise bound on
  the Gram matrix, a different hypothesis from the row sum of `real_symmetric_quadratic_upper`.
* `GoldbachCircleToolkit.BalancedMinorArcGram.bilinear_form_le_l2_mul_frobenius` bounds the
  same double sum by the Frobenius norm of the kernel, with no symmetry hypothesis.
* `GoldbachCircleToolkit.LargeValuesRankinSieve.boas_bellman_bessel_sq` has the conclusion
  shape of `finite_finset_duality` but its hypothesis is a row-sum bound on the Gram
  matrix, not an `ℓ²` bound on the adjoint.
* `GoldbachCircleToolkit.RamareParity.cofactor_cauchy_schwarz_unit` (0.79, the closest
  hit) bounds `‖∑ c q * S q‖²` by `|Q| · ∑‖S‖²` under `‖c‖ ≤ 1`;
  `norm_sum_mul_sq_le` is the weighted Cauchy–Schwarz with both `ℓ²` norms on the right.
* `GoldbachCircleToolkit.DIProposition3.norm_quadraticForm_le_card_mul_energy` and
  `norm_quadraticForm_le_l1_sq` bound a quadratic form by a pointwise kernel bound;
  `matrix_quadratic_norm_bound` bounds it by the operator norm.

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files
that have a declaration line `theorem NAME` at the start of a line (indentation allowed):

`complex_self_quadratic` 10, `complex_diagonal_quadratic` 10, `real_symmetric_quadratic_upper` 10,
`finite_complex_cauchy_schwarz` 10, `finite_matrix_duality` 11 (the ten files of the matrix
form plus `Pack14.lean`, which uses the same name for the finite-set form),
`norm_sum_mul_sq_le` 10 (files that need not share one source; only `Pack14.lean` was read),
`hermitian_norm_bound` 10, `matrix_quadratic_norm_bound` 10, `hermitian_eigenvector_left` 10,
`hermitian_eigenvector_commutator` 10, `skew_kernel_square_entry` 10.

The counting rule matters here: a first scan required `theorem NAME` at column 0 and reported
`matrix_quadratic_norm_bound` 0 and `finite_matrix_duality` 1, both wrong (the declarations are
indented inside a section upstream).  The scan matches names; it is a guide to what recurs,
not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `complex_self_quadratic`, `complex_diagonal_quadratic` | exact quadratic form of the identity and of a real diagonal matrix |
| `real_symmetric_quadratic_upper` | `‖u* (V u)‖ ≤ (∑‖u‖²) · ∑|V|` for a real symmetric `V` |
| `finite_complex_cauchy_schwarz` | `‖u* v‖² ≤ (∑‖u‖²)(∑‖v‖²)` |
| `finite_matrix_duality`, `finite_finset_duality` | an `ℓ²` bound for the adjoint is the same bound for the map |
| `norm_sum_mul_sq_le` | weighted Cauchy–Schwarz in squared form |
| `hermitian_norm_bound` | L2 operator norm of a Hermitian matrix is at most `max |eigenvalue|` |
| `matrix_quadratic_norm_bound` | `‖u* (A u)‖ ≤ ‖A‖ · ∑‖u‖²` |
| `hermitian_eigenvector_left`, `hermitian_eigenvector_commutator` | exact cancellations along an eigenvector |
| `skew_kernel_square_entry` | algebraic square identity of a skew kernel |

## Axioms

Zero external axioms.  All twelve public theorems depend on `propext`, `Classical.choice`
and `Quot.sound` only.  The demo theorems were not audited separately;
they are consequences of the kit theorems and `decide`/`norm_num`, and the demo compiles
with zero warnings.

## Verification

All checks were run on `main` at `55e977b` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`).  The module and
the demo compile with exit code 0 and no compiler warning; `to_delivery_fragment.py` passes;
through the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the
self-contained file with one `#print axioms` line per declaration compiles once with
`12/12 axiom lines, 0 non-standard, 0 missing, sorryAx absent`, and `verify_full_mathlib.py`
passes on the first declaration.  The commands and exit codes of the repository checks (guard,
catalog, links, unit tests, the research desk's word list, and the pull-request gate run
locally) are in the pull request.  The whole-tree `verify.py` was not run locally.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I read both upstream files
around every line quoted in the table and compared each statement and proof with the text
there; I checked by `inferInstance` that no `Norm (Matrix ι ι ℂ)` exists without the
`Matrix.Norms.L2Operator` scope, so the two operator-norm statements can only mean that
instance; I compiled the module and the demo with every warning removed rather than
filtered; I read the `#print axioms` line of each of the twelve declarations; and I read
every dupcheck hit at 0.45 or more, which are the ones listed above.  Not checked: whether
`github.com/Galuisss/erdos-287-lean` carries its own copyright line (not opened), and the
nine files other than `Pack14.lean` that define `norm_sum_mul_sq_le` (not read; they may have
a different source).
