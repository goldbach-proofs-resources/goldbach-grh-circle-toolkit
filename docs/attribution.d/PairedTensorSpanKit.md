# PairedTensorSpanKit

Test membership of a simple tensor in the span of blocks indexed by independent left vectors.

The right subspaces may overlap, and the family need not be finite. For a nonzero right factor only those blocks containing it are available on the left. The support test covers a prescribed finitely supported coordinate vector. Pairwise disjoint right subspaces give a uniqueness criterion.

## Application

Two different left coordinates can combine on the same right line in an infinite family. The example also proves that the chosen left vector is on no single coordinate line.

Import `GoldbachCircleToolkit.PairedTensorSpanKit` and open `GoldbachCircleToolkit.PairedTensorSpan`.
Start with [`tmul_mem_block_span_iff`](../../lean/GoldbachCircleToolkit/PairedTensorSpanKit.lean).
The [worked example](../../lean/Examples/PairedTensorSpanKitDemo.lean) uses `repeated_lineDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-recover-pole-tensor-lines`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/PairedTensorSpanKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
