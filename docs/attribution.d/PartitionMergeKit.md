# PartitionMergeKit

Compute rank growth and exchange under elementary merges of finite partitions.

Rank counts vertices other than the least representatives. Adding an edge between distinct blocks raises the rank by one. Redundant edges are allowed in the prefix bound.

Use the prefix rank bound to control how many connected components an ordered list of edges can merge.

## Usage

Import `GoldbachCircleToolkit.PartitionMergeKit` and open `GoldbachCircleToolkit.PartitionMerge`.
The [module](../../lean/GoldbachCircleToolkit/PartitionMergeKit.lean) provides `merge_iff`, `merge_exchange`, `rk_merge`, `rk_strict`, `merge_of_lt`, `rk_conn`.
See the [worked example](../../lean/Examples/PartitionMergeKitDemo.lean) for `coverDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/PartitionMergeKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
