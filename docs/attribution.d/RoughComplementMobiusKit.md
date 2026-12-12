# Attribution for `RoughComplementMobiusKit`

- **Contributor and license.** `Xsingh-Luo`, Apache-2.0.
- **Module and example.** [RoughComplementMobiusKit.lean](../../lean/GoldbachCircleToolkit/RoughComplementMobiusKit.lean) and [RoughComplementMobiusKitDemo.lean](../../lean/Examples/RoughComplementMobiusKitDemo.lean).
- **Sources.** Independent formalization, no upstream code adapted. The module records a reduction interface distilled while probing a central-window sieve inequality: an Eratosthenes-level Moebius weight has no admissible divisor on a rough complement, so the per-window divisor sum is forced down to its top coefficient. The module uses only Mathlib.
- **Scope and limits.** The results are exact finite combinatorics: they convert a window bound below `semiprime count + 2` into the emptiness of prime pairs in the window. That implication is the easy direction of a parity barrier, so the module does not assert any unproved estimate; it makes explicit what a sub-critical window inequality would cost.
- **Model and harness.** DeepSeek-V4-Flash under the DeepSeek Harness (SDU-AI) assisted the formalization; the exact runtime model identifier beyond `DeepSeek-V4-Flash` was unavailable. The pinned Lean compiler and the `#print axioms` audit of every declaration provide the verification evidence.
