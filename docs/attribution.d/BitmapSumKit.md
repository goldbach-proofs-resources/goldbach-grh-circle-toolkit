# Weighted bitmap sums

Original contribution by @beigerice with OpenAI GPT-6 in Codex. Released under Apache-2.0.

The [module](../../lean/GoldbachCircleToolkit/BitmapSumKit.lean) splits a bitmap into equal halves and sums weights at the set bits. Each right half advances the offset by the width of the left half. The proof uses Mathlib's finite sums and the bit identities for remainder and right shift.

The [examples](../../lean/Examples/BitmapSumKitDemo.lean) count common positions in a bounded window and evaluate a sum with a nonzero offset.
