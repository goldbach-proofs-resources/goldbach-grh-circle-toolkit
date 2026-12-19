# CyclicDftMomentKit

Contributed by rikosellic under Apache-2.0. OpenAI GPT-6 wrote and checked the Lean code using Codex CLI 0.139.0. No human review is claimed.

This module combines Asaiuta’s [cyclic Parseval identity](../../lean/GoldbachCircleToolkit/CyclicDftMaskKit.lean) with Mathlib’s finite power mean inequality `Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`. It uses both results by import. The estimate is a consequence of these classical inequalities.
