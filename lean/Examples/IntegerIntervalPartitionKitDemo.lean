/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.IntegerIntervalPartitionKit

namespace GoldbachCircleToolkit.IntegerIntervalPartitionDemo

open IntegerIntervalPartition
open Finset

/-- Sum an arbitrary function in groups of three to five consecutive terms.
Negative interval endpoints are allowed. -/
theorem groupedSum {A : Type*} [AddCommMonoid A] (f : ℤ → A)
    (x y : ℤ) (h : 3 ≤ (Icc x y).card) :
    ∃ I : Finset (Finset ℤ), (∑ K ∈ I, ∑ k ∈ K, f k) = ∑ k ∈ Icc x y, f k ∧
      ∀ K ∈ I, ∃ a b : ℤ, K = Icc a b ∧ 3 ≤ K.card ∧ K.card ≤ 5 := by
  obtain ⟨I, hu, hd, hs⟩ := Icc_chunks 3 (by decide) x y h
  refine ⟨I, ?_, fun K hK => ?_⟩
  · rw [← hu, sum_biUnion hd]
    rfl
  · obtain ⟨a, b, he, hlo, hhi⟩ := hs K hK
    exact ⟨a, b, he, hlo, by omega⟩

end GoldbachCircleToolkit.IntegerIntervalPartitionDemo
