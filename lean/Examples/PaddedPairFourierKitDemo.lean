/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.
-/
import GoldbachCircleToolkit.PaddedPairFourierKit
import Mathlib.Tactic.NormNum

open Finset GoldbachCircleToolkit.PaddedPairFourierKit
namespace GoldbachCircleToolkit.PaddedPairFourierKitDemo

/-- The coefficient of degree five counts (2,3) and (4,1). -/
theorem two_pairs :
    block 8 5 {0, 2, 4} {1, 3} (fun _ => 1) (fun _ => 1) (range 8) = 2 := by
  have pad : ∀ i ∈ ({0, 2, 4} : Finset ℕ), ∀ j ∈ ({1, 3} : Finset ℕ), i + j < 8 := by
    intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    omega
  rw [pair_count (by decide) pad]
  have size : (pairs 5 {0, 2, 4} {1, 3}).card = 2 := by decide
  rw [size]
  norm_num

/-- Any frequency split recovers the weighted sum 2·3 + 4·1. -/
theorem split_weighted (K : Finset ℕ) (hK : K ⊆ range 8) :
    block 8 5 {0, 2, 4} {1, 3} (fun i => i) (fun j => j) K +
      block 8 5 {0, 2, 4} {1, 3} (fun i => i) (fun j => j) (range 8 \ K) = 10 := by
  have pad : ∀ i ∈ ({0, 2, 4} : Finset ℕ), ∀ j ∈ ({1, 3} : Finset ℕ), i + j < 8 := by
    intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    omega
  have list : pairs 5 {0, 2, 4} {1, 3} = {(2, 3), (4, 1)} := by decide
  rw [split_pairs (by decide) pad _ _ hK, list]
  norm_num

end GoldbachCircleToolkit.PaddedPairFourierKitDemo
