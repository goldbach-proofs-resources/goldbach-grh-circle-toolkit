/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.
-/
import GoldbachCircleToolkit.MonotoneErrorKit

open GoldbachCircleToolkit.MonotoneErrorKit
namespace GoldbachCircleToolkit.MonotoneErrorKitDemo

/-- The last squared step is bounded by the average energy decrease. -/
theorem squared_steps (x energy : ℕ → ℝ) (n : ℕ)
    (dec : ∀ i < n, (x (i + 2) - x (i + 1)) ^ 2 ≤ (x (i + 1) - x i) ^ 2)
    (drop : ∀ i ≤ n, (x (i + 1) - x i) ^ 2 ≤ energy i - energy (i + 1)) :
    ((n : ℝ) + 1) * (x (n + 1) - x n) ^ 2 ≤ energy 0 - energy (n + 1) := by
  apply le_sub_iff_add_le.mpr
  exact finite_bound (w := fun i => (x (i + 1) - x i) ^ 2) (v := energy) n dec
    (fun i hi => le_sub_iff_add_le.mp (drop i hi))

/-- Fixed-depth absolute estimates give a vanishing error for the full sequence. -/
theorem vanishing_difference (x y : ℕ → ℝ) (w v : ℕ → ℕ → ℝ) (B : ℝ)
    (bounds : ∀ N, ErrorBound (w N) (v N)) (cap : ∀ N, v N 0 ≤ B)
    (fixed : ∀ n, ∃ A : ℕ, ∀ N ≥ A, |x N - y N| ≤ w N n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, ∀ N ≥ A, |x N - y N| < ε := by
  have aux := remove_depth (fun _ => True) w v B (fun N _ => bounds N)
    (fun N _ => cap N) y x y
  have est := aux (by
    intro n η hη
    obtain ⟨a, ha⟩ := fixed n
    refine ⟨a, fun N hn _ => ?_⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (ha N hn)
    constructor <;> linarith) ε he
  obtain ⟨a, ha⟩ := est
  refine ⟨a, fun N hn => abs_lt.mpr ?_⟩
  obtain ⟨hl, hu⟩ := ha N hn trivial
  constructor <;> linarith

end GoldbachCircleToolkit.MonotoneErrorKitDemo
