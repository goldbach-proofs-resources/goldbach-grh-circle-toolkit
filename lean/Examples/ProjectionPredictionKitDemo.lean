/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProjectionPredictionKit

namespace GoldbachCircleToolkit
/-! A sharp uniform count and a two-stage heterogeneous tail bound. -/

namespace ConditionalDemo
open Finset GoldbachCircleToolkit.MultiplicityProjection.Suffix

theorem twoExample :
    ((Finset.univ.filter fun x : Fin 2 → ZMod 2 => 1 ≤ (zeros Finset.univ x).card).card : ℝ) = 3 := by
  rw [product_uniform_tail]
  norm_num [binTail,bin,Finset.sum_filter,Finset.sum_range_succ,Fintype.card_fun,ZMod.card]

/-- Success probability at most 1/2 given the other coordinate, and an
unconditional atom bound of 1/3 for that coordinate, suffice for 2/3. -/
theorem twoStage {K : Type*} [Field K] (X : Finset (Fin 2 → K))
    (w : (Fin 2 → K) → ℝ) (N : (Fin 2 → K) → ℕ) (d : Decoder ∅ [0,1] N)
    (hc : Caps X w (fun i => if i = 0 then 1/2 else 1/3) ∅ [0,1]) :
    (∑ x ∈ X with 1 ≤ N x, w x) ≤ (∑ x ∈ X, w x) * (2/3) := by
  let p : Fin 2 → ℝ := fun i => if i = 0 then 1/2 else 1/3
  let f : ℕ → ℝ := fun n => if 1 ≤ n then 1 else 0
  have hp : ∀ i ∈ [0,1], p i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    fin_cases i <;> norm_num [p]
  have hf : Monotone f := by
    intro m n h
    unfold f
    split_ifs <;> norm_num
    omega
  have h := d.dominated X w p hp hc f hf
  have ht : trials p [0,1] f = 2/3 := by norm_num [trials,step,f,p]
  rw [ht] at h
  simpa [f,mul_ite,← sum_filter] using h

end ConditionalDemo
end GoldbachCircleToolkit
