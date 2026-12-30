/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.NonzeroResidueBiasKit

namespace GoldbachCircleToolkit.NonzeroResidueBias

open Finset Centering

/-- For a unit impulse at one, all three nonzero numerators modulo four
contribute to the mean, even the numerator two. -/
theorem compositeMeanDemo (a : (ZMod 4)ˣ) :
    (∑ r ∈ univ.erase (0 : ZMod 4), K a {1} (fun _ => 1) r) = -1 := by
  have h := centered a {1} (fun _ => 1) (by decide)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_nonzero] at h
  rw [sub_eq_zero.mp h]
  have hm : (({1} : Finset ℕ).filter fun v => 4 ∣ v).card = 0 := by decide
  norm_num [bias, hm]

end GoldbachCircleToolkit.NonzeroResidueBias
