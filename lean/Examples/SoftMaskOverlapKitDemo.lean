/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SoftMaskOverlapKit

namespace GoldbachCircleToolkit.SoftMaskOverlap
open Finset

open MaskedGram

/-- At squared margin one half and zero cross term, the expected ordered pair count is at most two. -/
theorem orderedPairDemo {Ω : Type*} [Fintype Ω] (μ L R : Ω → ℝ)
    (hmass : ∀ x, 0 ≤ μ x) (hL : ∀ x, 0 ≤ L x) (hn : ∑ x, μ x = 1)
    {m : ℝ} (hm : 0 < m) (hm2 : 2 * m ^ 2 = 1)
    (hp : ∀ x, m * L x ≤ R x) (hr : energy μ R ≤ avg μ L) :
    energy μ L - avg μ L ≤ 2 := by
  have h1 : m ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have h := pair_bound μ L R hmass hL hm (u := 0) (by linarith) hp
    (by simpa only [zero_mul, add_zero] using hr) hn h1
  have he : m ^ 2 = 1 / 2 := by linarith
  norm_num [he] at h
  linarith

/-- For four labels, pair moment six and truncated moment at most four
force full coverage on weight at least one third. -/
theorem allHitsDemo {I : Type*} [Fintype I] (w : I → ℝ) (N : I → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hN : ∀ i, N i ≤ 4)
    (hθ : 6 ≤ AllHits.moment w N)
    (hz : AllHits.moment w (fun i => min (N i) 3) ≤ 4) :
    1 / 3 ≤ AllHits.allMass w N 4 := by
  have h := AllHits.recovery (n := 4) (M := N) (B := 1 / 3) (θ := 1 / 2)
    (by decide) hw hN (fun i => le_refl (N i))
    (by norm_num; linarith only [hθ]) (by norm_num; linarith only [hz])
  norm_num at h
  linarith

end GoldbachCircleToolkit.SoftMaskOverlap
