/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FourPhaseAscentKit
import GoldbachCircleToolkit.TwoSidedSpectralCoverKit

/-!
# From four trial values to a common cover

A state fixes one pair of spectral lists. The direction selects a nonnegative
table in those bases. The same two deletion sets must work for all directions.
The phase inequality, rather than any conclusion about a cover, is the input.
-/

namespace GoldbachCircleToolkit.FourPhaseAscent

/-- The two charges are at most b each and the common residual costs at most 8b.
A witness produced on the last trial need not be a charged step. -/
theorem coverOrWitnessDemo {X Y I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (step : X → Y → Fin 4 → X) (p score : X → ℝ) (start : X)
    (a : X → I → ℝ) (c : X → J → ℝ) (w : X → Y → I → J → ℝ)
    {N z b u : ℝ} (hN : 0 < N) (hz : 0 < z) (hb : 0 < b)
    (hu : u = z * b / (2 * N ^ 2)) (h0 : 0 ≤ p start) (hp : ∀ x, p x ≤ N)
    (ha : ∀ x i, 0 ≤ a x i) (hc : ∀ x j, 0 ≤ c x j)
    (hw : ∀ x y i j, 0 ≤ w x y i j)
    (hA : ∀ x, ∑ i, min (a x i) z ≤ score x) (hC : ∀ x, ∑ j, min (c x j) z ≤ score x)
    (havg : ∀ x, score x ≤ b → ∀ y, (∀ i, score (step x y i) ≤ b) →
      p x + u * ((∑ i, ∑ j, z / (z + a x i) * (z / (z + c x j)) * w x y i j) - b) -
        u ^ 2 * N ^ 2 / z ≤
        (p (step x y 0) + p (step x y 1) + p (step x y 2) + p (step x y 3)) / 4) :
    (∃ x, b < score x) ∨
      ∃ (x : X) (R : Finset I) (C : Finset J), ∀ y, z * (R.card + (C.card : ℝ)) +
        (∑ i with i ∉ R, ∑ j with j ∉ C, w x y i j) ≤ 10 * b := by
  by_cases H : ∃ x, b < score x
  · exact Or.inl H
  push Not at H
  let h (x : X) (y : Y) := ∑ i, ∑ j, z / (z + a x i) * (z / (z + c x j)) * w x y i j
  obtain ⟨_, x, _, _, stop⟩ := bounded_search step p score h start hN hz hb hu h0 hp
    (fun x hx y _ => havg x hx y)
  rcases stop with big | ⟨y, i, _, big⟩ | small
  · exact False.elim ((H x).not_gt big)
  · exact False.elim ((H _).not_gt big)
  obtain ⟨R, C, HR⟩ := TwoSidedSpectralCover.clipped_bound (a x) (c x) (w x) hz
    (ha x) (hc x) (hw x) ((hA x).trans (H x)) ((hC x).trans (H x)) small
  exact Or.inr ⟨x, R, C, fun y => (HR y).trans (by linarith)⟩

end GoldbachCircleToolkit.FourPhaseAscent
