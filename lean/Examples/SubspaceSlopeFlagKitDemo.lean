/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SubspaceSlopeFlagKit

/-! A rank jump at one slope excludes every optimizer of that rank
at a strictly earlier slope if the least optimizer has smaller rank. -/

namespace GoldbachCircleToolkit.SubspaceSlopeFlag.Demo

open Module

variable {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι] [FiniteDimensional K V]

/-- A strict tie at a later slope forces every earlier optimizer to have
strictly smaller dimension than the larger member of the tie. -/
theorem earlier_dimension (A : ι → V →ₗ[K] W) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {U B X Y : Submodule K V} {t s : ℝ} (ht : t < s)
    (hx : X ∈ optimizers A w U B s) (hxy : X < Y) (hy : Y ∈ optimizers A w U B s) :
    ∃ Z, IsGreatest (optimizers A w U B t) Z ∧ finrank K Z < finrank K Y := by
  obtain ⟨L, H, he, hn, _⟩ := exists_flags A hw (hx.1.1.trans (hxy.le.trans hy.1.2))
  have hle := (hn t s ht).trans ((he s).1.2 hx)
  exact ⟨H t, (he t).2, Submodule.finrank_lt_finrank_of_lt (hle.trans_lt hxy)⟩

end GoldbachCircleToolkit.SubspaceSlopeFlag.Demo
