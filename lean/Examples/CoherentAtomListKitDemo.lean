/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CoherentAtomListKit

namespace GoldbachCircleToolkit.CoherentAtomList

open scoped ComplexConjugate

/-- Inter-label coherence at most 1/16 permits at most five labels
with an atom whose absolute response exceeds one half. -/
theorem halfThresholdDemo {L V : Type*} [Fintype L] [Fintype V]
    (atom : L → Set (V → ℂ)) (w : V → ℂ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1)
    (hd : ∀ l, ∀ f ∈ atom l, ‖∑ v, f v * conj (f v)‖ ≤ 1)
    (hoff : ∀ l k, l ≠ k → ∀ f ∈ atom l, ∀ g ∈ atom k,
      ‖∑ v, f v * conj (g v)‖ ≤ 1 / 16) :
    ∃ S : Finset L, S.card ≤ 5 ∧
      ∀ l ∉ S, ∀ f ∈ atom l, ‖∑ v, f v * w v‖ ≤ 1 / 2 := by
  obtain ⟨S, hb, hs, _⟩ := UniformList.exists_list atom w (1/16) (1/2) hw
    (by norm_num) hd hoff (by norm_num)
  refine ⟨S, ?_, hs⟩
  have : (S.card : ℝ) < 6 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast this : S.card < 6)

end GoldbachCircleToolkit.CoherentAtomList
