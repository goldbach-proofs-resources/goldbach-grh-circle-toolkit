/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ShiftedPrimeFiberKit

namespace GoldbachCircleToolkit.ShiftedPrimeFiber
open Finset

/-- At a fixed positive translation, a nonnegative weight allows enlarging the image
to any finite set of cofactors. Squarefreeness is required only at the translation. -/
theorem translationDemo {h D : ℕ} (S : Finset (ℕ × ℕ × ℕ × ℕ)) (W : Finset ℕ)
    (hs : ∀ x ∈ S, x.2.1.Prime ∧ Solves 0 h x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      D < x.2.1 ∧ x.1 ∈ W)
    (hf : Squarefree h) (hb : h ≤ D ^ 2) :
    ∑ x ∈ S, Real.log x.2.1 ≤ W.card * cut h D := by
  have he := sum_log_eq_image (d := 0) (h := h) (D := D) S (fun _ => 1)
    (fun x hx => by
      obtain ⟨hp, ha, hl, _⟩ := hs x hx
      exact ⟨hp, ha, by simpa using hf, by simpa using hb, hl⟩)
  simp only [one_mul, zero_mul, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
    sum_const, nsmul_eq_mul] at he
  rw [he]
  apply mul_le_mul_of_nonneg_right
  · apply Nat.cast_le.mpr
    exact card_le_card (image_subset_iff.mpr fun x hx => (hs x hx).2.2.2)
  rw [cut_eq_tail hf]
  refine sum_nonneg fun p hp => Real.log_nonneg ?_
  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le

end GoldbachCircleToolkit.ShiftedPrimeFiber
