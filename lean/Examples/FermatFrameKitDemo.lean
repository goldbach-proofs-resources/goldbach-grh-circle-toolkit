import GoldbachCircleToolkit.FermatFrameKit

/-!
Examples of a common scale for all column choices and a support condition on stationary vectors.
-/

namespace GoldbachCircleToolkit.FermatFrameDemo

open Finset FermatFrame

open Matrix Filter

theorem cubic_frame :
    ∃ A : Fin 3 → Fin 9 → ℤ,(∀ i j,0 < A i j) ∧
      (∀ f : Fin 3 ↪ Fin 9,IsUnit (select A f)) ∧
      ∀ f : Fin 2 ↪ Fin 9,∀ x : Fin 2 → ℂ,x ≠ 0 → grad 2 (select A f) x ≠ 0 := by
  obtain ⟨A,h,pos⟩ := exists_positive 3 9 2
  exact ⟨A,pos,h.full_rank (by decide),fun f x ne z => ne (h _ (by decide) f x z)⟩

theorem support_test {d r e l : ℕ} {A : Fin d → Fin r → ℤ} (h : Good l A)
    (hl : 0 < l) (he : 0 < e) (u : Fin r → ℂ) (hu : u ≠ 0)
    (small : (active u).card ≤ d) :
    pull A e u (fun i => (powerImage A e u i)^l) ≠ 0 :=
  fun eq => (not_lt_of_ge small) (h.power_stationary hl he hu eq).2.1

theorem same_scale (d r : ℕ) :
    ∃ N : ℕ,Good 1 (entries d r N) ∧ Good 3 (entries d r N) :=
  ((good_entries d r 1).and (good_entries d r 3)).exists

end GoldbachCircleToolkit.FermatFrameDemo
