import GoldbachCircleToolkit.RecentGoldbachSieveMomentsKit

namespace GoldbachCircleToolkit.RecentGoldbachSieveMoments

/-- Demo of `(1 + α)` inclusion: `4 = 2 + 2` satisfies `SatisfiesOnePlusAlpha (1699998 / 1000000) 4`. -/
theorem onePlusAlphaFourDemo : SatisfiesOnePlusAlpha (1699998 / 1000000) 4 :=
  satisfiesOnePlusAlpha_of_goldbach (by norm_num) Nat.prime_two Nat.prime_two (by norm_num)

/-- Demo of gluing a finite-range Goldbach check (`α₁ = 1`) with an asymptotic `(1 + α)`
hypothesis above `N₀` to obtain a uniform bound for all even `N ≥ 4`. -/
theorem onePlusAlphaAllEvenDemo {α : ℝ} {N₀ : ℕ} (hα : 1 ≤ α)
    (hfin : ∀ N : ℕ, 4 ≤ N → N ≤ N₀ → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q)
    (hasym : ∀ N : ℕ, N₀ < N → Even N → SatisfiesOnePlusAlpha α N) :
    ∀ N : ℕ, 4 ≤ N → Even N → SatisfiesOnePlusAlpha α N := by
  have hglue := satisfiesOnePlusAlpha_uniform_of_split
    (α₁ := 1) (α₂ := α) (N₀ := N₀)
    (fun N h4 hle hev => by
      rcases hfin N h4 hle hev with ⟨p, q, hp, hq, hN⟩
      exact satisfiesOnePlusAlpha_of_goldbach le_rfl hp hq hN)
    hasym
  simpa [max_eq_right hα] using hglue

/-- Demo of the even-power Markov API instantiated at `m = 2` (fourth moment). -/
theorem fourthMomentZeroExceptionalDemo {ι : Type*} [DecidableEq ι]
    (E B : Finset ι) (R M : ι → ℝ) (c : ℝ)
    (hBE : B ⊆ E) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M n) (hzero : ∀ n ∈ B, R n = 0) :
    (B.card : ℝ) * c ^ 4 ≤ ∑ n ∈ E, (R n - M n) ^ 4 := by
  simpa using exceptional_set_even_pow_zero_card_le E B R M c 2 hBE hc hM hzero

/-- Demo of the finite-endpoint affine positivity reduction on `[0, 1]`. -/
theorem finiteAffinePositivityDemo :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i ∈ ({0, 1} : Finset ℕ),
      0 < (if i = 0 then (1 : ℝ) else -1 / 2) * t + (if i = 0 then (1 / 4 : ℝ) else 1) := by
  refine (finite_affine_min_pos_on_Icc_iff ({0, 1} : Finset ℕ)
    (fun i => if i = 0 then (1 : ℝ) else -1 / 2)
    (fun i => if i = 0 then (1 / 4 : ℝ) else 1) (by norm_num)).mpr ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num

end GoldbachCircleToolkit.RecentGoldbachSieveMoments
