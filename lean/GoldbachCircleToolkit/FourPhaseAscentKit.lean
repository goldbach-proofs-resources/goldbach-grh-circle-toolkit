/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four trial phases with a quartic error

A search state has a bounded potential and a test for a large response. A direction
with large curvature supplies four trials. Given an averaged second-order lower
bound with a fourth-order remainder, one can either stop at a witness or charge
a definite increase in the potential. The last successful witness trial need
not increase the potential. This distinction matters for large cutoffs.

The estimate on the four trials is an input. Applications must justify it on
the chosen domain, including any normalization of trial points.
-/

namespace GoldbachCircleToolkit.FourPhaseAscent

/-- The best guaranteed quadratic gain, as a function of squared step size. -/
private theorem optimal_step {N z b : ℝ} (hN : 0 < N) (hz : 0 < z) (u : ℝ) :
    u * b - u ^ 2 * N ^ 2 / z =
      z * b ^ 2 / (4 * N ^ 2) - (u - z * b / (2 * N ^ 2)) ^ 2 * N ^ 2 / z := by
  field_simp
  ring

/-- A direction above twice the target yields a profitable phase. The lower
bound need hold only at the chosen squared step size. -/
theorem phase_gain {N z b p h u : ℝ} (hN : 0 < N) (hz : 0 < z) (hb : 0 < b)
    (hu : u = z * b / (2 * N ^ 2)) (hh : 2 * b < h) (q : Fin 4 → ℝ)
    (havg : p + u * (h - b) - u ^ 2 * N ^ 2 / z ≤
      (q 0 + q 1 + q 2 + q 3) / 4) :
    ∃ i, p + z * b ^ 2 / (4 * N ^ 2) < q i := by
  have hp : 0 < u := by rw [hu]; positivity
  have he := optimal_step (b := b) hN hz u
  rw [← hu, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, sub_zero] at he
  by_contra! heach
  linarith only [havg, he, mul_lt_mul_of_pos_left hh hp,
    heach 0, heach 1, heach 2, heach 3]

variable {X Y : Type*}

/-- A sequence of charged trials. Each one used an above-threshold direction
and actually improved the potential by more than the prescribed amount. -/
def path (step : X → Y → Fin 4 → X) (p : X → ℝ) (h : X → Y → ℝ)
    (cut gain : ℝ) (start : X) : ℕ → X → Prop
  | 0, x => x = start
  | n + 1, x => ∃ w y i, path step p h cut gain start n w ∧ cut < h w y ∧
      x = step w y i ∧ p w + gain < p x

/-- There is a bounded path ending in a stationary state, an immediate witness,
or a state with a witness among its four trials for some profitable direction.
The final witness trial is outside the charged length. -/
theorem bounded_search (step : X → Y → Fin 4 → X) (p score : X → ℝ)
    (h : X → Y → ℝ) (start : X) {N z b u : ℝ}
    (hN : 0 < N) (hz : 0 < z) (hb : 0 < b)
    (hu : u = z * b / (2 * N ^ 2)) (h0 : 0 ≤ p start) (hp : ∀ x, p x ≤ N)
    (havg : ∀ x, score x ≤ b → ∀ y, 2 * b < h x y →
      (∀ i, score (step x y i) ≤ b) →
      p x + u * (h x y - b) - u ^ 2 * N ^ 2 / z ≤
        (p (step x y 0) + p (step x y 1) + p (step x y 2) + p (step x y 3)) / 4) :
    ∃ n x, path step p h (2 * b) (z * b ^ 2 / (4 * N ^ 2)) start n x ∧
      (n : ℝ) * z * b ^ 2 ≤ 4 * N ^ 3 ∧
      (b < score x ∨ (∃ y i, 2 * b < h x y ∧ b < score (step x y i)) ∨
        ∀ y, h x y ≤ 2 * b) := by
  classical
  let g := z * b ^ 2 / (4 * N ^ 2)
  have hg : 0 < g := by dsimp [g]; positivity
  by_contra hn
  have build (n : ℕ) : ∃ x, path step p h (2 * b) g start n x ∧ (n : ℝ) * g ≤ p x := by
    induction n with
    | zero => exact ⟨start, rfl, by simpa using h0⟩
    | succ n ih =>
      obtain ⟨x, hx, hr⟩ := ih
      have hbudget : (n : ℝ) * z * b ^ 2 ≤ 4 * N ^ 3 := by
        have a := hr.trans (hp x)
        dsimp [g] at a
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at a
        linarith only [a]
      have no := fun stop => hn ⟨n, x, hx, hbudget, stop⟩
      have small : score x ≤ b := le_of_not_gt fun h' => no (.inl h')
      have bad : ∃ y, 2 * b < h x y := by
        by_contra! h'
        exact no (.inr (.inr h'))
      obtain ⟨y, hy⟩ := bad
      have bound (i) : score (step x y i) ≤ b :=
        le_of_not_gt fun hi => no (.inr (.inl ⟨y, i, hy, hi⟩))
      obtain ⟨i, hi⟩ := phase_gain hN hz hb hu hy (fun i => p (step x y i))
        (havg x small y hy bound)
      refine ⟨step x y i, ⟨x, y, i, hx, hy, rfl, hi⟩, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left hr _).trans hi.le
  obtain ⟨k, hk⟩ := exists_nat_gt (N / g)
  obtain ⟨x, _, hx⟩ := build k
  exact (not_lt_of_ge (hx.trans (hp x))) ((div_lt_iff₀ hg).mp hk)

end GoldbachCircleToolkit.FourPhaseAscent
