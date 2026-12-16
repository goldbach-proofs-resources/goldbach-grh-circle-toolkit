import GoldbachCircleToolkit.LogDerivAnalyticKit

/-!
# Examples for `GoldbachCircleToolkit.LogDerivAnalytic`

Four uses of the local structure of the logarithmic derivative, all on explicit polynomials.

* `analyticAtLogDerivOneAddDemo`: the logarithmic derivative of `z ↦ 1 + z` is analytic at every
  point away from the zero `-1`.
* `localPolarPartSquareDemo`: near its double zero at `1`, the logarithmic derivative of
  `(z - 1) ^ 2` is the pole `2 / (z - 1)` plus the logarithmic derivative of an analytic factor
  that does not vanish at `1`.
* `tendstoMulLogDerivSquareDemo`: `(z - 1)` times that logarithmic derivative tends to the
  order `2`.
* `logDerivAnalyticKitDemo`: after the principal part `2 / (z - 1)` is subtracted, the weighted
  logarithmic derivative `logDeriv ((z - 1) ^ 2) z * z` extends to a function `G` analytic on
  all of `ℂ`, and evaluating the identity away from `1` forces `G z = 2`.

The orders of the monomials are read off `analyticOrderAt_centeredMonomial`.
-/

namespace GoldbachCircleToolkit.LogDerivAnalyticDemo

open Filter Set
open scoped BigOperators Topology
open GoldbachCircleToolkit.LogDerivAnalytic

private theorem centeredMonomial_eq_pow (z₀ : ℂ) (n : ℕ) :
    (fun z : ℂ => (z - z₀) ^ n) = (fun x : ℂ => x - z₀) ^ n := by
  funext z
  rfl

/-- The order at `z₀` of the monomial `(z - z₀) ^ n`, as a natural number. -/
private theorem orderNatAt_centeredMonomial (z₀ : ℂ) (n : ℕ) :
    analyticOrderNatAt (fun z : ℂ => (z - z₀) ^ n) z₀ = n := by
  rw [analyticOrderNatAt, centeredMonomial_eq_pow, analyticOrderAt_centeredMonomial]
  simp

private theorem orderNeTop_centeredMonomial (z₀ : ℂ) (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (z - z₀) ^ n) z₀ ≠ ⊤ := by
  rw [centeredMonomial_eq_pow, analyticOrderAt_centeredMonomial]
  exact (by simp)

/-- The logarithmic derivative of `z ↦ 1 + z` is analytic at every point away from the zero. -/
theorem analyticAtLogDerivOneAddDemo (w : ℂ) (hw : w ≠ -1) :
    AnalyticAt ℂ (logDeriv (fun z : ℂ => 1 + z)) w :=
  analyticAt_logDeriv_of_ne_zero (analyticAt_const.add analyticAt_id)
    (by
      intro h
      apply hw
      linear_combination h)

/-- Near its double zero at `1`, the logarithmic derivative of `(z - 1) ^ 2` is the simple pole
`2 / (z - 1)` plus the logarithmic derivative of an analytic factor `A` with `A 1 ≠ 0`. -/
theorem localPolarPartSquareDemo :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 1 ∧ A 1 ≠ 0 ∧
      logDeriv (fun z : ℂ => (z - 1) ^ 2) =ᶠ[𝓝[≠] 1]
        fun z => (2 : ℂ) / (z - 1) + logDeriv A z := by
  obtain ⟨A, hA1, hA0, hlog⟩ :=
    logDeriv_local_polar_part (F := fun z : ℂ => (z - 1) ^ 2) (w := 1) (by fun_prop)
      (orderNeTop_centeredMonomial 1 2)
  refine ⟨A, hA1, hA0, ?_⟩
  rwa [orderNatAt_centeredMonomial 1 2] at hlog

/-- Multiplying by the local coordinate recovers the order: `(z - 1) * logDeriv ((z - 1) ^ 2) z`
tends to `2` as `z` tends to `1`. -/
theorem tendstoMulLogDerivSquareDemo :
    Tendsto (fun z => (z - 1) * logDeriv (fun z : ℂ => (z - 1) ^ 2) z) (𝓝[≠] 1) (𝓝 2) := by
  have h := tendsto_mul_logDeriv_eq_order (F := fun z : ℂ => (z - 1) ^ 2) (w := 1)
    (by fun_prop) (orderNeTop_centeredMonomial 1 2)
  rwa [orderNatAt_centeredMonomial 1 2] at h

/-- End to end: after the principal part `2 / (z - 1)` is subtracted, the weighted logarithmic
derivative `logDeriv ((z - 1) ^ 2) z * z` extends to a function `G` analytic on all of `ℂ`, and
`G` is identically `2` away from `1`. -/
theorem logDerivAnalyticKitDemo :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Set.univ ∧ ∀ z : ℂ, z ≠ 1 → G z = 2 := by
  obtain ⟨G, hG, hEq⟩ := logDeriv_mul_exists_analytic_remainder
    (F := fun z : ℂ => (z - 1) ^ 2) (K := fun z : ℂ => z) (U := Set.univ) (S := {1})
    (by simp) (by fun_prop) (by fun_prop)
    (fun z _ hz => Finset.mem_singleton.mpr (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)))
    (fun p hp => by
      rw [Finset.mem_singleton.mp hp]
      exact orderNeTop_centeredMonomial 1 2)
  refine ⟨G, hG, fun z hz => ?_⟩
  have h1 : z ∈ (Set.univ \ ({1} : Finset ℂ) : Set ℂ) := by
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_singleton]
    exact hz
  have h2 := hEq h1
  simp only [Finset.sum_singleton, orderNatAt_centeredMonomial 1 2, Nat.cast_ofNat] at h2
  have hlog : logDeriv (fun z : ℂ => (z - 1) ^ 2) z = (2 : ℂ) / (z - 1) := by
    have h : (fun z : ℂ => (z - 1) ^ 2) = (fun w : ℂ => w ^ 2) ∘ (fun z : ℂ => z - 1) := rfl
    rw [h, logDeriv_comp (f := fun w : ℂ => w ^ 2) (by fun_prop) (by fun_prop),
      show deriv (fun z : ℂ => z - 1) z = 1 from by simp, logDeriv_pow]
    ring
  rw [hlog] at h2
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h3 : (2 : ℂ) * z / (z - 1) = 2 + (2 : ℂ) * 1 / (z - 1) := by
    field_simp
    ring
  rw [show (2 : ℂ) / (z - 1) * z = (2 : ℂ) * z / (z - 1) by ring] at h2
  rw [h3] at h2
  exact (add_right_cancel h2).symm

end GoldbachCircleToolkit.LogDerivAnalyticDemo
