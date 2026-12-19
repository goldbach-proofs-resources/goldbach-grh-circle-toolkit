/-
Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Local structure of the logarithmic derivative of a holomorphic function near a
finite-order zero.

This module records how the logarithmic derivative `logDeriv F` of a function analytic at `w`
behaves near a zero at `w`: it is analytic at every point where `F` does not vanish, near a
zero of order `m` it is the simple pole `m / (z - w)` plus the logarithmic derivative of a
non-vanishing analytic factor, the product `(z - w) * logDeriv F z` recovers the order `m`
in the limit, and after the principal parts at all zeros in a finite set are subtracted the
weighted expression `logDeriv F * K` extends analytically.

Main theorems: `analyticAt_logDeriv_of_ne_zero`, `logDeriv_local_polar_part`,
`logDeriv_mul_local_polar_part`, `tendsto_mul_logDeriv_eq_order`,
`logDeriv_mul_exists_analytic_remainder`.

Attribution: adapted from `lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean`
of `CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0), namespace
`Goldbach`, lines 1807–1809, 1814–1849, 1851–1855 and 1860–1914; the same declarations recur in
25 further files of that repository.  The header of the file says, verbatim:

The analytic growth, Jensen disk, logarithmic derivative and rectangle
residue estimates are adapted from DNZJSJ, goldbach-proofs PR #2486,
commit f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f (Apache-2.0).

The statements of `analyticAt_logDeriv_of_ne_zero`, `logDeriv_mul_local_polar_part` and
`logDeriv_mul_exists_analytic_remainder`, and the structure of their proofs, are upstream's.
`logDeriv_local_polar_part` and `tendsto_mul_logDeriv_eq_order` are new statements carved out
of the upstream proof of `logDeriv_mul_local_polar_part`.  The disk factorization, the
quantitative pole expansion with a remainder bound and the zero-free logarithmic derivative
bounds of the same upstream files are already in `AnalyticDiskDivisorLogDerivKit`,
`QuantitativeLogDerivPartialFractionKit`, `ZeroFreeLogDerivBoundKit` and `AnalyticLogOnBallKit`
and are not repeated.  See `docs/attribution.d/LogDerivAnalyticKit.md`.
-/
import Mathlib

open Filter Set
open scoped BigOperators Topology

namespace GoldbachCircleToolkit.LogDerivAnalytic

/-! ### Analyticity away from the zeros -/

/-- The logarithmic derivative of a function analytic at `w` is analytic at every point `w`
where the function does not vanish.  Mathlib has no `AnalyticAt.logDeriv`; the closest shape
on this repository is `GoldbachCircleToolkit.AnalyticEstimates.analyticAt_iteratedDeriv_local`
(iterated derivatives of an analytic function are analytic), which is a different operation. -/
theorem analyticAt_logDeriv_of_ne_zero {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hFw : F w ≠ 0) : AnalyticAt ℂ (logDeriv F) w :=
  hF.deriv.div hF hFw

/-! ### The polar part at a zero of finite order -/

/-- Near a zero of `F` at `w` of finite order `m`, the logarithmic derivative of `F` is the
simple pole `m / (z - w)` plus the logarithmic derivative of an analytic factor `A` that does
not vanish at `w`; the identity holds on a punctured neighbourhood of `w`. -/
theorem logDeriv_local_polar_part {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (horder : analyticOrderAt F w ≠ ⊤) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A w ∧ A w ≠ 0 ∧
      logDeriv F =ᶠ[𝓝[≠] w] fun z => (analyticOrderNatAt F w : ℂ) / (z - w) + logDeriv A z := by
  obtain ⟨A, hA, hA0, hfactor⟩ := hF.analyticOrderAt_ne_top.mp horder
  have hfac : F =ᶠ[𝓝 w] fun z => (z - w) ^ analyticOrderNatAt F w * A z := by
    simpa only [smul_eq_mul] using hfactor
  have hz_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := by
    simpa using (eventually_mem_nhdsWithin (a := w) (s := {w}ᶜ))
  refine ⟨A, hA, hA0, ?_⟩
  filter_upwards [(logDeriv_congr_nhds hfac).filter_mono nhdsWithin_le_nhds,
    hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hA.continuousAt.eventually_ne hA0).filter_mono nhdsWithin_le_nhds, hz_ne]
  with z hdz hAz hAnz hzne
  have hD : Differentiable ℂ (fun z : ℂ => z - w) := by fun_prop
  have hlogD (z : ℂ) : logDeriv (fun z : ℂ => z - w) z = 1 / (z - w) := by
    simp [logDeriv_apply]
  have hDz : (fun z : ℂ => z - w) z ≠ 0 := sub_ne_zero.mpr hzne
  rw [hdz, logDeriv_fun_mul (f := fun z : ℂ => (z - w) ^ analyticOrderNatAt F w) (g := A) z
      (pow_ne_zero _ hDz) hAnz (hD.differentiableAt.pow _) hAz.differentiableAt,
    logDeriv_fun_pow (f := fun z : ℂ => z - w) hD.differentiableAt _, hlogD, mul_one_div]

/-- The weighted logarithmic derivative at a zero of finite order has principal part equal to
its order times the weight at that zero, divided by the local coordinate. The same formula
applies at order zero. -/
theorem logDeriv_mul_local_polar_part {F K : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (horder : analyticOrderAt F w ≠ ⊤)
    (hK : AnalyticAt ℂ K w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      (fun z => logDeriv F z * K z - (analyticOrderNatAt F w : ℂ) * K w / (z - w))
        =ᶠ[𝓝[≠] w] G := by
  obtain ⟨A, hA, hA0, hlog⟩ := logDeriv_local_polar_part hF horder
  have hz_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := by
    simpa using (eventually_mem_nhdsWithin (a := w) (s := {w}ᶜ))
  refine ⟨fun z => (analyticOrderNatAt F w : ℂ) * dslope K w z + logDeriv A z * K z, ?_, ?_⟩
  · exact (analyticAt_const.mul (hK.dslope w)).add
      ((analyticAt_logDeriv_of_ne_zero hA hA0).mul hK)
  · filter_upwards [hlog, hz_ne] with z hz hzne
    have hds : dslope K w z = (K z - K w) / (z - w) := by
      apply (eq_div_iff (sub_ne_zero.mpr hzne)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K w z
    change logDeriv F z * K z - (analyticOrderNatAt F w : ℂ) * K w / (z - w) =
      (analyticOrderNatAt F w : ℂ) * dslope K w z + logDeriv A z * K z
    rw [hz, hds]
    ring

/-- Multiplying the logarithmic derivative by the local coordinate `(z - w)` and letting `z`
tend to `w` recovers the order of the zero at `w`. -/
theorem tendsto_mul_logDeriv_eq_order {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (horder : analyticOrderAt F w ≠ ⊤) :
    Tendsto (fun z => (z - w) * logDeriv F z) (𝓝[≠] w) (𝓝 (analyticOrderNatAt F w : ℂ)) := by
  obtain ⟨A, hA, hA0, hlog⟩ := logDeriv_local_polar_part hF horder
  have hz_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := by
    simpa using (eventually_mem_nhdsWithin (a := w) (s := {w}ᶜ))
  have heq : (fun z => (z - w) * logDeriv F z) =ᶠ[𝓝[≠] w]
      fun z => (analyticOrderNatAt F w : ℂ) + (z - w) * logDeriv A z := by
    filter_upwards [hlog, hz_ne] with z hz hzne
    rw [hz]
    have hw : z - w ≠ 0 := sub_ne_zero.mpr hzne
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have hC : Tendsto (logDeriv A) (𝓝[≠] w) (𝓝 (logDeriv A w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (analyticAt_logDeriv_of_ne_zero hA hA0).continuousAt.tendsto
  have hid : Tendsto (fun z : ℂ => z - w) (𝓝[≠] w) (𝓝 (w - w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
  have h2 : Tendsto (fun z => (z - w) * logDeriv A z) (𝓝[≠] w) (𝓝 ((w - w) * logDeriv A w)) :=
    hid.mul hC
  simp only [sub_self, zero_mul] at h2
  have h3 : Tendsto (fun z : ℂ => (analyticOrderNatAt F w : ℂ) + (z - w) * logDeriv A z)
      (𝓝[≠] w) (𝓝 ((analyticOrderNatAt F w : ℂ) + 0)) :=
    tendsto_const_nhds.add h2
  simpa only [add_zero] using h3

/-! ### Subtracting the principal parts at all zeros -/

/-- The principal term `z ↦ r / (z - p)` is analytic away from `p`. -/
private theorem analyticAt_principal_term (r p z : ℂ) (hz : z ≠ p) :
    AnalyticAt ℂ (fun t : ℂ => r / (t - p)) z := by
  have hnum : AnalyticAt ℂ (fun _ : ℂ => r) z := analyticAt_const
  have hdenom : AnalyticAt ℂ (fun t : ℂ => t - p) z := by fun_prop
  exact hnum.div hdenom (sub_ne_zero.mpr hz)

/-- Subtracting all principal parts of a weighted logarithmic derivative leaves an analytic
remainder. The equality is stated away from the finitely many points where the principal parts
have poles.

`GoldbachCircleToolkit.AnalyticDiskDivisor.logDeriv_mul_exists_analytic_remainder` carries the
same name and a different statement: it assumes a factorization `f = divisorPoly Z m * g` on an
open disk, has no weight, and produces a function that is merely `DifferentiableOn`. Here the
zeros are located only through `hzeros`, the orders are `analyticOrderNatAt`, the weight `K` is
kept, `U` is any set, and the remainder is `AnalyticOnNhd` on `U`. -/
theorem logDeriv_mul_exists_analytic_remainder {F K : ℂ → ℂ} {U : Set ℂ}
    (S : Finset ℂ) (hSU : (S : Set ℂ) ⊆ U) (hF : AnalyticOnNhd ℂ F U)
    (hK : AnalyticOnNhd ℂ K U) (hzeros : ∀ z ∈ U, F z = 0 → z ∈ S)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      EqOn (fun z => logDeriv F z * K z)
        (fun z => G z + ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p / (z - p))
        (U \ (S : Set ℂ)) := by
  classical
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  have hlocal (p : ℂ) (hp : p ∈ S) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        (fun z => logDeriv F z * K z - r p / (z - p)) =ᶠ[𝓝[≠] p] g :=
    logDeriv_mul_local_polar_part (hF p (hSU hp)) (horder p hp) (hK p (hSU hp))
  choose localPart hlocalA hlocalEq using hlocal
  let regular : ℂ → ℂ := fun z => logDeriv F z * K z - ∑ p ∈ S, r p / (z - p)
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ S then localPart z hz z - ∑ p ∈ S.erase z, r p / (z - p) else regular z
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    by_cases hzS : z ∈ S
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have heq : ∀ᶠ t in 𝓝 z, t ≠ z →
          logDeriv F t * K t - r z / (t - z) = localPart z hzS t := by
        simpa using (eventually_nhdsWithin_iff.mp (hlocalEq z hzS))
      have hG : G =ᶠ[𝓝 z] fun t =>
          localPart z hzS t - ∑ p ∈ S.erase z, r p / (t - p) := by
        filter_upwards [havoid, heq] with t ht hEq
        by_cases htz : t = z
        · subst t
          simp only [G, dite_eq_left hzS]
        · have htS : t ∉ S := fun h => ht (Finset.mem_erase.mpr ⟨htz, h⟩)
          simp only [G, dite_eq_right htS, regular]
          rw [← Finset.sum_erase_add S (fun p => r p / (t - p)) hzS, ← hEq htz]
          ring
      have hA : AnalyticAt ℂ (fun t => ∑ p ∈ S.erase z, r p / (t - p)) z :=
        (S.erase z).analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (Finset.ne_of_mem_erase hp).symm
      exact ((hlocalA z hzS).sub hA).congr hG.symm
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hzS
      have hG : G =ᶠ[𝓝 z] regular := by
        filter_upwards [havoid] with t ht
        simp only [G, dite_eq_right ht]
      have hFz : F z ≠ 0 := fun hzF => hzS (hzeros z hz hzF)
      have hsum : AnalyticAt ℂ (fun t => ∑ p ∈ S, r p / (t - p)) z :=
        S.analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (fun h => hzS (h.symm ▸ hp))
      exact (((analyticAt_logDeriv_of_ne_zero (hF z hz) hFz).mul (hK z hz)).sub hsum).congr
        hG.symm
  · intro z hz
    have hzS : z ∉ S := hz.2
    change logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p)
    simp only [G, dite_eq_right hzS, regular, sub_add_cancel]

end GoldbachCircleToolkit.LogDerivAnalytic
