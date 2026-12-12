/- Copyright (c) 2026 The Goldbach Circle Toolkit contributors. Apache-2.0 license. -/
import Mathlib

open Complex Set Metric Filter
open scoped BigOperators Topology

namespace GoldbachCircleToolkit.DivisorMultiplicityFactor

variable {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}

private lemma prod_pow_analyticAt (S : Finset ℂ) (k : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w => ∏ σ ∈ S, (w - σ) ^ k σ) z :=
  Finset.analyticAt_fun_prod S (fun _ _ => (analyticAt_id.sub analyticAt_const).pow _)

private lemma prod_pow_ne_zero {S : Finset ℂ} {k : ℂ → ℕ} {z : ℂ} (h : ∀ σ ∈ S, z ≠ σ) :
    (∏ σ ∈ S, (z - σ) ^ k σ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun σ hσ => pow_ne_zero _ (sub_ne_zero.mpr (h σ hσ)))

private lemma orderAt_ne_top (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) {ρ : ℂ} (hρ : ρ ∈ Metric.ball c R) :
    analyticOrderAt f ρ ≠ ⊤ := by
  rintro htop
  obtain ⟨x, hx, hxne⟩ := hne
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hρ)
  exact hxne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_ball hR).isPreconnected hρ (analyticOrderAt_eq_top.mp htop) hx)

private lemma orderNatAt_ne_zero (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) {ρ : ℂ} (hρ : ρ ∈ Metric.ball c R)
    (hzero : f ρ = 0) : analyticOrderNatAt f ρ ≠ 0 := by
  intro h0
  have hcast : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) = analyticOrderAt f ρ :=
    Nat.cast_analyticOrderNatAt (orderAt_ne_top hf hne hρ)
  rw [h0, Nat.cast_zero] at hcast
  exact ((hf ρ hρ).analyticOrderAt_eq_zero.mp hcast.symm) hzero

/-- Multiplicity-aware divisor factorization for a prescribed finite zero set. -/
theorem exists_prod_factor (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) (Z : Finset ℂ)
    (hZ : (↑Z : Set ℂ) = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0}) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z ∈ Metric.ball c R,
        f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  have hmem : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall c r ∧ f ρ = 0 := fun ρ hρ => by
    have h1 : ρ ∈ (↑Z : Set ℂ) := hρ; rw [hZ] at h1; exact h1
  have hball : ∀ ρ ∈ Z, ρ ∈ Metric.ball c R :=
    fun ρ hρ => Metric.closedBall_subset_ball hrR (hmem ρ hρ).1
  have hzero : ∀ ρ ∈ Z, f ρ = 0 := fun ρ hρ => (hmem ρ hρ).2
  have htop : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ := fun ρ hρ => orderAt_ne_top hf hne (hball ρ hρ)
  have hpos : ∀ ρ ∈ Z, analyticOrderNatAt f ρ ≠ 0 :=
    fun ρ hρ => orderNatAt_ne_zero hf hne (hball ρ hρ) (hzero ρ hρ)
  set P : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ with hP
  set q : ℂ → ℂ := fun z => f z / P z with hq
  set G : ℂ → ℂ := fun z => if z ∈ Z then limUnder (𝓝[≠] z) q else q z with hG
  have hP_an : ∀ z, AnalyticAt ℂ P z := fun z => prod_pow_analyticAt Z (fun σ => analyticOrderNatAt f σ) z
  have hP_ne : ∀ z, z ∉ Z → P z ≠ 0 := fun z hz =>
    prod_pow_ne_zero (fun σ hσ => by rintro rfl; exact hz hσ)
  have key : ∀ ρ ∈ Z, AnalyticAt ℂ G ρ ∧ G ρ ≠ 0 := by
    intro ρ hρ
    obtain ⟨h, hh_an, hh_ne, hh_eq0⟩ :=
      (hf ρ (hball ρ hρ)).analyticOrderAt_ne_top.mp (htop ρ hρ)
    have hh_eq : f =ᶠ[𝓝 ρ] (fun z => (z - ρ) ^ analyticOrderNatAt f ρ * h z) := by
      simpa [smul_eq_mul] using hh_eq0
    set Q : ℂ → ℂ := fun z => ∏ σ ∈ Z.erase ρ, (z - σ) ^ analyticOrderNatAt f σ with hQ
    have hQ_an : AnalyticAt ℂ Q ρ :=
      prod_pow_analyticAt (Z.erase ρ) (fun σ => analyticOrderNatAt f σ) ρ
    have hQρ : Q ρ ≠ 0 := prod_pow_ne_zero (fun σ hσ => Ne.symm (Finset.mem_erase.mp hσ).1)
    have hPsplit : ∀ z, P z = (z - ρ) ^ analyticOrderNatAt f ρ * Q z := fun z => by
      rw [hP, hQ]
      exact (Finset.mul_prod_erase Z (fun σ => (z - σ) ^ analyticOrderNatAt f σ) hρ).symm
    have hcl : ((↑(Z.erase ρ) : Set ℂ))ᶜ ∈ 𝓝 ρ := (Z.erase ρ).finite_toSet.isClosed.compl_mem_nhds (by simp)
    have hQ_ev : ∀ᶠ z in 𝓝 ρ, Q z ≠ 0 := hQ_an.continuousAt.eventually_ne hQρ
    have hdiv : ∀ z, z ≠ ρ → Q z ≠ 0 → f z = (z - ρ) ^ analyticOrderNatAt f ρ * h z →
        q z = h z / Q z := by
      intro z hzρ hQz hfz
      have hne : (z - ρ) ^ analyticOrderNatAt f ρ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzρ)
      simp only [hq, hPsplit z, hfz]
      exact mul_div_mul_left (h z) (Q z) hne
    have hq_ev : q =ᶠ[𝓝[≠] ρ] (fun z => h z / Q z) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hQ_ev,
        hh_eq.filter_mono nhdsWithin_le_nhds] with z hzρ hQz hfz
      exact hdiv z hzρ hQz hfz
    have hq_tend : Tendsto q (𝓝[≠] ρ) (𝓝 (h ρ / Q ρ)) := Tendsto.congr' hq_ev.symm
      ((hh_an.div hQ_an hQρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hGρ : G ρ = h ρ / Q ρ := by
      simp only [hG]; rw [ite_eq_left hρ]; exact hq_tend.limUnder_eq
    have hG_ev : G =ᶠ[𝓝 ρ] (fun z => h z / Q z) := by
      filter_upwards [hcl, hQ_ev, hh_eq] with z hzE hQz hfz
      by_cases hzρ : z = ρ
      · subst hzρ; exact hGρ
      · have hzZ : z ∉ Z := by
          intro hzin
          refine hzE ?_
          rw [Finset.mem_coe]
          exact Finset.mem_erase.mpr ⟨hzρ, hzin⟩
        simp only [hG]
        rw [ite_eq_right hzZ]
        exact hdiv z hzρ hQz hfz
    exact ⟨AnalyticAt.congr (hh_an.div hQ_an hQρ) hG_ev.symm, by rw [hGρ]; exact div_ne_zero hh_ne hQρ⟩
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball c R) := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · exact (key z hzZ).1
    · refine AnalyticAt.congr ((hf z hz).div (hP_an z) (hP_ne z hzZ)) ?_
      filter_upwards [(Z.finite_toSet.isClosed).compl_mem_nhds hzZ] with w hw
      have hwZ : w ∉ Z := by simpa using hw
      simp only [hG, Pi.div_apply]
      rw [ite_eq_right hwZ]
  have hG_id : ∀ z ∈ Metric.ball c R, f z = P z * G z := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · have hPz : P z = 0 := by
        rw [hP]
        exact Finset.prod_eq_zero hzZ (by rw [sub_self]; exact zero_pow (hpos z hzZ))
      rw [hzero z hzZ, hPz, zero_mul]
    · have hPz := hP_ne z hzZ
      have hGz : G z = q z := by simp only [hG]; rw [ite_eq_right hzZ]
      rw [hGz, hq, mul_comm, div_mul_cancel₀ (f z) hPz]
  exact ⟨G, hG_an, fun ρ hρ => (key ρ hρ).2,
    fun z hz => by simpa only [hP] using hG_id z hz⟩

/-- Multiplicity-aware zero factorization on a disk: the zeros of a nonzero analytic function
in the closed disk are finitely many, and the cofactor is analytic and nowhere zero there. -/
theorem exists_divisorPoly_factor (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ),
      (↑Z : Set ℂ) = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0} ∧
      AnalyticOnNhd ℂ g (Metric.ball c R) ∧
      (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z ∈ Metric.ball c R,
        f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  obtain ⟨x, hx, hxne⟩ := hne
  have hmem := Filter.codiscreteWithin_mono (Metric.closedBall_subset_ball hrR)
    (hf.preimage_zero_mem_codiscreteWithin hxne hx (isConnected_ball (lt_trans hr hrR)))
  have hfin : ({ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0}).Finite := by
    have hset : Metric.closedBall c r \ {z : ℂ | f z ≠ 0}
        = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0} := by
      ext ρ; simp [Set.mem_sdiff]
    rw [← hset]
    exact (isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hmem
  obtain ⟨g, hg_an, hg_ne, hg_id⟩ :=
    exists_prod_factor hrR hf ⟨x, hx, hxne⟩ hfin.toFinset (by rw [hfin.coe_toFinset])
  exact ⟨hfin.toFinset, g, by rw [hfin.coe_toFinset], hg_an, hg_ne, hg_id⟩

end GoldbachCircleToolkit.DivisorMultiplicityFactor
