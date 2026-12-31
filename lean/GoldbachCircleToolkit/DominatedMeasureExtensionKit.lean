/-
Adapted from Resolve.lean by @allezgavin at CGandGameEngineLearner/goldbach-proofs
commit f02dbc6195f3a3ba3c3965ed3fefb9f68a59a167 (merge train #15675).
This version permits arbitrary linear evaluations on a locally compact Hausdorff
space and adds the polynomial moment criterion with a support characterization.

Uses Mathlib's Riesz extension theorem (Yury Kudryashov and Frédéric Dupuis)
and the real Riesz–Markov–Kakutani representation theorem (Yoh Tanimoto and Oliver Butterley).

Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Positive functionals on dominated test families

Extend the functional first to compactly supported continuous tests and
apply the real Riesz–Markov–Kakutani theorem. A larger test supplies a
uniform bound on compact sets. Vanishing relative tails then give exact
representation on the original family. With polynomial evaluations this gives
the Riesz–Haviland criterion on closed sets and identifies the null squares
on the support of a representing probability measure.
-/

namespace GoldbachCircleToolkit.DominatedMeasureExtensionKit
open MeasureTheory Filter
open scoped Topology CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem resolve_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] X → ℝ) (L : V →ₗ[ℝ] ℝ)
    (hc : ∀ f : V, Continuous (E f))
    (hl : ∀ f : V, (∀ x : X, 0 ≤ E f x) → 0 ≤ L f)
    (hp : ∃ f : V, ∀ x : X, 0 < E f x) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧
      ∀ (u : C_c(X, ℝ)) (f : V), (∀ x, u x ≤ E f x) → (∫ x, u x ∂μ) ≤ L f := by
  obtain ⟨p, hp⟩ := hp
  let S : PointedCone ℝ (V × C_c(X, ℝ)) :=
    { carrier := {z | ∀ x, z.2 x ≤ E z.1 x}
      zero_mem' := by simp, add_mem' := fun h k x => by simpa using add_le_add (h x) (k x)
      smul_mem' := fun ⟨t, ht⟩ z h x => by
        change t * z.2 x ≤ E (t • z.1) x
        rw [map_smul]
        exact mul_le_mul_of_nonneg_left (h x) ht }
  let B := LinearMap.ker (LinearMap.snd ℝ V C_c(X, ℝ))
  let F := (L.comp (LinearMap.fst ℝ V C_c(X, ℝ))).toPMap B
  have hF : ∀ z : F.domain, z.val ∈ S → 0 ≤ F z := by
    rintro ⟨⟨w, u⟩, hu⟩ h
    change u = 0 at hu
    subst u
    exact hl w h
  have hs : ∀ y, ∃ z : F.domain, z.val + y ∈ S := by
    rintro ⟨w, u⟩
    have hu : Continuous (fun x => u x / E p x) :=
      (map_continuous u).div (hc p) fun x => (hp x).ne'
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn u.hasCompactSupport hu.continuousOn
    refine ⟨⟨(max C 0 • p - w, 0), rfl⟩, ?_⟩
    intro x
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, map_smul]
    change 0 + u x ≤ (max C 0 * E p x - E w x) + E w x
    rw [zero_add, sub_add_cancel]
    by_cases hx : x ∈ tsupport u
    · apply (div_le_iff₀ (hp x)).mp
      exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg (le_max_right _ _) (hp x).le
  obtain ⟨g, hge, hgp⟩ := riesz_extension S F hF hs
  have he (f : V) : g (f, 0) = L f := hge ⟨(f, 0), rfl⟩
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (-(g.comp (LinearMap.inr ℝ V C_c(X, ℝ)))) (by
      intro u hu
      change 0 ≤ -g (0, u)
      rw [← map_neg]
      exact hgp _ fun x => by simpa using (hu x))
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_⟩
  intro u f huf
  rw [RealRMK.integral_rieszMeasure]
  change -g (0, u) ≤ L f
  have h := hgp (f, u) huf
  rw [show (f, u) = (f, (0 : C_c(X, ℝ))) + (0, u) by simp, map_add, he] at h
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
private theorem resolve_cut (K : Set X) (hK : IsCompact K) (f : X → ℝ) (hf : Continuous f) :
    ∃ u : C_c(X, ℝ), Set.EqOn u f K ∧
      ∀ x, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u x = t * f x := by
  obtain ⟨v, hv, _, hs, hb⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  refine ⟨⟨⟨fun x => v x * f x, (map_continuous v).mul hf⟩, hs.mul_right (f' := f)⟩, ?_,
    fun x => ⟨v x, (hb x).1, (hb x).2, rfl⟩⟩
  intro x hx
  change v x * f x = f x
  rw [show v x = 1 from hv hx, one_mul]

omit [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem exhaustion (p g : X → ℝ) (hp : ∀ x, 0 < p x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cocompact X, |p x| ≤ ε * g x) :
    SigmaCompactSpace X := by
  choose K hK hb using fun n : ℕ =>
    mem_cocompact.mp (h ((n : ℝ) + 1)⁻¹ (by positivity))
  refine SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨K, hK, Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (g x / p x)
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  by_contra hx
  have hle : |p x| ≤ ((n : ℝ) + 1)⁻¹ * g x := hb n hx
  rw [abs_of_pos (hp x), le_inv_mul_iff₀ (by positivity : 0 < (n : ℝ) + 1)] at hle
  linarith [(div_lt_iff₀ (hp x)).mp hn, hp x]

/-- A linear functional positive on pointwise nonnegative tests has a measure
representation when the family contains a strictly positive test and each
test is dominated by another with a vanishing relative tail. Two tests
may have the same evaluation. -/
theorem represent {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] X → ℝ) (L : V →ₗ[ℝ] ℝ)
    (hc : ∀ f : V, Continuous (E f))
    (hl : ∀ f : V, (∀ x : X, 0 ≤ E f x) → 0 ≤ L f)
    (hp : ∃ f : V, ∀ x : X, 0 < E f x)
    (hd : ∀ f : V, ∃ g : V, (∀ x : X, |E f x| ≤ E g x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : X in cocompact X, |E f x| ≤ ε * E g x) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧
      ∀ f : V, Integrable (E f) μ ∧ (∫ x, E f x ∂μ) = L f := by
  -- Use the ratio estimate for a strictly positive test to exhaust the space.
  have : SigmaCompactSpace X := by
    obtain ⟨p, hp⟩ := hp
    obtain ⟨g, _, h⟩ := hd p
    exact exhaustion (E p) (E g) hp h
  obtain ⟨μ, hμ, hub⟩ := resolve_ext E L hc hl hp
  have hi (f : V) : Integrable (E f) μ := by
    obtain ⟨g, hg, _⟩ := hd f
    have hcov : AECover μ atTop (compactCovering X) := by
      refine ⟨ae_of_all _ fun x => ?_, fun i => (isCompact_compactCovering X i).measurableSet⟩
      obtain ⟨j, hj⟩ := exists_mem_compactCovering x
      exact (eventually_ge_atTop j).mono fun i hi => compactCovering_subset X hi hj
    refine hcov.integrable_of_integral_norm_bounded (L g)
      (fun i => (hc f).continuousOn.integrableOn_compact (isCompact_compactCovering X i)) ?_
    filter_upwards with i
    obtain ⟨u, hu, hb⟩ := resolve_cut _ (isCompact_compactCovering X i) _ (hc f).norm
    have hnn (x : X) : 0 ≤ u x := by
      obtain ⟨t, ht, _, hx⟩ := hb x
      rw [hx]
      exact mul_nonneg ht (norm_nonneg _)
    refine (setIntegral_congr_fun (μ := μ)
      (isCompact_compactCovering X i).measurableSet hu.symm).le.trans ?_
    refine (setIntegral_le_integral
      ((map_continuous u).integrable_of_hasCompactSupport u.hasCompactSupport)
      (ae_of_all _ hnn)).trans (hub u g ?_)
    intro x
    obtain ⟨t, _, ht, hx⟩ := hb x
    rw [hx]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hg x)
  refine ⟨μ, hμ, fun f => ⟨hi f, ?_⟩⟩
  obtain ⟨g, hg, he⟩ := hd f
  have hgn (x : X) : 0 ≤ E g x := (abs_nonneg _).trans (hg x)
  -- Compare a cutoff with simultaneous perturbations of the test and its integral.
  have lower (w : V)
      (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : X in cocompact X, |E w x| ≤ ε * E g x) :
      (∫ x, E w x ∂μ) ≤ L w := by
    have hbound (ε : ℝ) (hε : 0 < ε) :
        (∫ x, E w x ∂μ) ≤ L w + ε * (L g + ∫ x, E g x ∂μ) := by
      obtain ⟨K, hK, hk⟩ := mem_cocompact.mp (hw ε hε)
      obtain ⟨u, hu, hb⟩ := resolve_cut K hK _ (hc w)
      have hdiff (x : X) : |E w x - u x| ≤ ε * E g x := by
        by_cases hx : x ∈ K
        · rw [hu hx, sub_self, abs_zero]
          exact mul_nonneg hε.le (hgn x)
        obtain ⟨t, ht, ht', hu'⟩ := hb x
        rw [hu', ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht)).trans (hk hx)
      have h1 := hub u (w + ε • g) (by
        intro x
        rw [map_add, map_smul]
        change u x ≤ E w x + ε * E g x
        linarith [(abs_le.mp (hdiff x)).1])
      rw [map_add, map_smul, smul_eq_mul] at h1
      have h2 := norm_integral_le_of_norm_le (f := fun x => E w x - u x)
        ((hi g).const_mul ε) (ae_of_all _ hdiff)
      rw [integral_sub (hi w) ((map_continuous u).integrable_of_hasCompactSupport
        u.hasCompactSupport), integral_const_mul, Real.norm_eq_abs] at h2
      linarith [(abs_le.mp h2).2]
    have hlim : Tendsto (fun ε : ℝ => L w + ε * (L g + ∫ x, E g x ∂μ))
        (𝓝[>] 0) (𝓝 (L w)) := by
      simpa using (tendsto_const_nhds (x := L w) |>.add
        (((tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).mul_const (L g + ∫ x, E g x ∂μ)) :
        Tendsto _ (𝓝[>] (0 : ℝ)) _)
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε)
  refine (lower f he).antisymm ?_
  have hn := lower (-f) (by simpa using he)
  simpa [integral_neg] using hn

/-! ## Moment functionals on algebras -/

/-- For an algebra of tests it suffices to exhibit one nonnegative test
with compact sublevel sets. The constant test controls the total mass. -/
theorem represent_algebra {A : Type*} [Ring A] [Algebra ℝ A]
    (E : A →ₐ[ℝ] X → ℝ) (L : A →ₗ[ℝ] ℝ)
    (hc : ∀ f, Continuous (E f))
    (hl : ∀ f, (∀ x, 0 ≤ E f x) → 0 ≤ L f)
    (w : A) (hw : ∀ x, 0 ≤ E w x)
    (hK : ∀ R : ℝ, IsCompact {x | E w x ≤ R}) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real Set.univ = L 1 ∧
      ∀ f, Integrable (E f) μ ∧ (∫ x, E f x ∂μ) = L f := by
  have hd (f : A) :
      ∃ g, (∀ x, |E f x| ≤ E g x) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cocompact X, |E f x| ≤ ε * E g x := by
    refine ⟨(1 + w) * (1 + f ^ 2), ?_, ?_⟩
    · intro x
      simp only [map_mul, map_add, map_one, map_pow, Pi.mul_apply, Pi.add_apply,
        Pi.one_apply, Pi.pow_apply]
      have hx : |E f x| ≤ 1 + E f x ^ 2 := by
        nlinarith [sq_abs (E f x), sq_nonneg (|E f x| - 1)]
      exact hx.trans (le_mul_of_one_le_left (by positivity) (by linarith [hw x]))
    · intro ε hε
      refine mem_cocompact.mpr ⟨_, hK ε⁻¹, ?_⟩
      intro x hx
      change |E f x| ≤ ε * E ((1 + w) * (1 + f ^ 2)) x
      simp only [map_mul, map_add, map_one, map_pow, Pi.mul_apply, Pi.add_apply,
        Pi.one_apply, Pi.pow_apply, ← mul_assoc]
      have hb : 1 ≤ ε * E w x := by
        rw [mul_comm]
        exact (inv_le_iff_one_le_mul₀ hε).mp (le_of_not_ge hx)
      have hu : |E f x| ≤ 1 + E f x ^ 2 := by
        nlinarith [sq_abs (E f x), sq_nonneg (|E f x| - 1)]
      exact hu.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨μ, _, hμ⟩ := represent E.toLinearMap L hc hl ⟨1, by simp⟩ hd
  have hone := hμ 1
  change Integrable (E 1) μ ∧ (∫ x, E 1 x ∂μ) = L 1 at hone
  rw [map_one] at hone
  refine ⟨μ, (integrable_const_iff.mp hone.1).resolve_left one_ne_zero, ?_, hμ⟩
  simpa [integral_const] using hone.2

/-- The closed-set moment theorem for real multivariate polynomials.
The representing measure lives on the subtype, including for a lower-dimensional
closed set. No assumption on uniqueness of representation is made. -/
theorem polynomial_moments {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hS : IsClosed S)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hl : ∀ p, (∀ x ∈ S, 0 ≤ MvPolynomial.eval x p) → 0 ≤ L p) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ.real Set.univ = L 1 ∧
      ∀ p, Integrable (fun x : S => MvPolynomial.eval x.val p) μ ∧
        (∫ x : S, MvPolynomial.eval x.val p ∂μ) = L p := by
  let := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let E : MvPolynomial ι ℝ →ₐ[ℝ] S → ℝ :=
    AlgHom.pi (fun x : S => MvPolynomial.aeval x.val)
  have he (p : MvPolynomial ι ℝ) (x : S) : E p x = MvPolynomial.eval x.val p :=
    congrFun (MvPolynomial.aeval_eq_eval x.val) p
  have hc (p : MvPolynomial ι ℝ) : Continuous (E p) := by
    simp_rw [show E p = _ from funext (he p)]
    exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val
  let w : MvPolynomial ι ℝ := ∑ i, MvPolynomial.X i ^ 2
  have hv (x : S) : E w x = ∑ i, (x.val i)^2 := by simp [w, he]
  have hw (x : S) : 0 ≤ E w x := by rw [hv]; positivity
  have hk (R : ℝ) : IsCompact {x | E w x ≤ R} := by
    let b : ι → ℝ := fun _ => |R| + 1
    refine (hS.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc (a := -b) (b := b))).of_isClosed_subset
      (isClosed_le (hc w) continuous_const) ?_
    intro x hx
    change E w x ≤ R at hx
    rw [hv] at hx
    have h (i : ι) : |x.val i| ≤ |R| + 1 := by
      have hi : (x.val i)^2 ≤ R := le_trans
        (Finset.single_le_sum (f := fun j => (x.val j)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hx
      nlinarith [sq_abs (x.val i), le_abs_self R, sq_nonneg (|x.val i| - 1)]
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  obtain ⟨μ, hμ, h1, hm⟩ := represent_algebra E L hc
    (fun p hp => hl p fun x hx => (he p ⟨x, hx⟩) ▸ hp ⟨x, hx⟩) w hw hk
  refine ⟨μ, hμ, h1, fun p => ?_⟩
  simpa only [funext (he p)] using hm p

/-- A normalized positive polynomial functional is represented by a
probability measure. Its null squares are exactly the polynomials
vanishing everywhere on the support. This tests all polynomials on
one common set of full measure. -/
theorem polynomial_probability_iff {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hS : IsClosed S)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    (L 1 = 1 ∧ ∀ p, (∀ x ∈ S, 0 ≤ MvPolynomial.eval x p) → 0 ≤ L p) ↔
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧
      (∀ p, Integrable (fun x : S => MvPolynomial.eval x.val p) μ ∧
        (∫ x : S, MvPolynomial.eval x.val p ∂μ) = L p) ∧
      ∀ p, L (p ^ 2) = 0 ↔ ∀ x ∈ μ.support, MvPolynomial.eval x.val p = 0 := by
  constructor
  · rintro ⟨h1, hl⟩
    obtain ⟨μ, _, hm, he⟩ := polynomial_moments S hS L hl
    refine ⟨μ, ⟨(ENNReal.toReal_eq_one_iff _).mp (hm.trans h1)⟩, he, ?_⟩
    intro p
    let f : S → ℝ := fun x => MvPolynomial.eval x.val p
    have hc : Continuous f := (MvPolynomial.continuous_eval p).comp continuous_subtype_val
    have hs : Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) = L (p ^ 2) := by
      have hh : (fun x : S => MvPolynomial.eval x.val (p ^ 2)) = fun x => f x ^ 2 :=
        funext fun x => map_pow (MvPolynomial.eval x.val) p 2
      rw [← hh]
      exact he (p ^ 2)
    rw [← hs.2, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hs.1]
    constructor
    · intro h
      have hnull : {x | f x = 0} ∈ ae μ := by
        filter_upwards [h] with x hx
        exact sq_eq_zero_iff.mp hx
      exact Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) hnull
    · intro h
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      exact sq_eq_zero_iff.mpr (h x hx)
  · rintro ⟨μ, hprob, he, _⟩
    constructor
    · simpa using (he 1).2.symm
    · intro p hp
      rw [← (he p).2]
      exact integral_nonneg fun x => hp x x.property

end GoldbachCircleToolkit.DominatedMeasureExtensionKit
