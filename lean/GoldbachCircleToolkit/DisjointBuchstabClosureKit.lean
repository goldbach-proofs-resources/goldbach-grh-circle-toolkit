/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherenceKit

/-!
# Disjoint Buchstab Partition and Minor-Arc M_{2,4} Support Closure

Pure-Mathlib formalization of:
1. `minFac_partition_finset`: pairwise disjoint partition of `z₀`-rough composites in `(z₀, N]`
   into fibers `disjointLayer N z₀ p` indexed by primes `p ∈ (z₀, √N]`, with cofactor
   characterization `disjointLayer_mem_iff_cofactor`.
2. `disjoint_buchstab_energy_le`: quadratic `L²` energy bound for weights supported on the union
   of disjoint layers.
3. `integral_mul_sq_le_mul_integral`, `minor_arc_cauchy_schwarz_m24`,
   `cs_support_lower_of_major_minor_m24`, and `cs_density_ratio_of_major_minor_m24`:
   measure-theoretic Cauchy–Schwarz decoupling and generic density-ratio support lower bounds
   (reusing `DiscreteMomentAndCarryDecoherenceKit.finset_cs_support_lower`).
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.DisjointBuchstabClosure

open Finset MeasureTheory
open GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherence (finset_cs_support_lower)

/-- Composite integers in `(z₀, N]` whose smallest prime factor exceeds `z₀`. -/
def roughComposite (N z₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc z₀ N).filter (fun n => ¬ n.Prime ∧ z₀ < n.minFac)

/-- The fiber of `roughComposite N z₀` with smallest prime factor equal to `p`. -/
def disjointLayer (N z₀ p : ℕ) : Finset ℕ :=
  (roughComposite N z₀).filter (fun n => n.minFac = p)

/-- Candidate prime cutoffs `p ∈ (z₀, √N]`. -/
def primeCutoffSet (N z₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc z₀ (Nat.sqrt N)).filter Nat.Prime

/-- Distinct prime indices yield pairwise disjoint fibers. -/
theorem disjointLayer_disjoint (N z₀ p₁ p₂ : ℕ) (hne : p₁ ≠ p₂) :
    Disjoint (disjointLayer N z₀ p₁) (disjointLayer N z₀ p₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [disjointLayer, Finset.mem_filter] at hn₁ hn₂
  exact hne (hn₁.2.symm.trans hn₂.2)

/-- Every `n ∈ roughComposite N z₀` (with `1 ≤ z₀`) has `n.minFac ∈ primeCutoffSet N z₀`. -/
theorem minFac_mem_primeCutoffSet_of_mem_roughComposite {N z₀ n : ℕ} (hz : 1 ≤ z₀)
    (hn : n ∈ roughComposite N z₀) :
    n.minFac ∈ primeCutoffSet N z₀ := by
  simp only [roughComposite, Finset.mem_filter, Finset.mem_Ioc] at hn
  rcases hn with ⟨⟨hzn, hnN⟩, hnotp, hmin⟩
  have hpos : 0 < n := by omega
  have hne1 : n ≠ 1 := by omega
  have hprime : n.minFac.Prime := Nat.minFac_prime hne1
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hpos hnotp
  have hle_sqrt : n.minFac ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    nlinarith
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmin, hle_sqrt⟩, hprime⟩

/-- Exact pairwise-disjoint covering identity for `roughComposite N z₀` by `Nat.minFac`. -/
theorem minFac_partition_finset (N z₀ : ℕ) (hz : 1 ≤ z₀) :
    roughComposite N z₀ = (primeCutoffSet N z₀).biUnion (disjointLayer N z₀) := by
  ext n
  constructor
  · intro hn
    refine Finset.mem_biUnion.mpr ⟨n.minFac, minFac_mem_primeCutoffSet_of_mem_roughComposite hz hn, ?_⟩
    exact Finset.mem_filter.mpr ⟨hn, rfl⟩
  · intro hn
    rcases Finset.mem_biUnion.mp hn with ⟨_, _, hlayer⟩
    exact (Finset.mem_filter.mp hlayer).1

/-- Cardinality decomposition across the disjoint `Nat.minFac` layers. -/
theorem roughComposite_card_eq_sum_layers (N z₀ : ℕ) (hz : 1 ≤ z₀) :
    (roughComposite N z₀).card =
      ∑ p ∈ primeCutoffSet N z₀, (disjointLayer N z₀ p).card := by
  rw [minFac_partition_finset N z₀ hz, Finset.card_biUnion]
  intro p₁ _ p₂ _ hne
  exact disjointLayer_disjoint N z₀ p₁ p₂ hne

/-- Additive decomposition of any function summed over `roughComposite N z₀`. -/
theorem sum_roughComposite_eq_sum_layers {α : Type*} [AddCommMonoid α]
    (N z₀ : ℕ) (hz : 1 ≤ z₀) (f : ℕ → α) :
    ∑ n ∈ roughComposite N z₀, f n =
      ∑ p ∈ primeCutoffSet N z₀, ∑ n ∈ disjointLayer N z₀ p, f n := by
  rw [minFac_partition_finset N z₀ hz, Finset.sum_biUnion]
  intro p₁ _ p₂ _ hne
  exact disjointLayer_disjoint N z₀ p₁ p₂ hne

/-- Cofactor characterization of each fiber `disjointLayer N z₀ p` for `p ∈ primeCutoffSet N z₀`:
`n` belongs to the `p`-layer iff `n ∈ (z₀, N]`, `p ∣ n`, `p ≤ (n / p).minFac`, and `2 ≤ n / p`. -/
theorem disjointLayer_mem_iff_cofactor {N z₀ p n : ℕ}
    (hp : p ∈ primeCutoffSet N z₀) :
    n ∈ disjointLayer N z₀ p ↔
      n ∈ Finset.Ioc z₀ N ∧ p ∣ n ∧ p ≤ (n / p).minFac ∧ 2 ≤ n / p := by
  have hp_mem := Finset.mem_filter.mp hp
  have hp_gt : z₀ < p := (Finset.mem_Ioc.mp hp_mem.1).1
  have hp_prime : p.Prime := hp_mem.2
  constructor
  · intro hn
    simp only [disjointLayer, roughComposite, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨⟨hnIoc, hnotp, _⟩, hmf⟩
    have hdvd : p ∣ n := hmf ▸ Nat.minFac_dvd n
    have hn_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hn_pos : 0 < n := by linarith [hnIoc.1]
    have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hdvd
    have hq_pos : 0 < n / p := Nat.div_pos hp_le_n hp_prime.pos
    have hq_ne1 : n / p ≠ 1 := by
      intro hq1
      rw [hq1, mul_one] at hn_eq
      rw [← hn_eq] at hnotp
      exact hnotp hp_prime
    have hq_ge2 : 2 ≤ n / p := by omega
    have hq_mf_prime : (n / p).minFac.Prime := Nat.minFac_prime hq_ne1
    have hq_dvd_n : n / p ∣ n := ⟨p, by rw [mul_comm, hn_eq]⟩
    have hq_mf_dvd : (n / p).minFac ∣ n :=
      dvd_trans (Nat.minFac_dvd (n / p)) hq_dvd_n
    have hmf_le : n.minFac ≤ (n / p).minFac :=
      Nat.minFac_le_of_dvd hq_mf_prime.two_le hq_mf_dvd
    rw [hmf] at hmf_le
    exact ⟨Finset.mem_Ioc.mpr hnIoc, hdvd, hmf_le, hq_ge2⟩
  · rintro ⟨hnIoc, hdvd, hmf_le, hq_ge2⟩
    have hn_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hnotp : ¬ n.Prime := by
      rw [← hn_eq]
      exact Nat.not_prime_mul hp_prime.ne_one (by omega)
    have hmf_le_p : n.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hdvd
    have hp_le_mf : p ≤ n.minFac := by
      have hn_ne1 : n ≠ 1 := by
        have : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime hn_ne1
      have hmf_dvd_mul : n.minFac ∣ p * (n / p) := hn_eq.symm ▸ Nat.minFac_dvd n
      rcases hmf_prime.dvd_mul.mp hmf_dvd_mul with hdp | hdq
      · have := (Nat.dvd_prime hp_prime).mp hdp
        rcases this with h1 | rfl
        · exact absurd h1 hmf_prime.ne_one
        · exact le_rfl
      · exact hmf_le.trans (Nat.minFac_le_of_dvd hmf_prime.two_le hdq)
    have hmf_eq : n.minFac = p := le_antisymm hmf_le_p hp_le_mf
    simp only [disjointLayer, roughComposite, Finset.mem_filter]
    exact ⟨⟨hnIoc, hnotp, hmf_eq ▸ hp_gt⟩, hmf_eq⟩

/-- L² energy upper bound on `roughComposite N z₀` itself. -/
theorem disjoint_buchstab_energy_on_layers_le (N z₀ : ℕ) (w : ℕ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hbd : ∀ n ∈ roughComposite N z₀, |w n| ≤ B) :
    ∑ n ∈ roughComposite N z₀, (w n) ^ 2 ≤ B ^ 2 * ((roughComposite N z₀).card : ℝ) := by
  calc
    ∑ n ∈ roughComposite N z₀, (w n) ^ 2
        ≤ ∑ _n ∈ roughComposite N z₀, B ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 : |w n| ≤ B := hbd n hn
          have h2 : (w n) ^ 2 = |w n| ^ 2 := (sq_abs (w n)).symm
          rw [h2]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ((roughComposite N z₀).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = B ^ 2 * ((roughComposite N z₀).card : ℝ) := mul_comm _ _

/-- If `w` is supported on the disjoint union of layers `(primeCutoffSet N z₀).biUnion (disjointLayer N z₀)`
and bounded by `B` on that union, then `∑ n ∈ U, (w n)^2 ≤ B^2 * ∑ p, (disjointLayer N z₀ p).card`. -/
theorem disjoint_buchstab_energy_le (N z₀ : ℕ) (hz : 1 ≤ z₀)
    (U : Finset ℕ) (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsupp : ∀ n ∈ U, n ∉ (primeCutoffSet N z₀).biUnion (disjointLayer N z₀) → w n = 0)
    (hbd : ∀ n ∈ (primeCutoffSet N z₀).biUnion (disjointLayer N z₀), |w n| ≤ B) :
    ∑ n ∈ U, (w n) ^ 2 ≤
      B ^ 2 * ∑ p ∈ primeCutoffSet N z₀, ((disjointLayer N z₀ p).card : ℝ) := by
  classical
  have hpart := minFac_partition_finset N z₀ hz
  have hsub : U.filter (fun n => n ∈ roughComposite N z₀) ⊆ roughComposite N z₀ := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hsum_eq :
      ∑ n ∈ U, (w n) ^ 2 = ∑ n ∈ U.filter (fun n => n ∈ roughComposite N z₀), (w n) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hmem : n ∈ roughComposite N z₀
    · simp [hmem]
    · have hmem' : n ∉ (primeCutoffSet N z₀).biUnion (disjointLayer N z₀) := by
        simpa [← hpart] using hmem
      simp [hmem, hsupp n hn hmem']
  have hle_rough :
      ∑ n ∈ U.filter (fun n => n ∈ roughComposite N z₀), (w n) ^ 2 ≤
        ∑ n ∈ roughComposite N z₀, (w n) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro n _ _
    exact sq_nonneg (w n)
  have hlayer := disjoint_buchstab_energy_on_layers_le N z₀ w B hB (fun n hn =>
    hbd n (hpart ▸ hn))
  have hcard :
      ((roughComposite N z₀).card : ℝ) =
        ∑ p ∈ primeCutoffSet N z₀, ((disjointLayer N z₀ p).card : ℝ) := by
    exact_mod_cast roughComposite_card_eq_sum_layers N z₀ hz
  calc
    ∑ n ∈ U, (w n) ^ 2
        = ∑ n ∈ U.filter (fun n => n ∈ roughComposite N z₀), (w n) ^ 2 := hsum_eq
    _ ≤ ∑ n ∈ roughComposite N z₀, (w n) ^ 2 := hle_rough
    _ ≤ B ^ 2 * ((roughComposite N z₀).card : ℝ) := hlayer
    _ = B ^ 2 * ∑ p ∈ primeCutoffSet N z₀, ((disjointLayer N z₀ p).card : ℝ) := by rw [hcard]


/-- Elementary measure-theoretic Cauchy–Schwarz via quadratic nonnegativity. -/
theorem integral_mul_sq_le_mul_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (a b : α → ℝ)
    (ha : IntegrableOn (fun x => (a x) ^ 2) S μ)
    (hb : IntegrableOn (fun x => (b x) ^ 2) S μ)
    (hab : IntegrableOn (fun x => a x * b x) S μ) :
    (∫ x in S, a x * b x ∂μ) ^ 2 ≤
      (∫ x in S, (a x) ^ 2 ∂μ) * (∫ x in S, (b x) ^ 2 ∂μ) := by
  set A := ∫ x in S, (a x) ^ 2 ∂μ
  set B := ∫ x in S, (b x) ^ 2 ∂μ
  set C := ∫ x in S, a x * b x ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnonneg : 0 ≤ ∫ x in S, (t * a x - b x) ^ 2 ∂μ :=
      setIntegral_nonneg hS (fun _ _ => sq_nonneg _)
    have h1 : IntegrableOn (fun x => t ^ 2 * (a x) ^ 2) S μ := ha.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun x => 2 * t * (a x * b x)) S μ := hab.const_mul (2 * t)
    have hadd := integral_add (μ := μ.restrict S) (h1.sub h2) hb
    have hsub := integral_sub (μ := μ.restrict S) h1 h2
    have hm1 : ∫ x in S, t ^ 2 * (a x) ^ 2 ∂μ = t ^ 2 * A := integral_const_mul (t ^ 2) _
    have hm2 : ∫ x in S, 2 * t * (a x * b x) ∂μ = 2 * t * C := integral_const_mul (2 * t) _
    have hint :
        ∫ x in S, (t * a x - b x) ^ 2 ∂μ =
          t ^ 2 * A - 2 * t * C + B := by
      calc
        ∫ x in S, (t * a x - b x) ^ 2 ∂μ
            = ∫ x in S, (t ^ 2 * (a x) ^ 2 - 2 * t * (a x * b x)) + (b x) ^ 2 ∂μ := by
              congr 1; ext x; ring
        _ = (∫ x in S, t ^ 2 * (a x) ^ 2 - 2 * t * (a x * b x) ∂μ) + B := hadd
        _ = ((∫ x in S, t ^ 2 * (a x) ^ 2 ∂μ) - ∫ x in S, 2 * t * (a x * b x) ∂μ) + B := by
              rw [hsub]
        _ = t ^ 2 * A - 2 * t * C + B := by rw [hm1, hm2]
    linarith
  have hA_nonneg : 0 ≤ A := setIntegral_nonneg hS (fun _ _ => sq_nonneg _)
  by_cases hA0 : A = 0
  · by_cases hC0 : C = 0
    · rw [hC0, hA0]
      norm_num
    · have hq := hquad ((B + 1) / (2 * C))
      rw [hA0] at hq
      have hcalc : ((B + 1) / (2 * C)) ^ 2 * 0 - 2 * ((B + 1) / (2 * C)) * C + B = -1 := by
        field_simp [hC0]
        ring
      linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hq := hquad (C / A)
    have hcalc : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
      field_simp [hA_pos.ne']
      ring
    have hmul : 0 ≤ A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) := mul_nonneg hA_pos.le hq
    rw [hcalc] at hmul
    linarith

/-- Minor-arc Cauchy–Schwarz decoupling into `L²` energy and coupled fourth moment `M₂₄`. -/
theorem minor_arc_cauchy_schwarz_m24 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m_arc : Set α} (hm_meas : MeasurableSet m_arc) (sSq gSq : α → ℝ)
    (hs : ∀ x ∈ m_arc, 0 ≤ sSq x)
    (_hg : ∀ x ∈ m_arc, 0 ≤ gSq x)
    (hi1 : IntegrableOn sSq m_arc μ)
    (hi2 : IntegrableOn (fun x => sSq x * gSq x) m_arc μ)
    (hi3 : IntegrableOn (fun x => sSq x * (gSq x) ^ 2) m_arc μ) :
    ∫ x in m_arc, sSq x * gSq x ∂μ ≤
      Real.sqrt ((∫ x in m_arc, sSq x ∂μ) * (∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ)) := by
  let a : α → ℝ := fun x => Real.sqrt (sSq x)
  let b : α → ℝ := fun x => Real.sqrt (sSq x) * gSq x
  have ha_sq : IntegrableOn (fun x => (a x) ^ 2) m_arc μ := by
    refine hi1.congr_fun ?_ hm_meas
    intro x hx
    exact (Real.sq_sqrt (hs x hx)).symm
  have hb_sq : IntegrableOn (fun x => (b x) ^ 2) m_arc μ := by
    refine hi3.congr_fun ?_ hm_meas
    intro x hx
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hs x hx)]
  have hab : IntegrableOn (fun x => a x * b x) m_arc μ := by
    refine hi2.congr_fun ?_ hm_meas
    intro x hx
    dsimp [a, b]
    calc
      sSq x * gSq x = (Real.sqrt (sSq x) * Real.sqrt (sSq x)) * gSq x := by
        rw [Real.mul_self_sqrt (hs x hx)]
      _ = Real.sqrt (sSq x) * (Real.sqrt (sSq x) * gSq x) := by ring
  have hcs := integral_mul_sq_le_mul_integral (μ := μ) hm_meas a b ha_sq hb_sq hab
  have heq_ab : ∫ x in m_arc, a x * b x ∂μ = ∫ x in m_arc, sSq x * gSq x ∂μ := by
    refine setIntegral_congr_fun hm_meas fun x hx => ?_
    dsimp [a, b]
    calc
      Real.sqrt (sSq x) * (Real.sqrt (sSq x) * gSq x)
          = (Real.sqrt (sSq x) * Real.sqrt (sSq x)) * gSq x := by ring
      _ = sSq x * gSq x := by rw [Real.mul_self_sqrt (hs x hx)]
  have heq_a : ∫ x in m_arc, (a x) ^ 2 ∂μ = ∫ x in m_arc, sSq x ∂μ :=
    setIntegral_congr_fun hm_meas fun x hx => Real.sq_sqrt (hs x hx)
  have heq_b : ∫ x in m_arc, (b x) ^ 2 ∂μ = ∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ := by
    refine setIntegral_congr_fun hm_meas fun x hx => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hs x hx)]
  rw [heq_ab, heq_a, heq_b] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Core U1 closure theorem: from a first-moment lower bound `C₁ * N * L ≤ ∑ r`, Parseval energy
split over `M_arc` and `m_arc`, major-arc bound `C_M * N * L²`, minor-arc `L²` bound `E₂ * N * L`,
and coupled fourth-moment bound `M₂₄ * N * L³`, deduce positivity of `supp r` and the exact
Cauchy–Schwarz support lower bound (both in `N L²` scale and normalized `N` scale). -/
theorem cs_support_lower_of_major_minor_m24
    {α Ω : Type*} [MeasurableSpace α] {μ : Measure α}
    {M_arc m_arc : Set α} (hm_meas : MeasurableSet m_arc)
    (sSq gSq : α → ℝ) (U : Finset Ω) (r : Ω → ℝ)
    (N L C₁ C_M E₂ M₂₄ : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hC₁ : 0 < C₁)
    (hE₂ : 0 ≤ E₂) (_hM₂₄ : 0 ≤ M₂₄)
    (hr_nonneg : ∀ m ∈ U, 0 ≤ r m)
    (hfirst : C₁ * N * L ≤ ∑ m ∈ U, r m)
    (hparseval :
      ∑ m ∈ U, (r m) ^ 2 ≤
        (∫ x in M_arc, sSq x * gSq x ∂μ) + (∫ x in m_arc, sSq x * gSq x ∂μ))
    (hmajor : ∫ x in M_arc, sSq x * gSq x ∂μ ≤ C_M * N * L ^ 2)
    (hm_sSq : ∀ x ∈ m_arc, 0 ≤ sSq x)
    (hm_gSq : ∀ x ∈ m_arc, 0 ≤ gSq x)
    (hi1 : IntegrableOn sSq m_arc μ)
    (hi2 : IntegrableOn (fun x => sSq x * gSq x) m_arc μ)
    (hi3 : IntegrableOn (fun x => sSq x * (gSq x) ^ 2) m_arc μ)
    (hminor_E2 : ∫ x in m_arc, sSq x ∂μ ≤ E₂ * N * L)
    (hminor_M24 : ∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ ≤ M₂₄ * N * L ^ 3) :
    0 < (U.filter (fun m => 0 < r m)).card ∧
      ((C₁ * N * L) ^ 2) / ((U.filter (fun m => 0 < r m)).card : ℝ) ≤
        C_M * N * L ^ 2 + Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3)) ∧
      C₁ ^ 2 * N / ((U.filter (fun m => 0 < r m)).card : ℝ) ≤
        C_M + Real.sqrt (E₂ * M₂₄) := by
  classical
  set supp := U.filter (fun m => 0 < r m)
  have hcs := finset_cs_support_lower U r hr_nonneg
  have hfirst_pos : 0 < C₁ * N * L := by positivity
  have hsum_pos : 0 < ∑ m ∈ U, r m := lt_of_lt_of_le hfirst_pos hfirst
  have hsupp_pos : 0 < supp.card := by
    by_contra h0
    have hcard0 : supp.card = 0 := Nat.eq_zero_of_not_pos h0
    have hsum_sq_pos : 0 < (∑ m ∈ U, r m) ^ 2 := sq_pos_of_pos hsum_pos
    rw [hcard0] at hcs
    simp at hcs
    linarith
  have hsupp_posR : (0 : ℝ) < (supp.card : ℝ) := by exact_mod_cast hsupp_pos
  have hm_E2_nonneg : 0 ≤ ∫ x in m_arc, sSq x ∂μ :=
    setIntegral_nonneg hm_meas hm_sSq
  have hm_M24_nonneg : 0 ≤ ∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ :=
    setIntegral_nonneg hm_meas fun x hx => mul_nonneg (hm_sSq x hx) (sq_nonneg _)
  have hminor_cs := minor_arc_cauchy_schwarz_m24 (μ := μ) hm_meas sSq gSq hm_sSq hm_gSq hi1 hi2 hi3
  have hminor_ub :
      ∫ x in m_arc, sSq x * gSq x ∂μ ≤ Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3)) := by
    refine hminor_cs.trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul hminor_E2 hminor_M24 hm_M24_nonneg (by positivity)
  have henergy_ub :
      ∑ m ∈ U, (r m) ^ 2 ≤ C_M * N * L ^ 2 + Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3)) := by
    linarith
  have hsq_first : (C₁ * N * L) ^ 2 ≤ (∑ m ∈ U, r m) ^ 2 := by
    nlinarith
  have hmain_mul :
      (C₁ * N * L) ^ 2 ≤
        (C_M * N * L ^ 2 + Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3))) * (supp.card : ℝ) := by
    calc
      (C₁ * N * L) ^ 2 ≤ (∑ m ∈ U, r m) ^ 2 := hsq_first
      _ ≤ (∑ m ∈ U, (r m) ^ 2) * (supp.card : ℝ) := hcs
      _ ≤ (C_M * N * L ^ 2 + Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3))) * (supp.card : ℝ) := by
        exact mul_le_mul_of_nonneg_right henergy_ub hsupp_posR.le
  have hbound1 :
      ((C₁ * N * L) ^ 2) / (supp.card : ℝ) ≤
        C_M * N * L ^ 2 + Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3)) :=
    (div_le_iff₀ hsupp_posR).2 hmain_mul
  have hsqrt_scale :
      Real.sqrt ((E₂ * N * L) * (M₂₄ * N * L ^ 3)) = N * L ^ 2 * Real.sqrt (E₂ * M₂₄) := by
    have hprod :
        (E₂ * N * L) * (M₂₄ * N * L ^ 3) = (N * L ^ 2) ^ 2 * (E₂ * M₂₄) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hNL2_pos : 0 < N * L ^ 2 := by positivity
  have hbound2 : C₁ ^ 2 * N / (supp.card : ℝ) ≤ C_M + Real.sqrt (E₂ * M₂₄) := by
    rw [hsqrt_scale] at hmain_mul
    have hnorm :
        (N * L ^ 2) * (C₁ ^ 2 * N) ≤
          (N * L ^ 2) * ((C_M + Real.sqrt (E₂ * M₂₄)) * (supp.card : ℝ)) := by
      have hlhs : (C₁ * N * L) ^ 2 = (N * L ^ 2) * (C₁ ^ 2 * N) := by ring
      have hrhs :
          (C_M * N * L ^ 2 + N * L ^ 2 * Real.sqrt (E₂ * M₂₄)) * (supp.card : ℝ) =
            (N * L ^ 2) * ((C_M + Real.sqrt (E₂ * M₂₄)) * (supp.card : ℝ)) := by ring
      linarith
    have hdiv : C₁ ^ 2 * N ≤ (C_M + Real.sqrt (E₂ * M₂₄)) * (supp.card : ℝ) :=
      le_of_mul_le_mul_left hnorm hNL2_pos
    exact (div_le_iff₀ hsupp_posR).2 hdiv
  exact ⟨hsupp_pos, hbound1, hbound2⟩

/-- Generic density threshold criterion deduced from `cs_support_lower_of_major_minor_m24`:
for any target inverse density `κ > 0`, whenever
`(U.card : ℝ) * (C_M + Real.sqrt (E₂ * M₂₄)) < κ * C₁ ^ 2 * N`,
we obtain `(U.card : ℝ) < κ * ((U.filter (fun m => 0 < r m)).card : ℝ)`. -/
theorem cs_density_ratio_of_major_minor_m24
    {α Ω : Type*} [MeasurableSpace α] {μ : Measure α}
    {M_arc m_arc : Set α} (hm_meas : MeasurableSet m_arc)
    (sSq gSq : α → ℝ) (U : Finset Ω) (r : Ω → ℝ)
    (N L C₁ C_M E₂ M₂₄ κ : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hC₁ : 0 < C₁)
    (hE₂ : 0 ≤ E₂) (_hM₂₄ : 0 ≤ M₂₄) (hκ : 0 < κ)
    (hr_nonneg : ∀ m ∈ U, 0 ≤ r m)
    (hfirst : C₁ * N * L ≤ ∑ m ∈ U, r m)
    (hparseval :
      ∑ m ∈ U, (r m) ^ 2 ≤
        (∫ x in M_arc, sSq x * gSq x ∂μ) + (∫ x in m_arc, sSq x * gSq x ∂μ))
    (hmajor : ∫ x in M_arc, sSq x * gSq x ∂μ ≤ C_M * N * L ^ 2)
    (hm_sSq : ∀ x ∈ m_arc, 0 ≤ sSq x)
    (hm_gSq : ∀ x ∈ m_arc, 0 ≤ gSq x)
    (hi1 : IntegrableOn sSq m_arc μ)
    (hi2 : IntegrableOn (fun x => sSq x * gSq x) m_arc μ)
    (hi3 : IntegrableOn (fun x => sSq x * (gSq x) ^ 2) m_arc μ)
    (hminor_E2 : ∫ x in m_arc, sSq x ∂μ ≤ E₂ * N * L)
    (hminor_M24 : ∫ x in m_arc, sSq x * (gSq x) ^ 2 ∂μ ≤ M₂₄ * N * L ^ 3)
    (hthresh : (U.card : ℝ) * (C_M + Real.sqrt (E₂ * M₂₄)) < κ * C₁ ^ 2 * N) :
    (U.card : ℝ) < κ * ((U.filter (fun m => 0 < r m)).card : ℝ) := by
  obtain ⟨hsupp_pos, _, hnorm⟩ :=
    cs_support_lower_of_major_minor_m24 hm_meas sSq gSq U r N L C₁ C_M E₂ M₂₄
      hN hL hC₁ hE₂ _hM₂₄ hr_nonneg hfirst hparseval hmajor hm_sSq hm_gSq
      hi1 hi2 hi3 hminor_E2 hminor_M24
  have hsupp_posR : (0 : ℝ) < ((U.filter (fun m => 0 < r m)).card : ℝ) := by
    exact_mod_cast hsupp_pos
  have hmul :
      C₁ ^ 2 * N ≤ (C_M + Real.sqrt (E₂ * M₂₄)) * ((U.filter (fun m => 0 < r m)).card : ℝ) :=
    (div_le_iff₀ hsupp_posR).1 hnorm
  have h1 :
      (U.card : ℝ) * (C_M + Real.sqrt (E₂ * M₂₄)) <
        κ * ((C_M + Real.sqrt (E₂ * M₂₄)) * ((U.filter (fun m => 0 < r m)).card : ℝ)) := by
    have hmul_κ := mul_le_mul_of_nonneg_left hmul hκ.le
    linarith
  have hdenom_pos : 0 < C_M + Real.sqrt (E₂ * M₂₄) := by
    have hpos_lhs : 0 < C₁ ^ 2 * N := by positivity
    have hpos_rhs :
        0 < (C_M + Real.sqrt (E₂ * M₂₄)) * ((U.filter (fun m => 0 < r m)).card : ℝ) :=
      lt_of_lt_of_le hpos_lhs hmul
    exact pos_of_mul_pos_left hpos_rhs hsupp_posR.le
  nlinarith

end GoldbachCircleToolkit.DisjointBuchstabClosure
