import Mathlib
import Main
import Conjectures.Goldbach.CircleCoefficient
import Conjectures.Goldbach.MajorFixed144
import Conjectures.Goldbach.FrontierGrhMinorFloor
-- Source: goldbach-proofs research desk, task L-goldbach-anchor-three-split.
-- Local verification: Lean 4.36.0 + locked Mathlib, 0 errors; #print axioms reports
-- only [propext, Classical.choice, Quot.sound] for all seven theorems.


/-!
# Anchor split from the deep-minor lower bound (S4 conditional)

Frozen platform task `L-goldbach-anchor-three-split` asks, unconditionally, for
every odd prime `p ≥ 7` a representation `p + 3 = q + r` with both primes `> 3`.

This file proves the conditional statement: assuming the deep-minor real part
has the `-ε n` lower bound used by the platform's central-mass chain (hypothesis
`hDeep`), the frozen conclusion holds for all sufficiently large odd primes
`p`.  The threshold itself is existential: the verified module thresholds are
existential, so the finite range is not covered here.

The integral decomposition and the measure-theoretic split are adapted from the
verified platform module `Conjectures.Goldbach.ArcBudgetTransfer` (same
authors' platform work); the orthogonality identity is
`Conjectures.Goldbach.CircleCoefficient`; the major-arc floor is
`Conjectures.Goldbach.MajorFixed144`; the minor-arc floor from `hDeep` and GRH
is `Conjectures.Goldbach.FrontierGrhMinorFloor`, with GRH discharged by
`Main`'s `LFunction_eq_zero_re`.
-/

namespace AnchorConditional

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Prime logarithmic weight. -/
def wgt (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The frequency-one additive character. -/
def phaseC (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The weighted exponential sum over `k ≤ n`. -/
def partialSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((wgt k : ℝ) : ℂ) * phaseC ((k : ℝ) * t)

/-- Denominator cutoff of the platform's major arcs. -/
def Qcut (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

/-- Exponent cutoff of the platform's mid arcs. -/
def Q1cut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- Width of the platform's wide arcs. -/
def Hcut (n : ℕ) : ℕ := 256 * Q1cut n * Qcut n

/-- The platform's major arcs. -/
def arcsSet (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Qcut n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Qcut n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- The platform's wide arcs. -/
def wideArcsSet (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q1cut n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Hcut n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- The Goldbach integrand `S² · e(-n t)`. -/
def integrand (n : ℕ) (t : ℝ) : ℂ := (partialSum n t) ^ 2 * phaseC (-(n : ℝ) * t)

/-- Major-arc contribution. -/
def majorInt (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (arcsSet n).indicator (integrand n) t

/-- Minor-arc contribution. -/
def minorInt (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (arcsSet n)ᶜ.indicator (integrand n) t

/-- Deep-minor contribution. -/
def deepMinorInt (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (wideArcsSet n)ᶜ.indicator (integrand n) t

theorem measurable_arcsSet (n : ℕ) : MeasurableSet (arcsSet n) := by
  simp only [arcsSet, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  repeat' apply (MeasurableSet.const _).inter
  exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet

theorem continuous_integrand (n : ℕ) : Continuous (integrand n) := by
  unfold integrand partialSum phaseC
  fun_prop

theorem split_arc_integral (n : ℕ) :
    majorInt n + minorInt n = ∫ t in (0 : ℝ)..1, integrand n t := by
  have hint : IntegrableOn (integrand n) (Set.Ioc (0 : ℝ) 1) volume :=
    (continuous_integrand n).intervalIntegrable (μ := volume) 0 1 |>.1
  simp only [majorInt, minorInt, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_indicator (measurable_arcsSet n)]
  rw [MeasureTheory.integral_indicator (measurable_arcsSet n).compl]
  exact MeasureTheory.integral_add_compl (measurable_arcsSet n) hint

/-- The coefficient identity: the integral is the weighted pair sum. -/
theorem coeff_eq (n : ℕ) :
    (∫ t in (0 : ℝ)..1, integrand n t) =
      (((∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p)) : ℝ) : ℂ) := by
  simpa only [integrand, partialSum, phaseC, wgt] using
    (Conjectures.Goldbach.CircleCoefficient n wgt)

/-- Major-arc floor (verified, unconditional). -/
theorem major_floor :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → (n : ℝ) / 144 ≤ (majorInt n).re := by
  exact Conjectures.Goldbach.MajorFixed144

/-- Minor-arc floor from GRH plus the deep-minor hypothesis. -/
theorem minor_floor
    (hDeep : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (deepMinorInt n).re) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (minorInt n).re := by
  intro ε hε
  have hDeep' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (deepMinorInt n).re := hDeep
  have h := Conjectures.Goldbach.FrontierGrhMinorFloor LFunction_eq_zero_re hDeep'
  exact h ε hε

/-- `wgt` is nonnegative. -/
theorem wgt_nonneg (k : ℕ) : 0 ≤ wgt k := by
  unfold wgt
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

/-- `wgt k ≤ log k` for `k ≥ 1`. -/
theorem wgt_le_log {k : ℕ} (hk : 1 ≤ k) : wgt k ≤ Real.log (k : ℝ) := by
  unfold wgt
  split_ifs with h
  · exact le_refl _
  · exact Real.log_nonneg (by exact_mod_cast hk)

/-- Value of `wgt` on primes. -/
theorem wgt_of_prime {k : ℕ} (h : Nat.Prime k) : wgt k = Real.log (k : ℝ) := by
  unfold wgt
  rw [if_pos h]

/-- Value of `wgt` off primes. -/
theorem wgt_of_not_prime {k : ℕ} (h : ¬ Nat.Prime k) : wgt k = 0 := by
  unfold wgt
  rw [if_neg h]

/-- Under "no representation with both primes > 3", the weighted pair sum is at
most `2 log 3 log n`. -/
theorem sum_le_of_no_nontrivial {n : ℕ} (hn : 10 ≤ n) (he : Even n)
    (hno : ∀ q r : ℕ, Nat.Prime q → Nat.Prime r → q + r = n → q ≤ 3 ∨ r ≤ 3) :
    (∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p)) ≤
      2 * Real.log 3 * Real.log (n : ℝ) := by
  have hzero : ∀ p ∈ Finset.range (n + 1), p ≠ 3 → p ≠ n - 3 →
      wgt p * wgt (n - p) = 0 := by
    intro p hp hp3 hpn
    have hpn_le : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    by_cases h1 : Nat.Prime p
    · by_cases h2 : Nat.Prime (n - p)
      · have hsum : p + (n - p) = n := by omega
        rcases hno p (n - p) h1 h2 hsum with hle | hle
        · have hp23 : p = 2 ∨ p = 3 := by have := h1.two_le; omega
          rcases hp23 with hp2 | hp3'
          · subst hp2
            exfalso
            obtain ⟨m, hm⟩ := he
            have hev : Even (n - 2) := ⟨m - 1, by omega⟩
            have hq2 : n - 2 = 2 := (Nat.Prime.even_iff h2).mp hev
            omega
          · exact absurd hp3' hp3
        · have hnp23 : n - p = 2 ∨ n - p = 3 := by have := h2.two_le; omega
          rcases hnp23 with hnp2 | hnp3
          · exfalso
            obtain ⟨m, hm⟩ := he
            have hev : Even p := ⟨m - 1, by omega⟩
            have hp2 : p = 2 := (Nat.Prime.even_iff h1).mp hev
            omega
          · exact absurd (by omega : p = n - 3) hpn
      · rw [wgt_of_prime h1, wgt_of_not_prime h2, mul_zero]
    · rw [wgt_of_not_prime h1, zero_mul]
  have hsub : ({3, n - 3} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have hsum_eq : (∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p)) =
      ∑ p ∈ ({3, n - 3} : Finset ℕ), wgt p * wgt (n - p) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro x hx hxnt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnt
    exact hzero x hx hxnt.1 hxnt.2
  have hne : (3 : ℕ) ≠ n - 3 := by omega
  have hpair : ∑ p ∈ ({3, n - 3} : Finset ℕ), wgt p * wgt (n - p) =
      2 * (Real.log 3 * wgt (n - 3)) := by
    rw [Finset.sum_pair hne]
    have h3 : wgt 3 = Real.log ((3 : ℕ) : ℝ) := wgt_of_prime (by norm_num : Nat.Prime 3)
    have hn3 : n - (n - 3) = 3 := by omega
    rw [h3, hn3, h3]
    ring
  have hw : wgt (n - 3) ≤ Real.log (n : ℝ) := by
    have h1 : wgt (n - 3) ≤ Real.log ((n - 3 : ℕ) : ℝ) := wgt_le_log (by omega : 1 ≤ n - 3)
    have h2 : Real.log ((n - 3 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 3))
      exact_mod_cast (by omega : n - 3 ≤ n)
    linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  calc (∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p))
      = ∑ p ∈ ({3, n - 3} : Finset ℕ), wgt p * wgt (n - p) := hsum_eq
    _ = 2 * (Real.log 3 * wgt (n - 3)) := hpair
    _ ≤ 2 * (Real.log 3 * Real.log (n : ℝ)) := by nlinarith
    _ = 2 * Real.log 3 * Real.log (n : ℝ) := by ring

/-- If the deep-minor real part has the central-mass lower bound, then every
sufficiently large even `n` has a representation with both primes `> 3`. -/
theorem rep_large_of_hdeep
    (hDeep : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (deepMinorInt n).re) :
    ∃ P : ℕ, ∀ n : ℕ, P ≤ n → Even n → Nat.Prime (n - 3) →
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ 3 < q ∧ 3 < r ∧ q + r = n := by
  obtain ⟨N₁, h₁⟩ := major_floor
  obtain ⟨N₂, h₂⟩ := minor_floor hDeep (1 / 2000) (by norm_num)
  have hlogev : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log 3 * Real.log (n : ℝ) ≤ (107 / 18000) * (n : ℝ) := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    let c : ℝ := (107 / 18000) / (2 * Real.log 3)
    have hc : (0 : ℝ) < c := by
      dsimp only [c]
      positivity
    have hb := Real.isLittleO_log_id_atTop.bound hc
    rw [Filter.eventually_atTop] at hb
    obtain ⟨X, hX⟩ := hb
    rw [Filter.eventually_atTop]
    refine ⟨max (Nat.ceil X) 2, fun n hn => ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hnX : X ≤ (n : ℝ) := by
      have h1 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
      have h2 : (Nat.ceil X : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) hn)
      linarith
    have hb' := hX (n : ℝ) hnX
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb'
    have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) :=
      abs_of_nonneg (Real.log_nonneg (by linarith))
    rw [habs] at hb'
    have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by positivity)
    simp only [id_eq] at hb'
    rw [hnabs] at hb'
    have hstep : 2 * Real.log 3 * Real.log (n : ℝ) ≤
        2 * Real.log 3 * (c * (n : ℝ)) := by
      nlinarith [hb', hlog3]
    calc 2 * Real.log 3 * Real.log (n : ℝ) ≤ 2 * Real.log 3 * (c * (n : ℝ)) := hstep
      _ = (107 / 18000) * (n : ℝ) := by
        dsimp only [c]
        field_simp
        try ring
  rw [Filter.eventually_atTop] at hlogev
  obtain ⟨N₃, h₃⟩ := hlogev
  refine ⟨max (max (max N₁ N₂) N₃) 10, fun n hn he hpn => ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  by_contra hcon
  push_neg at hcon
  have hno : ∀ q r : ℕ, Nat.Prime q → Nat.Prime r → q + r = n → q ≤ 3 ∨ r ≤ 3 := by
    intro q r hq hr hsum
    by_contra h
    push_neg at h
    exact hcon q r hq hr h.1 h.2 hsum
  have hre : (majorInt n).re + (minorInt n).re =
      ∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p) := by
    have hsplit := split_arc_integral n
    have hcoeff := coeff_eq n
    have h1' : ((majorInt n + minorInt n)).re =
        (∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p) : ℝ) := by
      rw [hsplit, hcoeff]
      simp
    simpa only [Complex.add_re] using h1'
  have hmaj := h₁ n (by omega) he
  have hmin := h₂ n (by omega) he
  have hlower : (29 / 4500) * (n : ℝ) ≤
      ∑ p ∈ Finset.range (n + 1), wgt p * wgt (n - p) := by
    have heq : (29 / 4500) * (n : ℝ) = (n : ℝ) / 144 - (1 / 2000) * (n : ℝ) := by
      ring
    linarith [hmaj, hmin, hre]
  have hupper := sum_le_of_no_nontrivial hn10 he hno
  have hb := h₃ n (by omega)
  have hstrict : (107 / 18000) * (n : ℝ) < (29 / 4500) * (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this
    nlinarith
  linarith [hlower, hupper, hb, hstrict]

/-- **Main conditional theorem.**  If the deep-minor real part has the
`-ε n` lower bound, then the frozen anchor-split statement holds for all
sufficiently large odd primes `p`. -/
theorem anchor_three_split_large_of_hdeep
    (hDeep : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(ε * (n : ℝ)) ≤ (deepMinorInt n).re) :
    ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → Odd p → P ≤ p →
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ 3 < q ∧ 3 < r ∧
        q + r = p + 3 ∧ q < p ∧ r < p := by
  obtain ⟨P, hP⟩ := rep_large_of_hdeep hDeep
  refine ⟨P + 3, fun p hpprime hpodd hpP => ?_⟩
  have hEven : Even (p + 3) := by
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k + 2, by omega⟩
  have hsub : p + 3 - 3 = p := by omega
  obtain ⟨q, r, hq, hr, hq3, hr3, hsum⟩ :=
    hP (p + 3) (by omega) hEven (hsub ▸ hpprime)
  exact ⟨q, r, hq, hr, hq3, hr3, hsum, by omega, by omega⟩

end

end AnchorConditional
