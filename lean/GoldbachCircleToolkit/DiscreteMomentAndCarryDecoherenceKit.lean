/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Moment Bounds and 2-Adic Carry Decoherence Kit

Pure-Mathlib lemmas for two reusable themes:

1. **Part A: Block-Weighted Cauchy–Schwarz, Discrete Dawson–Sankoff, and Radical Invariance**
   - `finset_cs_support_lower`: single-block Cauchy–Schwarz support lower bound.
   - `block_weighted_cs_lower`: block-weighted Cauchy–Schwarz support lower bound.
   - `discrete_dawson_sankoff_lower` and `block_discrete_ds_lower`: discrete Dawson–Sankoff
     support lower bound for `ℕ`-valued functions and its block-weighted form.
   - `dawson_sankoff_dominates_cs`: at `k = ⌊ν / μ⌋`, discrete Dawson–Sankoff is never weaker
     than the Cauchy–Schwarz bound `μ² / ν`, with an explicit gap upper bound.
   - `mod_coprime_shift_rad_invariant`: coprimality of `r - 2^j` with `q > 0` depends only on
     the squarefree radical `rad(q)`.

2. **Part B: 2-Adic Carry Reverse Characterization, Joint Decoherence, and Variance Penalty**
   - `carry_length_reverse_eq_padic_val`: exact reverse identity
     `v₂(⌊p / 2^(a+1)⌋ + 1) = v₂(⌊(p + 2^(a+1)) / 2^(a+1)⌋)`.
   - `carry_joint_split_identity`: exact counting on `Finset.range (2^M)` for joint reverse
     carry lengths at bit positions `a₁ < a₂` (multiplicative independence for `c₁ < a₂ - a₁`,
     deterministic lock `c₂ = c₁ - (a₂ - a₁)` for `c₁ ≥ a₂ - a₁`).
   - `carry_covariance_exp_decay` and `carry_covariance_avg_decay`: exponential decay `2^(-d)`
     of the cross-bit carry covariance correction and `O(1 / L)` average decay over `L` bits.
   - `carry_weighted_cs_variance_penalty`: variance decomposition `E[f²] / μ² = 1 + Var(f) / μ² ≥ 1`
     with equality iff `f` is constant on the positive-weight support.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherence

/-! ### Part A: Block-Weighted CS, Discrete Dawson–Sankoff, and Radical Invariance -/

/-- Self-contained Cauchy–Schwarz inequality `(∑ f)² ≤ |t| * ∑ f²` on a finite set. -/
private theorem sq_sum_le_card_mul_sum_sq_real {Ω : Type*} (t : Finset Ω) (f : Ω → ℝ) :
    (∑ ω ∈ t, f ω) ^ 2 ≤ (t.card : ℝ) * ∑ ω ∈ t, (f ω) ^ 2 := by
  by_cases ht : t.card = 0
  · rw [Finset.card_eq_zero.mp ht]
    simp
  · have hcard : (0 : ℝ) < (t.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    set μ := (∑ ω ∈ t, f ω) / (t.card : ℝ)
    have hnonneg : 0 ≤ ∑ ω ∈ t, (f ω - μ) ^ 2 :=
      Finset.sum_nonneg fun ω _ => sq_nonneg _
    have hexp :
        ∑ ω ∈ t, (f ω - μ) ^ 2 =
          (∑ ω ∈ t, (f ω) ^ 2) - 2 * μ * (∑ ω ∈ t, f ω) + (t.card : ℝ) * μ ^ 2 := by
      calc
        ∑ ω ∈ t, (f ω - μ) ^ 2
            = ∑ ω ∈ t, ((f ω) ^ 2 - 2 * μ * f ω + μ ^ 2) := by
              refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (∑ ω ∈ t, (f ω) ^ 2) - (∑ ω ∈ t, 2 * μ * f ω) + (∑ ω ∈ t, μ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ ω ∈ t, (f ω) ^ 2) - 2 * μ * (∑ ω ∈ t, f ω) + (t.card : ℝ) * μ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : 0 ≤ (t.card : ℝ) * ∑ ω ∈ t, (f ω - μ) ^ 2 :=
      mul_nonneg hcard.le hnonneg
    rw [hexp] at hmul
    have hident :
        (t.card : ℝ) * ((∑ ω ∈ t, (f ω) ^ 2) - 2 * μ * (∑ ω ∈ t, f ω) + (t.card : ℝ) * μ ^ 2) =
          (t.card : ℝ) * (∑ ω ∈ t, (f ω) ^ 2) - (∑ ω ∈ t, f ω) ^ 2 := by
      dsimp [μ]
      field_simp
      ring
    linarith

/-- Single-block Cauchy–Schwarz support lower bound on a finite set. -/
theorem finset_cs_support_lower {Ω : Type*} (s : Finset Ω) (Z : Ω → ℝ)
    (hZ : ∀ ω ∈ s, 0 ≤ Z ω) :
    (∑ ω ∈ s, Z ω) ^ 2 ≤
      (∑ ω ∈ s, (Z ω) ^ 2) * ((s.filter (fun ω => 0 < Z ω)).card : ℝ) := by
  classical
  have hsum_eq : ∑ ω ∈ s, Z ω = ∑ ω ∈ s.filter (fun ω => 0 < Z ω), Z ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω hω => ?_
    by_cases hpos : 0 < Z ω
    · simp [hpos]
    · have hzero : Z ω = 0 := le_antisymm (not_lt.mp hpos) (hZ ω hω)
      simp [hzero]
  rw [hsum_eq]
  have hcs := sq_sum_le_card_mul_sum_sq_real (s.filter (fun ω => 0 < Z ω)) Z
  have hsq_le :
      ∑ ω ∈ s.filter (fun ω => 0 < Z ω), (Z ω) ^ 2 ≤ ∑ ω ∈ s, (Z ω) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro ω _ _
    exact sq_nonneg (Z ω)
  calc
    (∑ ω ∈ s.filter (fun ω => 0 < Z ω), Z ω) ^ 2
        ≤ ((s.filter (fun ω => 0 < Z ω)).card : ℝ) *
            ∑ ω ∈ s.filter (fun ω => 0 < Z ω), (Z ω) ^ 2 := hcs
    _ ≤ ((s.filter (fun ω => 0 < Z ω)).card : ℝ) * ∑ ω ∈ s, (Z ω) ^ 2 := by
      gcongr
    _ = (∑ ω ∈ s, (Z ω) ^ 2) * ((s.filter (fun ω => 0 < Z ω)).card : ℝ) := mul_comm _ _

/-- Block-weighted Cauchy–Schwarz support lower bound. -/
theorem block_weighted_cs_lower {ι Ω : Type*} (R : Finset ι)
    (p : ι → ℝ) (s : ι → Finset Ω) (Z : ι → Ω → ℝ) (μ ν : ι → ℝ)
    (hp : ∀ r ∈ R, 0 ≤ p r)
    (hZ : ∀ r ∈ R, ∀ ω ∈ s r, 0 ≤ Z r ω)
    (hμ0 : ∀ r ∈ R, 0 ≤ μ r)
    (hν0 : ∀ r ∈ R, 0 < ν r)
    (hμ : ∀ r ∈ R, μ r ≤ ∑ ω ∈ s r, Z r ω)
    (hν : ∀ r ∈ R, ∑ ω ∈ s r, (Z r ω) ^ 2 ≤ ν r) :
    ∑ r ∈ R, p r * ((μ r) ^ 2 / ν r) ≤
      ∑ r ∈ R, p r * (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) := by
  classical
  refine Finset.sum_le_sum fun r hr => ?_
  have hcs := finset_cs_support_lower (s r) (Z r) (hZ r hr)
  have hcard_nonneg : (0 : ℝ) ≤ (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) :=
    Nat.cast_nonneg _
  have hμsq : (μ r) ^ 2 ≤ (∑ ω ∈ s r, Z r ω) ^ 2 := by
    have h1 := hμ r hr
    have h0 := hμ0 r hr
    nlinarith
  have hbound : (μ r) ^ 2 ≤ ν r * (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) := by
    calc
      (μ r) ^ 2 ≤ (∑ ω ∈ s r, Z r ω) ^ 2 := hμsq
      _ ≤ (∑ ω ∈ s r, (Z r ω) ^ 2) * (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) := hcs
      _ ≤ ν r * (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) := by
        exact mul_le_mul_of_nonneg_right (hν r hr) hcard_nonneg
  have hdiv : (μ r) ^ 2 / ν r ≤ (((s r).filter (fun ω => 0 < Z r ω)).card : ℝ) := by
    exact (div_le_iff₀ (hν0 r hr)).2 (by simpa [mul_comm] using hbound)
  exact mul_le_mul_of_nonneg_left hdiv (hp r hr)

/-- Discrete Dawson–Sankoff lower bound on a finite set for any `ℕ`-valued function
and any integer parameter `k ≥ 1`. -/
theorem discrete_dawson_sankoff_lower {Ω : Type*} (s : Finset Ω) (Z : Ω → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((2 * (k : ℝ) + 1) * (∑ ω ∈ s, (Z ω : ℝ)) - ∑ ω ∈ s, ((Z ω : ℝ) ^ 2)) /
        ((k : ℝ) * ((k : ℝ) + 1)) ≤
      ((s.filter (fun ω => 1 ≤ Z ω)).card : ℝ) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  rw [div_le_iff₀ hkpos]
  have hpt : ∀ ω ∈ s,
      (2 * (k : ℝ) + 1) * (Z ω : ℝ) - (Z ω : ℝ) ^ 2 ≤
        if 1 ≤ Z ω then (k : ℝ) * ((k : ℝ) + 1) else 0 := by
    intro ω _
    by_cases h1 : 1 ≤ Z ω
    · simp only [h1, ↓reduceIte]
      have hquad : 0 ≤ ((Z ω : ℝ) - (k : ℝ)) * ((Z ω : ℝ) - ((k : ℝ) + 1)) := by
        rcases le_or_gt (Z ω) k with hle | hgt
        · have hle' : (Z ω : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          nlinarith
        · have hge : k + 1 ≤ Z ω := hgt
          have hge' : (k : ℝ) + 1 ≤ (Z ω : ℝ) := by exact_mod_cast hge
          nlinarith
      linarith
    · have hz : Z ω = 0 := Nat.lt_one_iff.mp (not_le.mp h1)
      simp [hz]
  have hsum :
      ∑ ω ∈ s, ((2 * (k : ℝ) + 1) * (Z ω : ℝ) - (Z ω : ℝ) ^ 2) ≤
        ∑ ω ∈ s, (if 1 ≤ Z ω then (k : ℝ) * ((k : ℝ) + 1) else 0) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Block-weighted discrete Dawson–Sankoff lower bound. -/
theorem block_discrete_ds_lower {ι Ω : Type*} (R : Finset ι)
    (p : ι → ℝ) (s : ι → Finset Ω) (Z : ι → Ω → ℕ) (k : ι → ℕ)
    (hp : ∀ r ∈ R, 0 ≤ p r) (hk : ∀ r ∈ R, 1 ≤ k r) :
    ∑ r ∈ R, p r *
        (((2 * (k r : ℝ) + 1) * (∑ ω ∈ s r, (Z r ω : ℝ)) -
            ∑ ω ∈ s r, ((Z r ω : ℝ) ^ 2)) /
          ((k r : ℝ) * ((k r : ℝ) + 1))) ≤
      ∑ r ∈ R, p r * (((s r).filter (fun ω => 1 ≤ Z r ω)).card : ℝ) := by
  classical
  refine Finset.sum_le_sum fun r hr => ?_
  exact mul_le_mul_of_nonneg_left
    (discrete_dawson_sankoff_lower (s r) (Z r) (hk r hr)) (hp r hr)

/-- Discrete Dawson–Sankoff moment functional at parameter `k`. -/
noncomputable def dsLower (μ ν : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + 1) * μ - ν) / ((k : ℝ) * ((k : ℝ) + 1))

/-- At `k = ⌊ν / μ⌋`, the discrete Dawson–Sankoff bound is never weaker than the
Cauchy–Schwarz bound `μ² / ν`, and its excess over `μ² / ν` is bounded by
`μ² / (4 k (k + 1) ν)`. -/
theorem dawson_sankoff_dominates_cs {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν) :
    let k := Nat.floor (ν / μ)
    1 ≤ k ∧
      μ ^ 2 / ν ≤ dsLower μ ν k ∧
      dsLower μ ν k - μ ^ 2 / ν ≤ μ ^ 2 / (4 * (k : ℝ) * ((k : ℝ) + 1) * ν) := by
  intro k
  have hν : 0 < ν := lt_of_lt_of_le hμ hμν
  have hratio : 1 ≤ ν / μ := (one_le_div hμ).2 hμν
  have hk1 : 1 ≤ k := Nat.le_floor hratio
  have hk_le : (k : ℝ) ≤ ν / μ := Nat.floor_le (by positivity)
  have hk_lt : ν / μ < (k : ℝ) + 1 := Nat.lt_floor_add_one (ν / μ)
  have hkμ_le : (k : ℝ) * μ ≤ ν := (le_div_iff₀ hμ).1 hk_le
  have hν_lt : ν < ((k : ℝ) + 1) * μ := (div_lt_iff₀ hμ).1 hk_lt
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hdenom : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) * ν := by positivity
  have hdiff :
      dsLower μ ν k - μ ^ 2 / ν =
        ((ν - (k : ℝ) * μ) * (((k : ℝ) + 1) * μ - ν)) /
          ((k : ℝ) * ((k : ℝ) + 1) * ν) := by
    unfold dsLower
    field_simp
    ring
  refine ⟨hk1, ?_, ?_⟩
  · have hnum_nonneg : 0 ≤ (ν - (k : ℝ) * μ) * (((k : ℝ) + 1) * μ - ν) :=
      mul_nonneg (by linarith) (by linarith)
    have hnonneg : 0 ≤ dsLower μ ν k - μ ^ 2 / ν := by
      rw [hdiff]
      exact div_nonneg hnum_nonneg hdenom.le
    linarith
  · rw [hdiff]
    have hprod : (ν - (k : ℝ) * μ) * (((k : ℝ) + 1) * μ - ν) ≤ μ ^ 2 / 4 := by
      nlinarith [sq_nonneg ((ν - (k : ℝ) * μ) - (((k : ℝ) + 1) * μ - ν))]
    calc
      ((ν - (k : ℝ) * μ) * (((k : ℝ) + 1) * μ - ν)) / ((k : ℝ) * ((k : ℝ) + 1) * ν)
          ≤ (μ ^ 2 / 4) / ((k : ℝ) * ((k : ℝ) + 1) * ν) :=
            div_le_div_of_nonneg_right hprod hdenom.le
      _ = μ ^ 2 / (4 * (k : ℝ) * ((k : ℝ) + 1) * ν) := by
        field_simp

/-- Squarefree radical of a natural number: product of its distinct prime factors. -/
def natRad (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p

/-- A prime divides a finite product of natural numbers iff it divides some factor. -/
private theorem natPrime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- A prime divides `natRad q` iff it divides `q` (for `q > 0`). -/
theorem prime_dvd_natRad_iff {q p : ℕ} (hq : 0 < q) (hp : p.Prime) :
    p ∣ natRad q ↔ p ∣ q := by
  unfold natRad
  rw [natPrime_dvd_finset_prod_iff hp]
  constructor
  · rintro ⟨r, hr, hpr⟩
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hEq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).1 hpr
    subst hEq
    exact Nat.dvd_of_mem_primeFactors hr
  · intro hpq
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, hq.ne'⟩, dvd_rfl⟩

/-- Natural-number coprimality with `q > 0` depends only on `natRad q`. -/
theorem nat_coprime_rad_iff {n q : ℕ} (hq : 0 < q) :
    Nat.Coprime n q ↔ Nat.Coprime n (natRad q) := by
  constructor
  · intro h
    refine Nat.coprime_of_dvd fun p hp hpn hprad => ?_
    have hpq : p ∣ q := (prime_dvd_natRad_iff hq hp).1 hprad
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hpq)
  · intro h
    refine Nat.coprime_of_dvd fun p hp hpn hpq => ?_
    have hprad : p ∣ natRad q := (prime_dvd_natRad_iff hq hp).2 hpq
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hprad)

/-- Coprimality of `r - 2^j` with `q > 0` depends only on the squarefree radical `natRad q`. -/
theorem mod_coprime_shift_rad_invariant {q : ℕ} (hq : 0 < q) (r : ℤ) (j : ℕ) :
    Int.gcd (r - (2 : ℤ) ^ j) (q : ℤ) = 1 ↔ Int.gcd (r - (2 : ℤ) ^ j) (natRad q : ℤ) = 1 := by
  simpa [Int.gcd, Nat.Coprime] using nat_coprime_rad_iff (n := (r - (2 : ℤ) ^ j).natAbs) hq

/-! ### Part B: 2-Adic Carry Reverse Characterization, Joint Decoherence, and Variance Penalty -/

/-- Forward 2-adic carry length when adding `2^(a+1)` to `p`. -/
noncomputable def carryLength (p a : ℕ) : ℕ :=
  multiplicity 2 (p / 2 ^ (a + 1) + 1)

/-- Reverse 2-adic carry length read off from the sum `m = p + 2^(a+1)`. -/
noncomputable def reverseCarryLength (m a : ℕ) : ℕ :=
  multiplicity 2 (m / 2 ^ (a + 1))

/-- Exact reverse characterization of 2-adic carry length. -/
theorem carry_length_reverse_eq_padic_val (p a : ℕ) :
    carryLength p a = reverseCarryLength (p + 2 ^ (a + 1)) a := by
  unfold carryLength reverseCarryLength
  have hpos : 0 < 2 ^ (a + 1) := by positivity
  rw [Nat.add_div_right p hpos]

/-- Helper: `2 ^ multiplicity 2 n ∣ n`. -/
private theorem two_pow_padicValNat_dvd (n : ℕ) : 2 ^ multiplicity 2 n ∣ n :=
  pow_multiplicity_dvd 2 n

/-- Helper: if `n ≠ 0` and `2 ^ k ∣ n`, then `k ≤ multiplicity 2 n`. -/
private theorem le_padicValNat_of_two_pow_dvd {n k : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) :
    k ≤ multiplicity 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (multiplicity_dvd_iff_le hn).1 hdvd

/-- Helper: `multiplicity 2 (2 ^ c * m) = c + multiplicity 2 m` for `m ≠ 0`. -/
private theorem padicValNat_two_pow_mul {c m : ℕ} (hm : m ≠ 0) :
    multiplicity 2 (2 ^ c * m) = c + multiplicity 2 m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.multiplicity_mul (by positivity : (2 ^ c : ℕ) ≠ 0) hm,
      multiplicity_pow_self (by decide : (2 : ℕ) ≠ 0) (by simp)]

/-- Helper: `multiplicity 2 (2 * u + 1) = 0`. -/
private theorem padicValNat_two_odd (u : ℕ) : multiplicity 2 (2 * u + 1) = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

/-- Counting elements of `Finset.range (2^K)` with exact 2-adic valuation `c` (when `c + 1 ≤ K`). -/
theorem card_range_two_pow_padicValNat_eq {K c : ℕ} (hc : c + 1 ≤ K) :
    ((Finset.range (2 ^ K)).filter (fun q => q ≠ 0 ∧ multiplicity 2 q = c)).card =
      2 ^ (K - c - 1) := by
  classical
  have hbij :
      ((Finset.range (2 ^ K)).filter (fun q => q ≠ 0 ∧ multiplicity 2 q = c)).card =
        (Finset.range (2 ^ (K - c - 1))).card := by
    refine Finset.card_bij (fun q _ => (q / 2 ^ c) / 2) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      rcases hq with ⟨hqlt, _, _⟩
      have hqdiv : q / 2 ^ c < 2 ^ (K - c) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hmul : 2 ^ (K - c) * 2 ^ c = 2 ^ K := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        omega
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      have hmul2 : 2 ^ (K - c - 1) * 2 = 2 ^ (K - c) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    · intro q₁ hq₁ q₂ hq₂ hEq
      simp only [Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
      rcases hq₁ with ⟨_, hq₁0, hval₁⟩
      rcases hq₂ with ⟨_, hq₂0, hval₂⟩
      have hdvd₁ : 2 ^ c ∣ q₁ := hval₁ ▸ two_pow_padicValNat_dvd q₁
      have hdvd₂ : 2 ^ c ∣ q₂ := hval₂ ▸ two_pow_padicValNat_dvd q₂
      have hodd₁ : (q₁ / 2 ^ c) % 2 = 1 := by
        have hnot : ¬ (2 ∣ q₁ / 2 ^ c) := by
          intro h2
          rcases hdvd₁ with ⟨t, ht⟩
          have ht' : q₁ / 2 ^ c = t := by
            rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
          rw [ht'] at h2
          rcases h2 with ⟨u, hu⟩
          have hpow : 2 ^ (c + 1) ∣ q₁ := by
            refine ⟨u, ?_⟩
            rw [ht, hu, pow_succ]
            ring
          have hle : c + 1 ≤ multiplicity 2 q₁ := le_padicValNat_of_two_pow_dvd hq₁0 hpow
          omega
        omega
      have hodd₂ : (q₂ / 2 ^ c) % 2 = 1 := by
        have hnot : ¬ (2 ∣ q₂ / 2 ^ c) := by
          intro h2
          rcases hdvd₂ with ⟨t, ht⟩
          have ht' : q₂ / 2 ^ c = t := by
            rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
          rw [ht'] at h2
          rcases h2 with ⟨u, hu⟩
          have hpow : 2 ^ (c + 1) ∣ q₂ := by
            refine ⟨u, ?_⟩
            rw [ht, hu, pow_succ]
            ring
          have hle : c + 1 ≤ multiplicity 2 q₂ := le_padicValNat_of_two_pow_dvd hq₂0 hpow
          omega
        omega
      have hdivEq : q₁ / 2 ^ c = q₂ / 2 ^ c := by omega
      calc
        q₁ = 2 ^ c * (q₁ / 2 ^ c) := (Nat.mul_div_cancel' hdvd₁).symm
        _ = 2 ^ c * (q₂ / 2 ^ c) := by rw [hdivEq]
        _ = q₂ := Nat.mul_div_cancel' hdvd₂
    · intro u hu
      simp only [Finset.mem_range] at hu
      refine ⟨2 ^ c * (2 * u + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have h2u : 2 * u + 1 < 2 ^ (K - c) := by
          have hmul2 : 2 ^ (K - c - 1) * 2 = 2 ^ (K - c) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          omega
        have hlt : 2 ^ c * (2 * u + 1) < 2 ^ K := by
          have hmul : 2 ^ c * 2 ^ (K - c) = 2 ^ K := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc
            2 ^ c * (2 * u + 1) < 2 ^ c * 2 ^ (K - c) :=
              Nat.mul_lt_mul_of_pos_left h2u (by positivity)
            _ = 2 ^ K := hmul
        have hne : 2 ^ c * (2 * u + 1) ≠ 0 := by positivity
        have hval : multiplicity 2 (2 ^ c * (2 * u + 1)) = c := by
          rw [padicValNat_two_pow_mul (by omega), padicValNat_two_odd, add_zero]
        exact ⟨hlt, hne, hval⟩
      · rw [Nat.mul_div_cancel_left _ (by positivity)]
        omega
  simpa using hbij

/-- Counting elements of `Finset.range (2^M)` with a prescribed `reverseCarryLength` at `a`. -/
theorem card_reverseCarryLength_eq {M a c : ℕ} (hM : a + c + 2 ≤ M) :
    ((Finset.range (2 ^ M)).filter
        (fun m => m / 2 ^ (a + 1) ≠ 0 ∧ reverseCarryLength m a = c)).card =
      2 ^ (M - c - 1) := by
  classical
  set A := a + 1
  set K := M - A
  have hAK : A + K = M := Nat.add_sub_of_le (by omega)
  have hBij :
      ((Finset.range (2 ^ M)).filter
          (fun m => m / 2 ^ A ≠ 0 ∧ multiplicity 2 (m / 2 ^ A) = c)).card =
        (((Finset.range (2 ^ K)).filter (fun q => q ≠ 0 ∧ multiplicity 2 q = c)) ×ˢ
          Finset.range (2 ^ A)).card := by
    refine Finset.card_bij (fun m _ => (m / 2 ^ A, m % 2 ^ A)) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hm ⊢
      refine ⟨⟨?_, hm.2.1, hm.2.2⟩, Nat.mod_lt m (by positivity)⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm K A, hAK]
      exact hm.1
    · intro m₁ _ m₂ _ hEq
      have h1 : m₁ / 2 ^ A = m₂ / 2 ^ A := congrArg Prod.fst hEq
      have h2 : m₁ % 2 ^ A = m₂ % 2 ^ A := congrArg Prod.snd hEq
      calc
        m₁ = 2 ^ A * (m₁ / 2 ^ A) + m₁ % 2 ^ A := (Nat.div_add_mod m₁ (2 ^ A)).symm
        _ = 2 ^ A * (m₂ / 2 ^ A) + m₂ % 2 ^ A := by rw [h1, h2]
        _ = m₂ := Nat.div_add_mod m₂ (2 ^ A)
    · intro qr hqr
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hqr
      rcases hqr with ⟨⟨hqlt, hq0, hqval⟩, hrlt⟩
      refine ⟨2 ^ A * qr.1 + qr.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hdiv : (2 ^ A * qr.1 + qr.2) / 2 ^ A = qr.1 := by
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrlt, add_zero]
        have hlt : 2 ^ A * qr.1 + qr.2 < 2 ^ M := by
          have h1 : 2 ^ A * qr.1 + qr.2 < 2 ^ A * (qr.1 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have h2 : 2 ^ A * (qr.1 + 1) ≤ 2 ^ A * 2 ^ K :=
            Nat.mul_le_mul_left _ hqlt
          rw [← pow_add, hAK] at h2
          omega
        exact ⟨hlt, hdiv.symm ▸ hq0, hdiv.symm ▸ hqval⟩
      · ext
        · dsimp
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrlt, add_zero]
        · dsimp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
  unfold reverseCarryLength
  rw [hBij, Finset.card_product, card_range_two_pow_padicValNat_eq (by omega),
      Finset.card_range, ← pow_add]
  congr 1
  omega

/-- Joint split identity for 2-adic reverse carry lengths at bit positions `a₁ < a₂`
on `Finset.range (2^M)`:
- When `c₁ < a₂ - a₁`, the two carry events are multiplicatively independent with exact
  count `2^(M - c₁ - c₂ - 2)`.
- When `a₂ - a₁ ≤ c₁`, the second carry is deterministically locked to `c₂ = c₁ - (a₂ - a₁)`
  with exact count `2^(M - c₁ - 1)` (and `0` otherwise). -/
theorem carry_joint_split_identity {M a₁ a₂ c₁ c₂ : ℕ}
    (ha : a₁ < a₂)
    (hM₁ : a₁ + c₁ + 2 ≤ M)
    (hM₂ : a₂ + c₂ + 2 ≤ M) :
    ((Finset.range (2 ^ M)).filter
        (fun m =>
          m / 2 ^ (a₁ + 1) ≠ 0 ∧ m / 2 ^ (a₂ + 1) ≠ 0 ∧
          reverseCarryLength m a₁ = c₁ ∧ reverseCarryLength m a₂ = c₂)).card =
      if c₁ < a₂ - a₁ then
        2 ^ (M - c₁ - c₂ - 2)
      else if c₂ = c₁ - (a₂ - a₁) then
        2 ^ (M - c₁ - 1)
      else
        0 := by
  classical
  set d := a₂ - a₁
  have hd_pos : 1 ≤ d := by omega
  have ha₂_eq : a₂ + 1 = (a₁ + 1) + d := by omega
  have hq₂_eq : ∀ m : ℕ, m / 2 ^ (a₂ + 1) = (m / 2 ^ (a₁ + 1)) / 2 ^ d := by
    intro m
    rw [ha₂_eq, pow_add, Nat.div_div_eq_div_mul]
  by_cases hlt : c₁ < d
  · simp only [hlt, ↓reduceIte]
    set A₁ := a₁ + 1
    set K₂ := M - (a₂ + 1)
    set B := d - c₁ - 1
    have hK₂ : c₂ + 1 ≤ K₂ := by omega
    have hBij :
        ((Finset.range (2 ^ M)).filter
            (fun m =>
              m / 2 ^ A₁ ≠ 0 ∧ m / 2 ^ (a₂ + 1) ≠ 0 ∧
              reverseCarryLength m a₁ = c₁ ∧ reverseCarryLength m a₂ = c₂)).card =
          ((((Finset.range (2 ^ K₂)).filter (fun q₂ => q₂ ≠ 0 ∧ multiplicity 2 q₂ = c₂)) ×ˢ
            Finset.range (2 ^ B)) ×ˢ Finset.range (2 ^ A₁)).card := by
      refine Finset.card_bij
        (fun m _ => ((m / 2 ^ (a₂ + 1), ((m / 2 ^ A₁) / 2 ^ c₁ / 2) % 2 ^ B), m % 2 ^ A₁))
        ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hm ⊢
        rcases hm with ⟨hmlt, _, hq₂0, _, hval₂⟩
        refine ⟨⟨⟨?_, hq₂0, hval₂⟩, Nat.mod_lt _ (by positivity)⟩, Nat.mod_lt _ (by positivity)⟩
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
        exact hmlt
      · intro m₁ hm₁ m₂ hm₂ hEq
        simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
        rcases hm₁ with ⟨_, hq₁0, _, hval₁, _⟩
        rcases hm₂ with ⟨_, hq₂0, _, hval₂, _⟩
        have hq₂Eq : m₁ / 2 ^ (a₂ + 1) = m₂ / 2 ^ (a₂ + 1) := congrArg (fun x => x.1.1) hEq
        have hmidEq :
            ((m₁ / 2 ^ A₁) / 2 ^ c₁ / 2) % 2 ^ B = ((m₂ / 2 ^ A₁) / 2 ^ c₁ / 2) % 2 ^ B :=
          congrArg (fun x => x.1.2) hEq
        have hremEq : m₁ % 2 ^ A₁ = m₂ % 2 ^ A₁ := congrArg Prod.snd hEq
        have hu_div : ∀ m : ℕ,
            ((m / 2 ^ A₁) / 2 ^ c₁ / 2) / 2 ^ B = m / 2 ^ (a₂ + 1) := by
          intro m
          rw [hq₂_eq m, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
          congr 1
          calc
            2 ^ c₁ * (2 * 2 ^ B) = 2 ^ c₁ * 2 ^ (1 + B) := by rw [pow_add, pow_one]
            _ = 2 ^ (c₁ + (1 + B)) := by rw [← pow_add]
            _ = 2 ^ d := by congr 1; omega
        have huEq : (m₁ / 2 ^ A₁) / 2 ^ c₁ / 2 = (m₂ / 2 ^ A₁) / 2 ^ c₁ / 2 := by
          have hdivEq :
              ((m₁ / 2 ^ A₁) / 2 ^ c₁ / 2) / 2 ^ B = ((m₂ / 2 ^ A₁) / 2 ^ c₁ / 2) / 2 ^ B := by
            rw [hu_div m₁, hu_div m₂, hq₂Eq]
          calc
            (m₁ / 2 ^ A₁) / 2 ^ c₁ / 2
                = 2 ^ B * (((m₁ / 2 ^ A₁) / 2 ^ c₁ / 2) / 2 ^ B) +
                    ((m₁ / 2 ^ A₁) / 2 ^ c₁ / 2) % 2 ^ B :=
                  (Nat.div_add_mod _ _).symm
            _ = 2 ^ B * (((m₂ / 2 ^ A₁) / 2 ^ c₁ / 2) / 2 ^ B) +
                    ((m₂ / 2 ^ A₁) / 2 ^ c₁ / 2) % 2 ^ B := by rw [hdivEq, hmidEq]
            _ = (m₂ / 2 ^ A₁) / 2 ^ c₁ / 2 := Nat.div_add_mod _ _
        have hodd : ∀ m : ℕ, m / 2 ^ A₁ ≠ 0 → reverseCarryLength m a₁ = c₁ →
            2 ^ c₁ ∣ m / 2 ^ A₁ ∧ ((m / 2 ^ A₁) / 2 ^ c₁) % 2 = 1 := by
          intro m h0 hv
          have hv' : multiplicity 2 (m / 2 ^ A₁) = c₁ := hv
          have hdvd : 2 ^ c₁ ∣ m / 2 ^ A₁ := hv' ▸ two_pow_padicValNat_dvd (m / 2 ^ A₁)
          refine ⟨hdvd, ?_⟩
          have hnot : ¬ (2 ∣ (m / 2 ^ A₁) / 2 ^ c₁) := by
            intro h2
            rcases hdvd with ⟨t, ht⟩
            have ht' : (m / 2 ^ A₁) / 2 ^ c₁ = t := by
              rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
            rw [ht'] at h2
            rcases h2 with ⟨u, hu⟩
            have hpow : 2 ^ (c₁ + 1) ∣ m / 2 ^ A₁ := by
              refine ⟨u, ?_⟩
              rw [ht, hu, pow_succ]
              ring
            have hle : c₁ + 1 ≤ multiplicity 2 (m / 2 ^ A₁) :=
              le_padicValNat_of_two_pow_dvd h0 hpow
            omega
          omega
        rcases hodd m₁ hq₁0 hval₁ with ⟨hdvd₁, hodd₁⟩
        rcases hodd m₂ hq₂0 hval₂ with ⟨hdvd₂, hodd₂⟩
        have hq₁Eq : m₁ / 2 ^ A₁ = m₂ / 2 ^ A₁ := by
          have h1 : (m₁ / 2 ^ A₁) / 2 ^ c₁ = (m₂ / 2 ^ A₁) / 2 ^ c₁ := by omega
          calc
            m₁ / 2 ^ A₁ = 2 ^ c₁ * ((m₁ / 2 ^ A₁) / 2 ^ c₁) := (Nat.mul_div_cancel' hdvd₁).symm
            _ = 2 ^ c₁ * ((m₂ / 2 ^ A₁) / 2 ^ c₁) := by rw [h1]
            _ = m₂ / 2 ^ A₁ := Nat.mul_div_cancel' hdvd₂
        calc
          m₁ = 2 ^ A₁ * (m₁ / 2 ^ A₁) + m₁ % 2 ^ A₁ := (Nat.div_add_mod m₁ (2 ^ A₁)).symm
          _ = 2 ^ A₁ * (m₂ / 2 ^ A₁) + m₂ % 2 ^ A₁ := by rw [hq₁Eq, hremEq]
          _ = m₂ := Nat.div_add_mod m₂ (2 ^ A₁)
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
        rcases hx with ⟨⟨⟨hq₂lt, hq₂0, hq₂val⟩, hmidlt⟩, hremlt⟩
        set u := 2 ^ B * x.1.1 + x.1.2
        set q₁ := 2 ^ c₁ * (2 * u + 1)
        set m := 2 ^ A₁ * q₁ + x.2
        have hq₁_div : m / 2 ^ A₁ = q₁ := by
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hremlt, add_zero]
        have hq₂_div : m / 2 ^ (a₂ + 1) = x.1.1 := by
          rw [hq₂_eq m, hq₁_div]
          have hd_split : 2 ^ d = 2 ^ c₁ * 2 * 2 ^ B := by
            calc
              2 ^ d = 2 ^ (c₁ + 1 + B) := by congr 1; omega
              _ = 2 ^ c₁ * 2 * 2 ^ B := by rw [pow_add, pow_add, pow_one]
          rw [hd_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have h1 : q₁ / 2 ^ c₁ = 2 * u + 1 := Nat.mul_div_cancel_left _ (by positivity)
          have h2 : (2 * u + 1) / 2 = u := by omega
          rw [h1, h2]
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hmidlt, add_zero]
        refine ⟨m, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          have hlt : m < 2 ^ M := by
            have hu_lt : u < 2 ^ (K₂ + B) := by
              have h1 : 2 ^ B * x.1.1 + x.1.2 < 2 ^ B * (x.1.1 + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                omega
              have h2 : 2 ^ B * (x.1.1 + 1) ≤ 2 ^ B * 2 ^ K₂ :=
                Nat.mul_le_mul_left _ hq₂lt
              rw [← pow_add, Nat.add_comm B K₂] at h2
              omega
            have h2u_lt : 2 * u + 1 < 2 ^ (K₂ + B + 1) := by
              rw [pow_succ]
              omega
            have hq₁_lt : q₁ < 2 ^ (K₂ + B + 1 + c₁) := by
              calc
                q₁ = 2 ^ c₁ * (2 * u + 1) := rfl
                _ < 2 ^ c₁ * 2 ^ (K₂ + B + 1) :=
                  Nat.mul_lt_mul_of_pos_left h2u_lt (by positivity)
                _ = 2 ^ (K₂ + B + 1 + c₁) := by rw [← pow_add, Nat.add_comm c₁ _]
            have hm_lt : m < 2 ^ (A₁ + (K₂ + B + 1 + c₁)) := by
              have h1 : 2 ^ A₁ * q₁ + x.2 < 2 ^ A₁ * (q₁ + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                omega
              have h2 : 2 ^ A₁ * (q₁ + 1) ≤ 2 ^ A₁ * 2 ^ (K₂ + B + 1 + c₁) :=
                Nat.mul_le_mul_left _ hq₁_lt
              rw [← pow_add] at h2
              omega
            have hexp : A₁ + (K₂ + B + 1 + c₁) = M := by omega
            rwa [hexp] at hm_lt
          have hval₁ : reverseCarryLength m a₁ = c₁ := by
            unfold reverseCarryLength
            rw [hq₁_div]
            dsimp [q₁]
            rw [padicValNat_two_pow_mul (by omega), padicValNat_two_odd, add_zero]
          have hval₂ : reverseCarryLength m a₂ = c₂ := by
            unfold reverseCarryLength
            rw [hq₂_div]
            exact hq₂val
          exact ⟨hlt, hq₁_div.symm ▸ by positivity, hq₂_div.symm ▸ hq₂0, hval₁, hval₂⟩
        · ext
          · exact hq₂_div
          · dsimp
            rw [hq₁_div, Nat.mul_div_cancel_left _ (by positivity)]
            have h2 : (2 * u + 1) / 2 = u := by omega
            rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmidlt]
          · dsimp
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremlt]
    rw [hBij, Finset.card_product, Finset.card_product,
        card_range_two_pow_padicValNat_eq hK₂, Finset.card_range, Finset.card_range,
        ← pow_add, ← pow_add]
    congr 1
    omega
  · simp only [hlt, ↓reduceIte]
    have hdle : d ≤ c₁ := not_lt.mp hlt
    have hlock : ∀ m : ℕ, m / 2 ^ (a₁ + 1) ≠ 0 → reverseCarryLength m a₁ = c₁ →
        m / 2 ^ (a₂ + 1) ≠ 0 ∧ reverseCarryLength m a₂ = c₁ - d := by
      intro m hq₁0 hval₁
      unfold reverseCarryLength at hval₁ ⊢
      have hdvd_c : 2 ^ c₁ ∣ m / 2 ^ (a₁ + 1) := hval₁ ▸ two_pow_padicValNat_dvd _
      have hdvd_d : 2 ^ d ∣ m / 2 ^ (a₁ + 1) := dvd_trans (Nat.pow_dvd_pow 2 hdle) hdvd_c
      rw [hq₂_eq m]
      have hq₂0 : (m / 2 ^ (a₁ + 1)) / 2 ^ d ≠ 0 := by
        rcases hdvd_d with ⟨t, ht⟩
        have ht0 : t ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at ht
          exact hq₁0 ht
        rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
        exact ht0
      refine ⟨hq₂0, ?_⟩
      have hmul : 2 ^ d * ((m / 2 ^ (a₁ + 1)) / 2 ^ d) = m / 2 ^ (a₁ + 1) :=
        Nat.mul_div_cancel' hdvd_d
      have hpad : multiplicity 2 (2 ^ d * ((m / 2 ^ (a₁ + 1)) / 2 ^ d)) = c₁ := by
        rwa [hmul]
      rw [padicValNat_two_pow_mul hq₂0] at hpad
      omega
    by_cases hEq : c₂ = c₁ - d
    · simp only [hEq, ↓reduceIte]
      have hfilter :
          (Finset.range (2 ^ M)).filter
              (fun m =>
                m / 2 ^ (a₁ + 1) ≠ 0 ∧ m / 2 ^ (a₂ + 1) ≠ 0 ∧
                reverseCarryLength m a₁ = c₁ ∧ reverseCarryLength m a₂ = c₁ - d) =
            (Finset.range (2 ^ M)).filter
              (fun m => m / 2 ^ (a₁ + 1) ≠ 0 ∧ reverseCarryLength m a₁ = c₁) := by
        ext m
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm, h1, _, hv1, _⟩
          exact ⟨hm, h1, hv1⟩
        · rintro ⟨hm, h1, hv1⟩
          rcases hlock m h1 hv1 with ⟨h2, hv2⟩
          exact ⟨hm, h1, h2, hv1, hv2⟩
      rw [hfilter, card_reverseCarryLength_eq hM₁]
    · simp only [hEq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ h
      rcases h with ⟨h1, _, hv1, hv2⟩
      exact hEq (hv2.symm.trans (hlock m h1 hv1).2)

/-- Truncated geometric expectation of a carry weight `f : ℕ → ℝ` over `c ∈ Finset.range N`. -/
noncomputable def carryMean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ c ∈ Finset.range N, (2 : ℝ) ^ (-(c + 1 : ℤ)) * f c

/-- Truncated cross-bit joint expectation of `f(c₁) f(c₂)` at bit separation `d`. -/
noncomputable def carryJointExpectation (N d : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ c₁ ∈ Finset.range (min d N),
      ∑ c₂ ∈ Finset.range N, (2 : ℝ) ^ (-((c₁ + c₂ + 2 : ℕ) : ℤ)) * (f c₁ * f c₂)) +
    (∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * (f c₁ * f (c₁ - d)))

private theorem two_zpow_nonneg (z : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ z :=
  zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) z

/-- Tail sum of geometric weights `∑_{c=d}^{N-1} 2^{-(c+1)} ≤ 2^{-d}`. -/
theorem geom_tail_sum_le (N d : ℕ) :
    ∑ c ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
  by_cases h : d ≤ N
  · have hsum :
        ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 : ℝ) ^ (-(k + 1 : ℤ)) = 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
          rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
              zpow_one]
        have hcast : -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [hcast, hstep]
        ring
    have hshift :
        ∑ c ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c + 1 : ℤ)) =
          (2 : ℝ) ^ (-(d : ℤ)) * ∑ k ∈ Finset.range (N - d), (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c _ => c - d) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_Ico, Finset.mem_range] at hc ⊢
        omega
      · intro c₁ hc₁ c₂ hc₂ hEq
        simp only [Finset.mem_Ico] at hc₁ hc₂
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨d + k, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro c hc
        simp only [Finset.mem_Ico] at hc
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
    rw [hshift, hsum (N - d)]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) := two_zpow_nonneg _
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-((N - d : ℕ) : ℤ)) := two_zpow_nonneg _
    nlinarith
  · have hempty : Finset.Ico d N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hempty, Finset.sum_empty]
    exact two_zpow_nonneg _

/-- Exponential decay `2^(-d)` of the cross-bit carry covariance correction for any
nonnegative bounded carry weight `0 ≤ f c ≤ B`. -/
theorem carry_covariance_exp_decay (N d : ℕ) (f : ℕ → ℝ) {B : ℝ}
    (hf0 : ∀ c, 0 ≤ f c) (hfB : ∀ c, f c ≤ B) :
    |carryJointExpectation N d f - (carryMean N f) ^ 2| ≤
      (2 : ℝ) ^ (-(d : ℤ)) * B ^ 2 := by
  have hB : 0 ≤ B := le_trans (hf0 0) (hfB 0)
  have hsplit :
      (∑ c₁ ∈ Finset.range (min d N),
          ∑ c₂ ∈ Finset.range N, (2 : ℝ) ^ (-((c₁ + c₂ + 2 : ℕ) : ℤ)) * (f c₁ * f c₂)) =
        (∑ c₁ ∈ Finset.range (min d N), (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁) * carryMean N f := by
    rw [carryMean, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    have hz : (2 : ℝ) ^ (-((c₁ + c₂ + 2 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * (2 : ℝ) ^ (-(c₂ + 1 : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
    rw [hz]
    ring
  have hrange_split :
      carryMean N f =
        (∑ c₁ ∈ Finset.range (min d N), (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁) +
          (∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁) := by
    unfold carryMean
    by_cases h : d ≤ N
    · rw [min_eq_left h]
      exact (Finset.sum_range_add_sum_Ico _ h).symm
    · rw [min_eq_right (le_of_not_ge h), Finset.Ico_eq_empty_of_le (by omega),
          Finset.sum_empty, add_zero]
  have hdiff :
      carryJointExpectation N d f - (carryMean N f) ^ 2 =
        (∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * (f c₁ * f (c₁ - d))) -
          (∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁) * carryMean N f := by
    unfold carryJointExpectation
    rw [hsplit]
    set A := ∑ c₁ ∈ Finset.range (min d N), (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁
    set C := ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁
    have hμ : carryMean N f = A + C := hrange_split
    rw [hμ]
    ring
  rw [hdiff]
  set T₁ := ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * (f c₁ * f (c₁ - d))
  set T₂ := (∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁) * carryMean N f
  have hT₁_nonneg : 0 ≤ T₁ := by
    refine Finset.sum_nonneg fun c₁ _ => ?_
    exact mul_nonneg (two_zpow_nonneg _) (mul_nonneg (hf0 c₁) (hf0 (c₁ - d)))
  have hμ_nonneg : 0 ≤ carryMean N f := by
    refine Finset.sum_nonneg fun c _ => mul_nonneg (two_zpow_nonneg _) (hf0 c)
  have hT₂_nonneg : 0 ≤ T₂ := by
    refine mul_nonneg ?_ hμ_nonneg
    exact Finset.sum_nonneg fun c₁ _ => mul_nonneg (two_zpow_nonneg _) (hf0 c₁)
  have hμ_le : carryMean N f ≤ B := by
    have h1 : carryMean N f ≤ ∑ c ∈ Finset.range N, (2 : ℝ) ^ (-(c + 1 : ℤ)) * B := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact mul_le_mul_of_nonneg_left (hfB c) (two_zpow_nonneg _)
    have h2 : ∑ c ∈ Finset.range N, (2 : ℝ) ^ (-(c + 1 : ℤ)) ≤ 1 := by
      simpa [Nat.Ico_zero_eq_range] using geom_tail_sum_le N 0
    rw [← Finset.sum_mul] at h1
    nlinarith
  have hT₁_le : T₁ ≤ (2 : ℝ) ^ (-(d : ℤ)) * B ^ 2 := by
    have h1 : T₁ ≤ ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * B ^ 2 := by
      refine Finset.sum_le_sum fun c₁ _ => ?_
      have hmul : f c₁ * f (c₁ - d) ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hfB c₁) (hfB (c₁ - d)) (hf0 (c₁ - d)) hB
      exact mul_le_mul_of_nonneg_left hmul (two_zpow_nonneg _)
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (geom_tail_sum_le N d) (sq_nonneg B))
  have hT₂_le : T₂ ≤ (2 : ℝ) ^ (-(d : ℤ)) * B ^ 2 := by
    have h1 : ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁ ≤
        (2 : ℝ) ^ (-(d : ℤ)) * B := by
      have ha : ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * f c₁ ≤
          ∑ c₁ ∈ Finset.Ico d N, (2 : ℝ) ^ (-(c₁ + 1 : ℤ)) * B := by
        refine Finset.sum_le_sum fun c₁ _ =>
          mul_le_mul_of_nonneg_left (hfB c₁) (two_zpow_nonneg _)
      rw [← Finset.sum_mul] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (geom_tail_sum_le N d) hB)
    calc
      T₂ ≤ ((2 : ℝ) ^ (-(d : ℤ)) * B) * B :=
        mul_le_mul h1 hμ_le hμ_nonneg (mul_nonneg (two_zpow_nonneg _) hB)
      _ = (2 : ℝ) ^ (-(d : ℤ)) * B ^ 2 := by ring
  rw [abs_le]
  constructor <;> linarith

/-- Average cross-bit covariance correction over all `L(L-1)/2` unordered pairs of bits
decays as `O(1 / (L - 1))`. -/
theorem carry_covariance_avg_decay (N L : ℕ) (hL : 2 ≤ L) (f : ℕ → ℝ) {B : ℝ}
    (hf0 : ∀ c, 0 ≤ f c) (hfB : ∀ c, f c ≤ B) :
    (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) *
        |carryJointExpectation N d f - (carryMean N f) ^ 2|) /
        (((L : ℝ) * ((L : ℝ) - 1)) / 2) ≤
      2 * B ^ 2 / ((L : ℝ) - 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hL0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hden : (0 : ℝ) < ((L : ℝ) * ((L : ℝ) - 1)) / 2 := by positivity
  rw [div_le_iff₀ hden]
  have hsum_le :
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) *
          |carryJointExpectation N d f - (carryMean N f) ^ 2| ≤
        (L : ℝ) * B ^ 2 * ∑ d ∈ Finset.Ico 1 L, (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [Finset.mem_Ico] at hd
    have hcoeff : ((L - d : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.sub_le L d
    have hcov := carry_covariance_exp_decay N d f hf0 hfB
    calc
      ((L - d : ℕ) : ℝ) * |carryJointExpectation N d f - (carryMean N f) ^ 2|
          ≤ (L : ℝ) * ((2 : ℝ) ^ (-(d : ℤ)) * B ^ 2) :=
            mul_le_mul hcoeff hcov (abs_nonneg _) hL0.le
      _ = (L : ℝ) * B ^ 2 * (2 : ℝ) ^ (-(d : ℤ)) := by ring
  have hgeom : ∑ d ∈ Finset.Ico 1 L, (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    have hshift :
        ∑ d ∈ Finset.Ico 1 L, (2 : ℝ) ^ (-(d : ℤ)) =
          ∑ k ∈ Finset.Ico 0 (L - 1), (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_Ico] at hd ⊢
        omega
      · intro d₁ hd₁ d₂ hd₂ hEq
        simp only [Finset.mem_Ico] at hd₁ hd₂
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro d hd
        simp only [Finset.mem_Ico] at hd
        congr 1
        omega
    rw [hshift]
    simpa using geom_tail_sum_le (L - 1) 0
  have hLB : 0 ≤ (L : ℝ) * B ^ 2 := by positivity
  calc
    ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) *
        |carryJointExpectation N d f - (carryMean N f) ^ 2|
        ≤ (L : ℝ) * B ^ 2 * ∑ d ∈ Finset.Ico 1 L, (2 : ℝ) ^ (-(d : ℤ)) := hsum_le
    _ ≤ (L : ℝ) * B ^ 2 * 1 := mul_le_mul_of_nonneg_left hgeom hLB
    _ = 2 * B ^ 2 / ((L : ℝ) - 1) * (((L : ℝ) * ((L : ℝ) - 1)) / 2) := by
      field_simp

/-- Variance penalty for any non-constant carry weight:
`E[f²] / μ² = 1 + Var(f) / μ² ≥ 1`, with equality iff `f` is constant on the
positive-weight support. -/
theorem carry_weighted_cs_variance_penalty {Ω : Type*} (s : Finset Ω)
    (w f : Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω) (hw1 : ∑ ω ∈ s, w ω = 1)
    (hμ : ∑ ω ∈ s, w ω * f ω ≠ 0) :
    let μ := ∑ ω ∈ s, w ω * f ω
    let M2 := ∑ ω ∈ s, w ω * (f ω) ^ 2
    let V := ∑ ω ∈ s, w ω * (f ω - μ) ^ 2
    M2 / μ ^ 2 = 1 + V / μ ^ 2 ∧
      1 ≤ M2 / μ ^ 2 ∧
      (M2 / μ ^ 2 = 1 ↔ ∀ ω ∈ s, 0 < w ω → f ω = μ) := by
  intro μ M2 V
  have hvar_eq : V = M2 - μ ^ 2 := by
    have hexp :
        V = (∑ ω ∈ s, w ω * (f ω) ^ 2) -
            2 * μ * (∑ ω ∈ s, w ω * f ω) +
            μ ^ 2 * (∑ ω ∈ s, w ω) := by
      dsimp [V]
      calc
        ∑ ω ∈ s, w ω * (f ω - μ) ^ 2
            = ∑ ω ∈ s, (w ω * (f ω) ^ 2 - 2 * μ * (w ω * f ω) + μ ^ 2 * w ω) := by
              refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (∑ ω ∈ s, w ω * (f ω) ^ 2) -
              (∑ ω ∈ s, 2 * μ * (w ω * f ω)) +
              (∑ ω ∈ s, μ ^ 2 * w ω) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ ω ∈ s, w ω * (f ω) ^ 2) -
              2 * μ * (∑ ω ∈ s, w ω * f ω) +
              μ ^ 2 * (∑ ω ∈ s, w ω) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hw1]
    dsimp [M2, μ]
    ring
  have hμsq_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have hV_nonneg : 0 ≤ V :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) (sq_nonneg _)
  have hratio : M2 / μ ^ 2 = 1 + V / μ ^ 2 := by
    rw [hvar_eq, sub_div, div_self hμsq_pos.ne']
    ring
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio]
    have : 0 ≤ V / μ ^ 2 := div_nonneg hV_nonneg hμsq_pos.le
    linarith
  · rw [hratio]
    constructor
    · intro hEq ω hω hwpos
      have hV0 : V = 0 := by
        have hdiv0 : V / μ ^ 2 = 0 := by linarith
        exact (div_eq_zero_iff.1 hdiv0).resolve_right hμsq_pos.ne'
      have hterm0 : w ω * (f ω - μ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))).1 hV0 ω hω
      have hsq0 : (f ω - μ) ^ 2 = 0 :=
        (mul_eq_zero.1 hterm0).resolve_left hwpos.ne'
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    · intro hconst
      have hV0 : V = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        rcases eq_or_lt_of_le (hw ω hω) with hw0 | hwpos
        · simp [← hw0]
        · simp [hconst ω hω hwpos]
      simp [hV0]

end GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherence
