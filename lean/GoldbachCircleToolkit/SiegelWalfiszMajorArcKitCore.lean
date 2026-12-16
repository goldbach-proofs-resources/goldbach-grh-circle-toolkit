/-
Copyright (c) 2026 ProofMesh Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Unconditional Siegel-Walfisz local major-arc models and finite energy comparison

This module packages the *unconditional* finite interface behind the classical
Siegel-Walfisz major-arc approximation
`S(a / q + beta) ~ (mu(q) / phi(q)) * v(beta)`, without any GRH hypothesis.
All objects are finite sums over explicit `Finset`s, so every statement is a
theorem of ordinary mathematics over the complex numbers.

## Finite model

* `arcPhase t = exp(2 * pi * i * t)` is the additive character on `R`.
* `expSum w X alpha = sum_{n = 1}^{X} w n * e(alpha n)` is a finite weighted
  exponential sum.
* `archimedeanSum X beta = sum_{n = 1}^{X} e(beta n)` is the archimedean factor
  `v(beta)`.
* `apCount w X q r` counts the `n <= X` with `n % q = r` with weight `w n`, and
  `apExpSum w X q r beta` is the corresponding exponential sum over that
  progression.
* `majorArcLocalModel q X beta = (mu(q) / phi(q)) * v(beta)` is the local
  major-arc model at a primitive rational point `a / q`.

## Main declarations

* `majorArcLocalDiff`, `majorSet`, `minorSet`: the local approximation error
  `S - M` on a finite frequency set, and the major/minor partition
  `minorSet full P = full \ majorSet full P`.
* `major_minor_exact_partition`: exact decomposition of a product sum over
  `majorSet full P` and `minorSet full P` with the model inserted on the major
  part and the local error kept explicit.
* `major_minor_triangle_bound`: replacement bound for the quadratic product
  `S ^ 2 * G` in terms of the local error and the minor part.
* `ramanujan_sum_orthogonality_mod_q`: finite-modulus reduced-residue sum
  orthogonality, conjugate symmetry, real-valuedness, and the exact bound
  `||c_q(m)|| <= phi(q)`, reusing `CoprimeRamanujan.ramanujanSum` and its
  Mobius inversion from `CoprimeRamanujanExponentialKit`.
* `major_arc_singular_factor_split`: for `(a, q) = 1`, the average of the
  reduced-residue phases times the archimedean factor equals the local
  major-arc model, splitting off the singular factor `mu(q) / phi(q)`.
* `siegel_walfisz_ap_to_exp_sum_transfer`: the core unconditional bridge. If
  every reduced progression has error at most `E` at all levels `n <= X`, and
  the union of non-reduced progressions has total mass at most `T` at all
  levels `n <= X`, then
  `||S(a / q + beta) - (mu(q) / phi(q)) * v(beta)|| <= phi(q) * E * (1 + X * B)
  + T * (1 + X * B)` with `B = ||e(beta) - 1||`. The proof groups the sum by
  residue class modulo `q` and applies Finset summation by parts (Abel) to each
  progression.
* `major_arc_l2_energy_comparison` and its reverse companion: finite L2 energy
  replacement and reverse-triangle bounds driven by the local error alone.

Independently authored for `goldbach-grh-circle-toolkit`; Apache-2.0. Only
targeted Mathlib modules plus the existing CoprimeRamanujan kit are imported,
and every proof uses the standard kernel foundations.
-/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import GoldbachCircleToolkit.CoprimeRamanujanExponentialKit

open Finset
open scoped BigOperators
open GoldbachCircleToolkit.CoprimeRamanujan

namespace GoldbachCircleToolkit.SiegelWalfiszMajorArc

/-! ## Section 1: additive characters, finite exponential sums, and local model -/

/-- The additive character `e(t) = exp(2 * pi * i * t)` on the real line. -/
noncomputable def arcPhase (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- The finite weighted exponential sum `S(alpha) = sum_{n = 1}^{X} w n * e(alpha n)`. -/
noncomputable def expSum (w : ℕ → ℂ) (X : ℕ) (α : ℝ) : ℂ :=
  ∑ i ∈ Finset.range X, w (i + 1) * arcPhase (α * ((i + 1 : ℕ) : ℝ))

/-- The archimedean exponential sum `v(beta) = sum_{n = 1}^{X} e(beta n)`. -/
noncomputable def archimedeanSum (X : ℕ) (β : ℝ) : ℂ :=
  ∑ i ∈ Finset.range X, arcPhase (β * ((i + 1 : ℕ) : ℝ))

/-- Weighted count of `1 <= n <= X` in the residue class `r` modulo `q`. -/
noncomputable def apCount (w : ℕ → ℂ) (X q r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range X, if (i + 1) % q = r then w (i + 1) else 0

/-- Weighted exponential sum over `1 <= n <= X` in the residue class `r` modulo `q`. -/
noncomputable def apExpSum (w : ℕ → ℂ) (X q r : ℕ) (β : ℝ) : ℂ :=
  ∑ i ∈ Finset.range X,
    if (i + 1) % q = r then w (i + 1) * arcPhase (β * ((i + 1 : ℕ) : ℝ)) else 0

/-- The unconditional local major-arc model `(mu(q) / phi(q)) * v(beta)`. -/
noncomputable def majorArcLocalModel (q X : ℕ) (β : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * archimedeanSum X β

/-- Pointwise local major-arc approximation error `S - M` at a frequency. -/
def majorArcLocalDiff {α : Type*} (S M : α → ℂ) (t : α) : ℂ :=
  S t - M t

/-- The finite major-arc subset of a finite set of frequencies. -/
def majorSet {α : Type*} [DecidableEq α] (full : Finset α) (P : α → Prop)
    [DecidablePred P] : Finset α :=
  full.filter P

/-- The finite minor-arc complement `fullSet \ majorSet`. -/
def minorSet {α : Type*} [DecidableEq α] (full : Finset α) (P : α → Prop)
    [DecidablePred P] : Finset α :=
  full \ majorSet full P

/-- Finite L2 energy of a complex function over a finite set of frequencies. -/
noncomputable def arcEnergy {α : Type*} (F : α → ℂ) (s : Finset α) : ℝ :=
  ∑ t ∈ s, ‖F t‖ ^ 2

/-! ## Section 2: elementary phase identities -/

private lemma arcPhase_add (x y : ℝ) : arcPhase (x + y) = arcPhase x * arcPhase y := by
  unfold arcPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma arcPhase_nat (m : ℕ) : arcPhase (m : ℝ) = 1 := by
  unfold arcPhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma arcPhase_add_nat (t : ℝ) (m : ℕ) : arcPhase (t + (m : ℝ)) = arcPhase t := by
  rw [arcPhase_add, arcPhase_nat, mul_one]

private lemma norm_arcPhase (t : ℝ) : ‖arcPhase t‖ = 1 := by
  unfold arcPhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma arcPhase_succ_sub (β : ℝ) (i : ℕ) :
    arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) - arcPhase (β * ((i + 1 : ℕ) : ℝ)) =
      arcPhase (β * ((i + 1 : ℕ) : ℝ)) * (arcPhase β - 1) := by
  have h : β * ((i + 1 + 1 : ℕ) : ℝ) = β * ((i + 1 : ℕ) : ℝ) + β := by
    push_cast
    ring
  rw [h, arcPhase_add]
  ring

private lemma norm_arcPhase_succ_sub (β : ℝ) (i : ℕ) :
    ‖arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) - arcPhase (β * ((i + 1 : ℕ) : ℝ))‖ =
      ‖arcPhase β - 1‖ := by
  rw [arcPhase_succ_sub, norm_mul, norm_arcPhase, one_mul]

private lemma sum_arcPhase_coprime_eq_ramanujanSum (q : ℕ) (m : ℤ) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        arcPhase ((m : ℝ) * (b : ℝ) / (q : ℝ))) = CoprimeRamanujan.ramanujanSum q m := by
  unfold CoprimeRamanujan.ramanujanSum arcPhase
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  push_cast
  ring

/-! ## Section 3: major/minor partitions and replacement bounds -/

/-- Exact partition of a product sum into the model contribution on the major
set, the local replacement error on the major set, and the untouched minor set. -/
theorem major_minor_exact_partition {α : Type*} [DecidableEq α]
    (S M G : α → ℂ) (full : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ t ∈ full, S t * G t) =
      (∑ t ∈ majorSet full P, M t * G t)
        + (∑ t ∈ majorSet full P, majorArcLocalDiff S M t * G t)
        + (∑ t ∈ minorSet full P, S t * G t) := by
  have hunion : majorSet full P ∪ minorSet full P = full := by
    unfold majorSet minorSet
    exact Finset.union_sdiff_of_subset (Finset.filter_subset P full)
  have hdisj : Disjoint (majorSet full P) (minorSet full P) := by
    unfold majorSet minorSet
    exact Finset.disjoint_sdiff
  have hterm : (∑ t ∈ majorSet full P, S t * G t) =
      (∑ t ∈ majorSet full P, M t * G t)
        + (∑ t ∈ majorSet full P, majorArcLocalDiff S M t * G t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold majorArcLocalDiff
    ring
  calc
    (∑ t ∈ full, S t * G t)
        = ∑ t ∈ majorSet full P ∪ minorSet full P, S t * G t := by rw [hunion]
    _ = (∑ t ∈ majorSet full P, S t * G t)
          + (∑ t ∈ minorSet full P, S t * G t) := Finset.sum_union hdisj
    _ = ((∑ t ∈ majorSet full P, M t * G t)
          + (∑ t ∈ majorSet full P, majorArcLocalDiff S M t * G t))
          + (∑ t ∈ minorSet full P, S t * G t) := by rw [hterm]

/-- Replacement bound for the quadratic product `S ^ 2 * G`: replacing `S` by the
local model `M` on the major set costs at most the local error times the sum of
the two endpoint norms, plus the untouched minor-set contribution. -/
theorem major_minor_triangle_bound {α : Type*} [DecidableEq α]
    (S M G : α → ℂ) (full : Finset α) (P : α → Prop) [DecidablePred P]
    (ε : ℝ) (hε : ∀ t ∈ majorSet full P, ‖majorArcLocalDiff S M t‖ ≤ ε) :
    ‖(∑ t ∈ full, S t ^ 2 * G t) - (∑ t ∈ majorSet full P, M t ^ 2 * G t)‖
      ≤ ε * (∑ t ∈ majorSet full P, (‖S t‖ + ‖M t‖) * ‖G t‖)
        + ∑ t ∈ minorSet full P, ‖S t‖ ^ 2 * ‖G t‖ := by
  have hunion : majorSet full P ∪ minorSet full P = full := by
    unfold majorSet minorSet
    exact Finset.union_sdiff_of_subset (Finset.filter_subset P full)
  have hdisj : Disjoint (majorSet full P) (minorSet full P) := by
    unfold majorSet minorSet
    exact Finset.disjoint_sdiff
  have hfull : (∑ t ∈ full, S t ^ 2 * G t) =
      (∑ t ∈ majorSet full P, S t ^ 2 * G t)
        + (∑ t ∈ minorSet full P, S t ^ 2 * G t) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsub : (∑ t ∈ majorSet full P, S t ^ 2 * G t)
        - (∑ t ∈ majorSet full P, M t ^ 2 * G t) =
      ∑ t ∈ majorSet full P, (S t ^ 2 - M t ^ 2) * G t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hmajor : ‖∑ t ∈ majorSet full P, (S t ^ 2 - M t ^ 2) * G t‖
      ≤ ε * (∑ t ∈ majorSet full P, (‖S t‖ + ‖M t‖) * ‖G t‖) := by
    calc
      ‖∑ t ∈ majorSet full P, (S t ^ 2 - M t ^ 2) * G t‖
          ≤ ∑ t ∈ majorSet full P, ‖(S t ^ 2 - M t ^ 2) * G t‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ majorSet full P, ε * ((‖S t‖ + ‖M t‖) * ‖G t‖) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hdiff : ‖S t - M t‖ ≤ ε := by
            simpa [majorArcLocalDiff] using hε t ht
          have hε0 : 0 ≤ ε := (norm_nonneg (S t - M t)).trans hdiff
          have hsum : ‖S t + M t‖ ≤ ‖S t‖ + ‖M t‖ := norm_add_le _ _
          have hsq : S t ^ 2 - M t ^ 2 = (S t - M t) * (S t + M t) := by ring
          rw [norm_mul, hsq, norm_mul]
          have hprod : ‖S t - M t‖ * ‖S t + M t‖ ≤ ε * (‖S t‖ + ‖M t‖) :=
            mul_le_mul hdiff hsum (norm_nonneg _) hε0
          calc
            ‖S t - M t‖ * ‖S t + M t‖ * ‖G t‖
                = (‖S t - M t‖ * ‖S t + M t‖) * ‖G t‖ := rfl
            _ ≤ (ε * (‖S t‖ + ‖M t‖)) * ‖G t‖ :=
                mul_le_mul_of_nonneg_right hprod (norm_nonneg (G t))
            _ = ε * ((‖S t‖ + ‖M t‖) * ‖G t‖) := by ring
      _ = ε * (∑ t ∈ majorSet full P, (‖S t‖ + ‖M t‖) * ‖G t‖) := by
          rw [Finset.mul_sum]
  have hminor : ‖∑ t ∈ minorSet full P, S t ^ 2 * G t‖
      ≤ ∑ t ∈ minorSet full P, ‖S t‖ ^ 2 * ‖G t‖ := by
    calc
      ‖∑ t ∈ minorSet full P, S t ^ 2 * G t‖
          ≤ ∑ t ∈ minorSet full P, ‖S t ^ 2 * G t‖ := norm_sum_le _ _
      _ = ∑ t ∈ minorSet full P, ‖S t‖ ^ 2 * ‖G t‖ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [norm_mul, norm_pow]
  have heq : (∑ t ∈ full, S t ^ 2 * G t) - (∑ t ∈ majorSet full P, M t ^ 2 * G t) =
      (∑ t ∈ majorSet full P, (S t ^ 2 - M t ^ 2) * G t)
        + (∑ t ∈ minorSet full P, S t ^ 2 * G t) := by
    rw [hfull]
    calc
      (∑ t ∈ majorSet full P, S t ^ 2 * G t)
            + (∑ t ∈ minorSet full P, S t ^ 2 * G t)
            - (∑ t ∈ majorSet full P, M t ^ 2 * G t)
          = ((∑ t ∈ majorSet full P, S t ^ 2 * G t)
              - (∑ t ∈ majorSet full P, M t ^ 2 * G t))
              + (∑ t ∈ minorSet full P, S t ^ 2 * G t) := by abel
      _ = _ := by rw [hsub]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hmajor hminor)

/-! ## Section 4: Ramanujan sums and the singular factor split -/

/-- The reduced-residue additive-character sum of modulus `q`:
- additive-character orthogonality `sum_{b in (Z/q)^×} e(m b / q) e(-n b / q) = c_q(m - n)`;
- conjugate symmetry and real-valuedness of `c_q(m)`;
- the exact finite bound `||c_q(m)|| <= phi(q)`.
The sum is the existing `CoprimeRamanujan.ramanujanSum`; no separate helper
is introduced. -/
theorem ramanujan_sum_orthogonality_mod_q (q : ℕ) (hq : 1 ≤ q) (m n : ℤ) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        arcPhase ((m : ℝ) * (b : ℝ) / (q : ℝ)) * arcPhase (-((n : ℝ) * (b : ℝ) / (q : ℝ))))
        = CoprimeRamanujan.ramanujanSum q (m - n) ∧
      (starRingEnd ℂ) (CoprimeRamanujan.ramanujanSum q m) =
          CoprimeRamanujan.ramanujanSum q (-m) ∧
      (starRingEnd ℂ) (CoprimeRamanujan.ramanujanSum q m) =
          CoprimeRamanujan.ramanujanSum q m ∧
      (CoprimeRamanujan.ramanujanSum q m).im = 0 ∧
      ‖CoprimeRamanujan.ramanujanSum q m‖ ≤ (Nat.totient q : ℝ) := by
  have hreal : (starRingEnd ℂ) (CoprimeRamanujan.ramanujanSum q m) =
      CoprimeRamanujan.ramanujanSum q m := by
    rw [CoprimeRamanujan.ramanujanSum_eq_sum_divisors_moebius q hq m, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · simp [map_mul]
    · simp
  have hneg : CoprimeRamanujan.ramanujanSum q (-m) = CoprimeRamanujan.ramanujanSum q m := by
    rw [CoprimeRamanujan.ramanujanSum_eq_sum_divisors_moebius q hq (-m),
      CoprimeRamanujan.ramanujanSum_eq_sum_divisors_moebius q hq m]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdvd : ((d : ℤ) ∣ -m) ↔ ((d : ℤ) ∣ m) := dvd_neg
    by_cases h : ((d : ℤ) ∣ m)
    · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hdvd.mp h), ite_eq_right h]
  have hbound : ‖CoprimeRamanujan.ramanujanSum q m‖ ≤ (Nat.totient q : ℝ) := by
    unfold CoprimeRamanujan.ramanujanSum
    calc
      ‖∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (b : ℂ) / (q : ℂ)))‖
          ≤ ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
              ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (b : ℂ) / (q : ℂ)))‖ :=
          norm_sum_le _ _
      _ = ∑ _b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (b : ℂ) / (q : ℂ)) =
              (((2 * Real.pi * ((m : ℝ) * (b : ℝ) / (q : ℝ))) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h, Complex.norm_exp_ofReal_mul_I]
      _ = (Nat.totient q : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ((Finset.range q).filter (fun b => Nat.Coprime b q)).card =
              Nat.totient q := by
            rw [Nat.totient_eq_card_coprime q]
            congr 1
            ext b
            simp [Nat.coprime_comm]
          exact_mod_cast hcard
  refine ⟨?_, ?_, ?_, ?_, hbound⟩
  · calc
      (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          arcPhase ((m : ℝ) * (b : ℝ) / (q : ℝ)) *
            arcPhase (-((n : ℝ) * (b : ℝ) / (q : ℝ))))
          = ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
              arcPhase (((m - n : ℤ) : ℝ) * (b : ℝ) / (q : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← arcPhase_add]
            congr 1
            push_cast
            ring
      _ = CoprimeRamanujan.ramanujanSum q (m - n) :=
          sum_arcPhase_coprime_eq_ramanujanSum q (m - n)
  · exact hreal.trans hneg.symm
  · exact hreal
  · exact (Complex.conj_eq_iff_im.mp hreal)

/-- For a primitive residue `a` modulo `q`, the average of the reduced-residue
phases times the archimedean factor is the local major-arc model: the singular
factor `mu(q) / phi(q)` splits off from the archimedean sum `v(beta)`. -/
theorem major_arc_singular_factor_split (q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q)
    (X : ℕ) (β : ℝ) :
    (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * archimedeanSum X β) / (Nat.totient q : ℂ)
      = majorArcLocalModel q X β := by
  have hphase : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) = CoprimeRamanujan.ramanujanSum q (a : ℤ) := by
    have h := sum_arcPhase_coprime_eq_ramanujanSum q (a : ℤ)
    simpa using h
  rw [← Finset.sum_mul, hphase]
  rw [CoprimeRamanujan.ramanujanSum_coprime_eq_moebius q hq (a : ℤ) (by simpa using ha)]
  unfold majorArcLocalModel
  ring

/-! ## Section 5: Abel summation and the Siegel-Walfisz transfer -/

private lemma sum_range_mod_partition (q X : ℕ) (hq : 1 ≤ q) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range X, f (i + 1)) =
      ∑ r ∈ Finset.range q,
        ∑ i ∈ Finset.range X, if (i + 1) % q = r then f (i + 1) else 0 := by
  have hmap : ∀ i ∈ Finset.range X, (i + 1) % q ∈ Finset.range q := by
    intro i _
    rw [Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range X) (t := Finset.range q)
    (g := fun i : ℕ => (i + 1) % q) hmap (fun i : ℕ => f (i + 1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter]

private lemma expSum_eq_sum_residue (w : ℕ → ℂ) (X q a : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    expSum w X ((a : ℝ) / (q : ℝ) + β) =
      ∑ r ∈ Finset.range q, arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β := by
  unfold expSum
  rw [sum_range_mod_partition q X hq
    (fun n => w n * arcPhase (((a : ℝ) / (q : ℝ) + β) * (n : ℝ)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold apExpSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hmod : (i + 1) % q = r
  · rw [ite_eq_left hmod, ite_eq_left hmod]
    have harg : ((a : ℝ) / (q : ℝ) + β) * ((i + 1 : ℕ) : ℝ) =
        ((a : ℝ) * (r : ℝ) / (q : ℝ) + β * ((i + 1 : ℕ) : ℝ)) +
          (a : ℝ) * (((i + 1) / q : ℕ) : ℝ) := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hn : ((i + 1 : ℕ) : ℝ) = (q : ℝ) * (((i + 1) / q : ℕ) : ℝ) + (r : ℝ) := by
        have h := Nat.div_add_mod (i + 1) q
        rw [hmod] at h
        exact_mod_cast h.symm
      rw [hn]
      field_simp
      ring
    rw [harg]
    have hshift : arcPhase (((a : ℝ) * (r : ℝ) / (q : ℝ) + β * ((i + 1 : ℕ) : ℝ)) +
        (a : ℝ) * (((i + 1) / q : ℕ) : ℝ)) =
        arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ) + β * ((i + 1 : ℕ) : ℝ)) := by
      have hm : (a : ℝ) * (((i + 1) / q : ℕ) : ℝ) =
          ((a * ((i + 1) / q) : ℕ) : ℝ) := by push_cast; ring
      rw [hm]
      exact arcPhase_add_nat _ _
    rw [hshift, arcPhase_add]
    ring
  · rw [ite_eq_right hmod, ite_eq_right hmod, mul_zero]

private lemma apExpSum_abel (w : ℕ → ℂ) (X q r : ℕ) (β : ℝ) :
    apExpSum w X q r β =
      apCount w X q r * arcPhase (β * (X : ℝ)) -
        ∑ i ∈ Finset.range (X - 1),
          apCount w (i + 1) q r *
            (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) - arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
  rcases X with _ | k
  · simp [apExpSum, apCount]
  · have hlhs : apExpSum w (k + 1) q r β =
        ∑ i ∈ Finset.range (k + 1),
          (if (i + 1) % q = r then w (i + 1) else 0) *
            arcPhase (β * ((i + 1 : ℕ) : ℝ)) := by
      unfold apExpSum
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : (i + 1) % q = r <;> simp [h]
    have h := Finset.sum_range_by_parts'
      (f := fun i => if (i + 1) % q = r then w (i + 1) else 0)
      (g := fun i => arcPhase (β * ((i + 1 : ℕ) : ℝ))) (k + 1)
    have h' : (∑ i ∈ Finset.range (k + 1),
          (if (i + 1) % q = r then w (i + 1) else 0) *
            arcPhase (β * ((i + 1 : ℕ) : ℝ))) =
        (∑ i ∈ Finset.range (k + 1),
            (if (i + 1) % q = r then w (i + 1) else 0)) *
            arcPhase (β * ((k + 1 - 1 + 1 : ℕ) : ℝ)) -
          ∑ i ∈ Finset.range (k + 1 - 1),
            (∑ j ∈ Finset.range (i + 1),
                (if (j + 1) % q = r then w (j + 1) else 0)) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
      simpa [smul_eq_mul] using h
    rw [hlhs, h']
    have hk1 : k + 1 - 1 = k := by omega
    simp only [hk1, apCount]

private lemma archimedeanSum_abel (X : ℕ) (β : ℝ) :
    archimedeanSum X β =
      (X : ℂ) * arcPhase (β * (X : ℝ)) -
        ∑ i ∈ Finset.range (X - 1),
          ((i + 1 : ℕ) : ℂ) *
            (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) - arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
  rcases X with _ | k
  · simp [archimedeanSum]
  · unfold archimedeanSum
    have h := Finset.sum_range_by_parts'
      (f := fun _ : ℕ => (1 : ℂ))
      (g := fun i => arcPhase (β * ((i + 1 : ℕ) : ℝ))) (k + 1)
    have h' : (∑ i ∈ Finset.range (k + 1), arcPhase (β * ((i + 1 : ℕ) : ℝ))) =
        (∑ _i ∈ Finset.range (k + 1), (1 : ℂ)) *
            arcPhase (β * ((k + 1 - 1 + 1 : ℕ) : ℝ)) -
          ∑ i ∈ Finset.range (k + 1 - 1),
            (∑ _j ∈ Finset.range (i + 1), (1 : ℂ)) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
      simpa [smul_eq_mul] using h
    rw [h']
    have hk1 : k + 1 - 1 = k := by omega
    simp only [hk1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma apExpSum_sub_model_bound (w : ℕ → ℂ) (X q r : ℕ) (β E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ n ≤ X, ‖apCount w n q r - (n : ℂ) / (Nat.totient q : ℂ)‖ ≤ E) :
    ‖apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ)‖
      ≤ E * (1 + (X : ℝ) * ‖arcPhase β - 1‖) := by
  have hdiff : apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ) =
      (apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ)) -
        ∑ i ∈ Finset.range (X - 1),
          (apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
            (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
              arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
    rw [apExpSum_abel, archimedeanSum_abel]
    have hdiv : (((X : ℂ) * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            ((i + 1 : ℕ) : ℂ) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ)))) / (Nat.totient q : ℂ)) =
        (X : ℂ) / (Nat.totient q : ℂ) * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            (((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
      rw [sub_div]
      congr 1
      · ring
      · rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hdiv]
    calc
      (apCount w X q r * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            apCount w (i + 1) q r *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))))
        - ((X : ℂ) / (Nat.totient q : ℂ) * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            (((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))))
        = (apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ)) -
          ((∑ i ∈ Finset.range (X - 1),
              apCount w (i + 1) q r *
                (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                  arcPhase (β * ((i + 1 : ℕ) : ℝ))))
            - ∑ i ∈ Finset.range (X - 1),
              (((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
                (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                  arcPhase (β * ((i + 1 : ℕ) : ℝ)))) := by ring
      _ = (apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            (apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ))) := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  rw [hdiff]
  set B : ℝ := ‖arcPhase β - 1‖
  have hB0 : 0 ≤ B := norm_nonneg _
  calc
    ‖(apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ)) -
        ∑ i ∈ Finset.range (X - 1),
          (apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
            (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
              arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖
        ≤ ‖(apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ))‖ +
            ∑ i ∈ Finset.range (X - 1),
              ‖(apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
                (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                  arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖ := by
          calc
            ‖(apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ)) -
                ∑ i ∈ Finset.range (X - 1),
                  (apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
                    (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                      arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖
                ≤ ‖(apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ))‖ +
                    ‖∑ i ∈ Finset.range (X - 1),
                      (apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
                        (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                          arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖ := norm_sub_le _ _
            _ ≤ ‖(apCount w X q r - (X : ℂ) / (Nat.totient q : ℂ)) * arcPhase (β * (X : ℝ))‖ +
                  ∑ i ∈ Finset.range (X - 1),
                    ‖(apCount w (i + 1) q r - ((i + 1 : ℕ) : ℂ) / (Nat.totient q : ℂ)) *
                      (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                        arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖ := by
                gcongr
                exact norm_sum_le _ _
    _ ≤ E * 1 + ∑ _i ∈ Finset.range (X - 1), E * B := by
          rw [norm_mul, norm_arcPhase, mul_one]
          refine add_le_add ?_ ?_
          · simpa using hE X le_rfl
          · refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_mul, norm_arcPhase_succ_sub]
            exact mul_le_mul_of_nonneg_right
              (hE (i + 1) (by rw [Finset.mem_range] at hi; omega)) hB0
    _ = E + ((X - 1 : ℕ) : ℝ) * (E * B) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    _ ≤ E * (1 + (X : ℝ) * B) := by
          have hXle : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast Nat.sub_le X 1
          have hEB : 0 ≤ E * B := mul_nonneg hE0 hB0
          have hmul : ((X - 1 : ℕ) : ℝ) * (E * B) ≤ (X : ℝ) * (E * B) :=
            mul_le_mul_of_nonneg_right hXle hEB
          nlinarith

private lemma sum_noncoprime_apExpSum_bound (w : ℕ → ℂ) (X q : ℕ) (β T : ℝ) (hT0 : 0 ≤ T)
    (hT : ∀ n ≤ X, ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ‖apCount w n q r‖ ≤ T) :
    ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ‖apExpSum w X q r β‖ ≤ T * (1 + (X : ℝ) * ‖arcPhase β - 1‖) := by
  set B : ℝ := ‖arcPhase β - 1‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hper : ∀ r, ‖apExpSum w X q r β‖ ≤ ‖apCount w X q r‖ +
      ∑ i ∈ Finset.range (X - 1), ‖apCount w (i + 1) q r‖ * B := by
    intro r
    rw [apExpSum_abel]
    calc
      ‖apCount w X q r * arcPhase (β * (X : ℝ)) -
          ∑ i ∈ Finset.range (X - 1),
            apCount w (i + 1) q r *
              (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖
          ≤ ‖apCount w X q r * arcPhase (β * (X : ℝ))‖ +
              ‖∑ i ∈ Finset.range (X - 1),
                apCount w (i + 1) q r *
                  (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                    arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖ := norm_sub_le _ _
      _ ≤ ‖apCount w X q r * arcPhase (β * (X : ℝ))‖ +
            ∑ i ∈ Finset.range (X - 1),
              ‖apCount w (i + 1) q r *
                (arcPhase (β * ((i + 1 + 1 : ℕ) : ℝ)) -
                  arcPhase (β * ((i + 1 : ℕ) : ℝ)))‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = ‖apCount w X q r‖ + ∑ i ∈ Finset.range (X - 1), ‖apCount w (i + 1) q r‖ * B := by
            rw [norm_mul, norm_arcPhase, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_arcPhase_succ_sub]
  calc
    ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q), ‖apExpSum w X q r β‖
        ≤ ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
            (‖apCount w X q r‖ +
              ∑ i ∈ Finset.range (X - 1), ‖apCount w (i + 1) q r‖ * B) :=
          Finset.sum_le_sum fun r _ => hper r
    _ = (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q), ‖apCount w X q r‖) +
          ∑ i ∈ Finset.range (X - 1),
            B * (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
              ‖apCount w (i + 1) q r‖) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
    _ ≤ T + ∑ _i ∈ Finset.range (X - 1), B * T := by
          refine add_le_add (hT X le_rfl) ?_
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact mul_le_mul_of_nonneg_left (hT (i + 1) (by omega)) hB0
    _ = T + ((X - 1 : ℕ) : ℝ) * (B * T) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ T * (1 + (X : ℝ) * B) := by
          have hXle : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast Nat.sub_le X 1
          have hBT : 0 ≤ B * T := mul_nonneg hB0 hT0
          have hmul : ((X - 1 : ℕ) : ℝ) * (B * T) ≤ (X : ℝ) * (B * T) :=
            mul_le_mul_of_nonneg_right hXle hBT
          nlinarith

/-- **Unconditional Siegel-Walfisz local transfer.** Let `w` be any complex
weights and let `q >= 1`, `a` coprime to `q`. Assume that for every `n <= X`
the weighted count in each reduced residue class `r` modulo `q` is
`n / phi(q)` within error `E`, and that the total weighted mass of all
non-reduced residue classes (`gcd(r, q) > 1`) is at most `T` at every level
`n <= X`. Then the exponential sum at the major-arc point `a / q + beta`
satisfies the explicit unconditional bound
`||S(a/q + beta) - (mu(q)/phi(q)) * v(beta)|| <= phi(q) * E * (1 + X * B)
+ T * (1 + X * B)`, with `B = ||e(beta) - 1||`. -/
theorem siegel_walfisz_ap_to_exp_sum_transfer
    (w : ℕ → ℂ) (X q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q) (β : ℝ)
    (E T : ℝ) (hE0 : 0 ≤ E) (hT0 : 0 ≤ T)
    (hE : ∀ n ≤ X, ∀ r < q, Nat.Coprime r q →
      ‖apCount w n q r - (n : ℂ) / (Nat.totient q : ℂ)‖ ≤ E)
    (hT : ∀ n ≤ X, ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ‖apCount w n q r‖ ≤ T) :
    ‖expSum w X ((a : ℝ) / (q : ℝ) + β) - majorArcLocalModel q X β‖
      ≤ (Nat.totient q : ℝ) * (E * (1 + (X : ℝ) * ‖arcPhase β - 1‖))
        + T * (1 + (X : ℝ) * ‖arcPhase β - 1‖) := by
  classical
  have hsum : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) = (ArithmeticFunction.moebius q : ℂ) := by
    have h := sum_arcPhase_coprime_eq_ramanujanSum q (a : ℤ)
    have h' : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        CoprimeRamanujan.ramanujanSum q (a : ℤ) := by
      simpa using h
    rw [h', CoprimeRamanujan.ramanujanSum_coprime_eq_moebius q hq (a : ℤ) (by simpa using ha)]
  have hmodel : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (archimedeanSum X β / (Nat.totient q : ℂ)))
      = majorArcLocalModel q X β := by
    rw [← Finset.sum_mul, hsum]
    unfold majorArcLocalModel
    ring
  have hmajor : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β)
      = majorArcLocalModel q X β +
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ)) := by
    have hdecomp : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β) =
        (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (archimedeanSum X β / (Nat.totient q : ℂ))) +
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hdecomp, hmodel]
  have hdiff : expSum w X ((a : ℝ) / (q : ℝ) + β) - majorArcLocalModel q X β =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))) +
        ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β := by
    rw [expSum_eq_sum_residue w X q a hq β]
    have hsplit : (∑ r ∈ Finset.range q,
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β)
        = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β) +
          ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
            arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => Nat.Coprime r q)
        (fun r => arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β)).symm
    rw [hsplit, hmajor]
    abel
  rw [hdiff]
  set B : ℝ := ‖arcPhase β - 1‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hmaj_err : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))‖)
      ≤ (Nat.totient q : ℝ) * (E * (1 + (X : ℝ) * B)) := by
    have h1 : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
          (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))‖)
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            E * (1 + (X : ℝ) * B) := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [norm_mul, norm_arcPhase, one_mul]
      have hr' : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      exact apExpSum_sub_model_bound w X q r β E hE0 (fun n hn => hE n hn r hrlt hr')
    calc
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))‖)
          ≤ _ := h1
      _ = ((Finset.range q).filter (fun r => Nat.Coprime r q)).card *
            (E * (1 + (X : ℝ) * B)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient q : ℝ) * (E * (1 + (X : ℝ) * B)) := by
            have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card =
                Nat.totient q := by
              rw [Nat.totient_eq_card_coprime q]
              congr 1
              ext r
              simp [Nat.coprime_comm]
            rw [hcard]
  have hmin_err : (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β‖)
      ≤ T * (1 + (X : ℝ) * B) := by
    calc
      (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β‖)
          = ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
              ‖apExpSum w X q r β‖ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [norm_mul, norm_arcPhase, one_mul]
      _ ≤ T * (1 + (X : ℝ) * B) := sum_noncoprime_apExpSum_bound w X q β T hT0 hT
  calc
    ‖(∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))) +
        ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β‖
        ≤ ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
                (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))‖ +
            ‖∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
              arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β‖ := norm_add_le _ _
    _ ≤ (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
              (apExpSum w X q r β - archimedeanSum X β / (Nat.totient q : ℂ))‖) +
          (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
            ‖arcPhase ((a : ℝ) * (r : ℝ) / (q : ℝ)) * apExpSum w X q r β‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (Nat.totient q : ℝ) * (E * (1 + (X : ℝ) * B)) + T * (1 + (X : ℝ) * B) :=
          add_le_add hmaj_err hmin_err

/-! ## Section 6: L2 energy comparison -/

private lemma norm_add_sq_le_two (A B : ℂ) : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have h1 : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
  have h2 : ‖A + B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    have hmul : 0 ≤ (‖A‖ + ‖B‖ - ‖A + B‖) * (‖A‖ + ‖B‖ + ‖A + B‖) :=
      mul_nonneg (by linarith [norm_nonneg (A + B)]) (by linarith [norm_nonneg (A + B)])
    nlinarith
  have h3 : (‖A‖ + ‖B‖) ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  exact h2.trans h3

/-- Finite L2 energy replacement on the major set: if the local error is at
most `ε` on every major frequency, then the actual energy over the full set is
at most the actual minor-set energy plus twice the model energy on the major
set, plus `2 * |majorSet| * ε ^ 2`. -/
theorem major_arc_l2_energy_comparison {α : Type*} [DecidableEq α]
    (S M : α → ℂ) (full : Finset α) (P : α → Prop) [DecidablePred P] (ε : ℝ)
    (hε : ∀ t ∈ majorSet full P, ‖majorArcLocalDiff S M t‖ ≤ ε) :
    arcEnergy S full ≤ arcEnergy S (minorSet full P)
        + 2 * arcEnergy M (majorSet full P) + 2 * ((majorSet full P).card : ℝ) * ε ^ 2 := by
  have hunion : majorSet full P ∪ minorSet full P = full := by
    unfold majorSet minorSet
    exact Finset.union_sdiff_of_subset (Finset.filter_subset P full)
  have hdisj : Disjoint (majorSet full P) (minorSet full P) := by
    unfold majorSet minorSet
    exact Finset.disjoint_sdiff
  have hsplit : arcEnergy S full =
      arcEnergy S (majorSet full P) + arcEnergy S (minorSet full P) := by
    unfold arcEnergy
    rw [← Finset.sum_union hdisj, hunion]
  have hmajor : arcEnergy S (majorSet full P) ≤
      2 * arcEnergy M (majorSet full P) + 2 * ((majorSet full P).card : ℝ) * ε ^ 2 := by
    unfold arcEnergy
    calc
      ∑ t ∈ majorSet full P, ‖S t‖ ^ 2
          ≤ ∑ t ∈ majorSet full P, (2 * ‖M t‖ ^ 2 + 2 * ε ^ 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hdiff : ‖S t - M t‖ ≤ ε := by
              simpa [majorArcLocalDiff] using hε t ht
            have hε0 : 0 ≤ ε := (norm_nonneg (S t - M t)).trans hdiff
            have hS : S t = M t + (S t - M t) := by ring
            calc
              ‖S t‖ ^ 2 = ‖M t + (S t - M t)‖ ^ 2 :=
                congrArg (fun z : ℂ => ‖z‖ ^ 2) hS
              _ ≤ 2 * ‖M t‖ ^ 2 + 2 * ‖S t - M t‖ ^ 2 := norm_add_sq_le_two _ _
              _ ≤ 2 * ‖M t‖ ^ 2 + 2 * ε ^ 2 := by
                  have hsq : ‖S t - M t‖ ^ 2 ≤ ε ^ 2 := by
                    have hmul : 0 ≤ (ε - ‖S t - M t‖) * (ε + ‖S t - M t‖) :=
                      mul_nonneg (by linarith)
                        (by linarith [norm_nonneg (S t - M t), hε0])
                    nlinarith
                  nlinarith
      _ = 2 * (∑ t ∈ majorSet full P, ‖M t‖ ^ 2) +
            ((majorSet full P).card : ℝ) * (2 * ε ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = 2 * arcEnergy M (majorSet full P) +
            2 * ((majorSet full P).card : ℝ) * ε ^ 2 := by
            unfold arcEnergy
            ring
  linarith

/-- Reverse-triangle L2 energy comparison: the model energy on the major set is
also controlled by the actual energy plus the same local error budget. -/
theorem major_arc_l2_energy_comparison_reverse {α : Type*} [DecidableEq α]
    (S M : α → ℂ) (full : Finset α) (P : α → Prop) [DecidablePred P] (ε : ℝ)
    (hε : ∀ t ∈ majorSet full P, ‖majorArcLocalDiff S M t‖ ≤ ε) :
    arcEnergy M (majorSet full P) ≤
      2 * arcEnergy S (majorSet full P) + 2 * ((majorSet full P).card : ℝ) * ε ^ 2 := by
  unfold arcEnergy
  calc
    ∑ t ∈ majorSet full P, ‖M t‖ ^ 2
        ≤ ∑ t ∈ majorSet full P, (2 * ‖S t‖ ^ 2 + 2 * ε ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hdiff : ‖S t - M t‖ ≤ ε := by
            simpa [majorArcLocalDiff] using hε t ht
          have hε0 : 0 ≤ ε := (norm_nonneg (S t - M t)).trans hdiff
          have hM : M t = S t + (M t - S t) := by ring
          have hnorm : ‖M t - S t‖ ≤ ε := by
            rw [norm_sub_rev]
            exact hdiff
          calc
            ‖M t‖ ^ 2 = ‖S t + (M t - S t)‖ ^ 2 :=
              congrArg (fun z : ℂ => ‖z‖ ^ 2) hM
            _ ≤ 2 * ‖S t‖ ^ 2 + 2 * ‖M t - S t‖ ^ 2 := norm_add_sq_le_two _ _
            _ ≤ 2 * ‖S t‖ ^ 2 + 2 * ε ^ 2 := by
                have hsq : ‖M t - S t‖ ^ 2 ≤ ε ^ 2 := by
                  have hmul : 0 ≤ (ε - ‖M t - S t‖) * (ε + ‖M t - S t‖) :=
                    mul_nonneg (by linarith)
                      (by linarith [norm_nonneg (M t - S t), hε0])
                  nlinarith
                nlinarith
    _ = 2 * (∑ t ∈ majorSet full P, ‖S t‖ ^ 2) +
          ((majorSet full P).card : ℝ) * (2 * ε ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (∑ t ∈ majorSet full P, ‖S t‖ ^ 2) +
          2 * ((majorSet full P).card : ℝ) * ε ^ 2 := by
          ring

end GoldbachCircleToolkit.SiegelWalfiszMajorArc
