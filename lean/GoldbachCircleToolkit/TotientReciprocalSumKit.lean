import Mathlib

/-!
# Sums of reciprocal totients

Two elementary facts about Euler's function that upstream tasks keep re-deriving.

* `unitsBelow m` is the set of natural numbers below `m` coprime to `m`; `unitsBelow_card` says
  it has `φ m` elements.
* `q ≤ d (q) · φ (q)` (Gauss), read as `q / φ q ≤ d (q)` over `ℝ` and as
  `1 / φ q ≤ ∑_{a b = q} 1 / (a b)`; and, summing over `q ≤ Q` and opening the product,
  `∑_{q ≤ Q} 1 / φ q ≤ (1 + log Q) ^ 2`.

The last bound is what lets a sum over moduli weighted by `1 / φ q` be handled like a harmonic
sum, up to one further factor of `log`.  A per-task scan of `lean/Conjectures` in
`CGandGameEngineLearner/goldbach-proofs` finds `unitsBelow` defined in 38 tasks, `unitsBelow_card`
in 36, `sum_inv_totient_le` in 31 and `inv_totient_le_pairs` in 18.

## Attribution

**Adapted in part.**  The definition `unitsBelow`, the statements of `unitsBelow_card`,
`inv_totient_le_pairs` and `sum_inv_totient_le`, and the proofs of `unitsBelow_card` and
`sum_inv_totient_le` are those of `lean/Conjectures/Goldbach/RamCrt.lean` and of
`sum_inv_totient_le` in `lean/Conjectures/Goldbach/AlpogeWangPrimeBoxWholeFactorFourBoundsTransfer.lean`
(`CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).  `inv_totient_le_pairs` is proved here
through the separate statement `div_totient_le_divisorCount` instead of directly.  The other
statements are new; `docs/attribution.d/TotientReciprocalSumKit.md` says which is which.
-/

namespace GoldbachCircleToolkit.TotientReciprocalSum

open Finset

/-! ### A reduced residue system below `m` -/

/-- The natural numbers below `m` that are coprime to `m`. -/
def unitsBelow (m : ℕ) : Finset ℕ := (range m).filter (fun a => Nat.Coprime a m)

theorem mem_unitsBelow {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
  simp [unitsBelow]

/-- There are `φ m` of them. -/
theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  exact and_congr_right fun _ => Nat.coprime_comm

/-! ### `q / φ q` against the number of divisors -/

/-- `φ` is monotone along divisibility. -/
theorem totient_le_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : a.totient ≤ b.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr hb) (Nat.totient_dvd_of_dvd h)

/-- Gauss: `q ≤ d (q) φ (q)`, where `d` is the number of divisors. -/
theorem le_divisorCount_mul_totient (q : ℕ) (hq : 0 < q) :
    q ≤ q.divisors.card * q.totient := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient :=
      sum_le_sum fun d hd => totient_le_of_dvd hq (Nat.dvd_of_mem_divisors hd)
    _ = q.divisors.card * q.totient := by simp

/-- `q / φ q ≤ d (q)`, over the reals. -/
theorem div_totient_le_divisorCount (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / q.totient ≤ (q.divisors.card : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_le_iff₀ hφ).mpr (by exact_mod_cast le_divisorCount_mul_totient q hq)

/-- `1 / φ q` is at most the sum of `1 / (a b)` over the factorisations `a b = q`. -/
theorem inv_totient_le_pairs (q : ℕ) (hq : 0 < q) :
    1 / (q.totient : ℝ) ≤ ∑ ab ∈ q.divisorsAntidiagonal, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    1 / (q.totient : ℝ) = (q : ℝ)⁻¹ * ((q : ℝ) / q.totient) := by
      field_simp
    _ ≤ (q : ℝ)⁻¹ * (q.divisors.card : ℝ) :=
      mul_le_mul_of_nonneg_left (div_totient_le_divisorCount q hq) (inv_nonneg.mpr hq'.le)
    _ = ∑ _ab ∈ q.divisorsAntidiagonal, (q : ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (q : ℝ)⁻¹), sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      refine sum_congr rfl fun ab hab => ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, Nat.cast_mul, mul_inv_rev, mul_comm]

/-! ### The sum of reciprocal totients -/

/-- `∑_{q ≤ Q} 1 / φ q ≤ (1 + log Q) ^ 2`. -/
theorem sum_inv_totient_le (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 := by
  classical
  -- the factorisations `a b = q` of a `q ≤ Q` are the pairs in `[1, Q] ^ 2` with product `q`
  have hf (q : ℕ) (hq : q ∈ Icc 1 Q) :
      q.divisorsAntidiagonal =
        ((Icc 1 Q) ×ˢ Icc 1 Q).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
    obtain ⟨hq0, hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have h1 := Nat.fst_mem_divisors_of_mem_antidiagonal hab
      have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ Icc 1 Q :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
          (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ h1, hm _ h2⟩, (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hab
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hab).2, by omega⟩
  -- the harmonic sum over `[1, Q]`
  have hsum : (∑ i ∈ Icc 1 Q, ((i : ℝ))⁻¹) ≤ 1 + Real.log Q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Q
  calc
    (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ))
        ≤ ∑ q ∈ Icc 1 Q, ∑ ab ∈ q.divisorsAntidiagonal, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) :=
          sum_le_sum fun q hq => inv_totient_le_pairs q (mem_Icc.mp hq).1
    _ = ∑ q ∈ Icc 1 Q, ∑ ab ∈ ((Icc 1 Q) ×ˢ Icc 1 Q).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q),
          ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) :=
          sum_congr rfl fun q hq => by rw [hf q hq]
    _ = ∑ ab ∈ ((Icc 1 Q) ×ˢ Icc 1 Q).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ Icc 1 Q),
          ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) :=
          sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ ab ∈ (Icc 1 Q) ×ˢ Icc 1 Q, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ i ∈ Icc 1 Q, ((i : ℝ))⁻¹) ^ 2 := by
      rw [sq, sum_product, sum_mul_sum]
    _ ≤ (1 + Real.log Q) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum 2

/-- The same bound for any set of moduli below `Q`. -/
theorem sum_inv_totient_le_of_subset (Q : ℕ) {s : Finset ℕ} (hs : s ⊆ Icc 1 Q) :
    (∑ q ∈ s, 1 / (q.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans (sum_inv_totient_le Q)

end GoldbachCircleToolkit.TotientReciprocalSum
