/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Covering systems of congruences

A finite family of residue classes `a i` modulo `m i` covers `Z` when every integer satisfies
at least one congruence `n ≡ a i (mod m i)`. The module provides the elementary periodicity and
density tools for such families, with no analytic input:

* `covering_periodic`: the covering condition is periodic with period `lcm m`, so it suffices to
  check the residues below `lcm m`;
* `card_class`: within a full period `m * t` a single residue class modulo `m` occurs exactly
  `t` times;
* `density_ge_one`: a covering family satisfies `1 ≤ ∑ i, 1 / m i` (union bound over a period);
* `sum_range_mul_bij` and `counting_decomp`: the bijection between `range (Q' * P)` and
  `range Q' × range P` given by division with remainder, used to split the count of uncovered
  residues along a factorisation `Q = p ^ e * Q'` of the period.

These are the standard ingredients of covering-system arguments (Erdos and later work), stated
in the form needed for elementary counting.
-/

namespace GoldbachCircleToolkit.CoveringSystem

open Finset

/-- The lcm of all moduli is a multiple of each modulus. -/
theorem dvd_lcm_univ {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : m i ∣ Finset.univ.lcm m :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- The lcm of pairwise positive moduli is positive. -/
theorem lcm_univ_pos {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    0 < Finset.univ.lcm m := by
  induction (Finset.univ : Finset (Fin k)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hm a) ih

/-- A residue class modulo `m` repeated with period `Q` covers the same integers as the
reduced representative. -/
theorem dvd_sub_emod {m Q : ℕ} (h : m ∣ Q) (x : ℤ) : (m : ℤ) ∣ (x - (x % (Q : ℤ))) := by
  have hQ : (m : ℤ) ∣ (Q : ℤ) := by exact_mod_cast h
  have hem : x - (x % (Q : ℤ)) = (Q : ℤ) * (x / (Q : ℤ)) := by
    rw [Int.emod_def]
    ring
  rw [hem]
  exact dvd_mul_of_dvd_left hQ _

/-- A covering system is periodic with period the lcm of its moduli. -/
theorem covering_periodic {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    ((∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) ↔
      (∀ n ∈ Finset.range (Finset.univ.lcm m),
        ∃ i : Fin k, (m i : ℤ) ∣ ((n : ℤ) - a i))) := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    have hQpos : 0 < Finset.univ.lcm m := lcm_univ_pos m hm
    set Q : ℕ := Finset.univ.lcm m with hQ
    set r : ℕ := (n % (Q : ℤ)).toNat with hr
    have hr_nonneg : 0 ≤ n % (Q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hQpos.ne')
    have hr_lt : (n % (Q : ℤ)) < (Q : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hQpos)
    have hrn : (r : ℤ) = n % (Q : ℤ) := by
      rw [hr, Int.toNat_of_nonneg hr_nonneg]
    have hrmem : r ∈ Finset.range Q := Finset.mem_range.mpr (by omega)
    obtain ⟨i, hi⟩ := h r hrmem
    refine ⟨i, ?_⟩
    have hsub : (m i : ℤ) ∣ ((r : ℤ) - a i) := hi
    have hdvd : (m i : ℤ) ∣ (n - (r : ℤ)) := by
      rw [hrn]
      exact dvd_sub_emod (dvd_lcm_univ m i) n
    have hkey : n - a i = (n - (r : ℤ)) + ((r : ℤ) - a i) := by ring
    rw [hkey]
    exact dvd_add hdvd hsub

/-- In a full period `m * t` a residue class modulo `m` occurs exactly `t` times. -/
theorem card_class {m t : ℕ} (hm : 0 < m) (a : ℤ) :
    ((Finset.range (m * t)).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - a))).card = t := by
  classical
  set r : ℕ := (a % (m : ℤ)).toNat with hr
  have hr_nonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (by exact_mod_cast hm.ne')
  have hr_lt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hm)
  have hrn : (r : ℤ) = a % (m : ℤ) := by rw [hr, Int.toNat_of_nonneg hr_nonneg]
  have hr_lt' : r < m := by omega
  have hiff : ∀ n : ℕ, ((m : ℤ) ∣ ((n : ℤ) - a)) ↔ n % m = r := by
    intro n
    have h1 : ((m : ℤ) ∣ ((n : ℤ) - a)) ↔ ((n : ℤ) - a) % (m : ℤ) = 0 :=
      ⟨fun h => Int.emod_eq_zero_of_dvd h, fun h => Int.dvd_of_emod_eq_zero h⟩
    rw [h1, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← hrn]
    constructor
    · intro h
      have h2 : ((n % m : ℕ) : ℤ) = (r : ℤ) := by
        rw [Int.natCast_emod]
        exact h
      exact_mod_cast h2
    · intro h
      rw [← Int.natCast_emod, h]
  have hset : (Finset.range (m * t)).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - a))
      = (Finset.range t).image (fun j => r + j * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hdvd⟩
      refine ⟨n / m, Nat.div_lt_of_lt_mul hlt, ?_⟩
      have hmod : n % m = r := (hiff n).mp hdvd
      have hdiv : n = m * (n / m) + r := by
        rw [← hmod]
        exact (Nat.div_add_mod n m).symm
      rw [Nat.mul_comm m (n / m), Nat.add_comm] at hdiv
      exact hdiv.symm
    · rintro ⟨j, hj, rfl⟩
      constructor
      · calc r + j * m < m + j * m := Nat.add_lt_add_right hr_lt' _
          _ = (j + 1) * m := by ring
          _ ≤ t * m := Nat.mul_le_mul_right _ (by omega)
          _ = m * t := Nat.mul_comm _ _
      · refine (hiff _).mpr ?_
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro j1 j2 h
    have hmul : j1 * m = j2 * m := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hm hmul

/-- Range sums over `range (Q' * P)` decompose into a double sum over residues modulo `Q'`. -/
theorem sum_range_mul_bij {Q' P : ℕ} (hQ' : 0 < Q') {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) :
    ∑ n ∈ Finset.range (Q' * P), g n
      = ∑ r ∈ Finset.range Q', ∑ t ∈ Finset.range P, g (r + t * Q') := by
  have hprod : (∑ b ∈ Finset.range Q' ×ˢ Finset.range P, g (b.1 + b.2 * Q'))
      = ∑ r ∈ Finset.range Q', ∑ t ∈ Finset.range P, g (r + t * Q') :=
    Finset.sum_product _ _ _
  rw [← hprod]
  apply Finset.sum_bij (fun n _ => (n % Q', n / Q'))
  · intro n hn
    simp only [Finset.mem_range] at hn ⊢
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt n hQ', Nat.div_lt_of_lt_mul hn⟩
  · intro n1 _ n2 _ h
    simp only [Prod.mk.injEq] at h
    calc n1 = Q' * (n1 / Q') + n1 % Q' := (Nat.div_add_mod n1 Q').symm
      _ = Q' * (n2 / Q') + n2 % Q' := by rw [h.1, h.2]
      _ = n2 := Nat.div_add_mod n2 Q'
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    simp only [Finset.mem_range] at hb1 hb2
    refine ⟨b.1 + b.2 * Q', ?_, ?_⟩
    · simp only [Finset.mem_range]
      calc b.1 + b.2 * Q' < Q' + b.2 * Q' := by omega
        _ = (b.2 + 1) * Q' := by ring
        _ ≤ P * Q' := Nat.mul_le_mul_right _ (by omega)
        _ = Q' * P := Nat.mul_comm _ _
    · refine Prod.ext ?_ ?_
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb1]
      · rw [Nat.add_mul_div_right _ _ hQ', Nat.div_eq_of_lt hb1]
        simp
  · intro n _
    congr 1
    rw [Nat.mul_comm (n / Q'), Nat.add_comm]
    exact (Nat.div_add_mod n Q').symm

/-- A covering system satisfies the density bound `1 ≤ ∑ i, 1 / m i`. -/
theorem density_ge_one {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hcover : ∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) :
    (1 : ℝ) ≤ ∑ i : Fin k, (1 : ℝ) / (m i : ℝ) := by
  classical
  have hmpos : ∀ i, 0 < m i := fun i => lt_trans zero_lt_one (hm i)
  set Q : ℕ := Finset.univ.lcm m with hQ
  have hQpos : 0 < Q := lcm_univ_pos m hmpos
  have hall : ∀ n ∈ Finset.range Q, ∃ i : Fin k, (m i : ℤ) ∣ ((n : ℤ) - a i) :=
    (covering_periodic a m hmpos).mp hcover
  let cls : Fin k → Finset ℕ :=
    fun i => (Finset.range Q).filter (fun n : ℕ => (m i : ℤ) ∣ ((n : ℤ) - a i))
  have hunion : Finset.univ.biUnion cls = Finset.range Q := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, _⟩
      exact hi
    · intro hn
      obtain ⟨i, hi⟩ := hall n (Finset.mem_range.mpr hn)
      exact ⟨i, hn, hi⟩
  have hbound : Q ≤ ∑ i : Fin k, Q / m i := by
    have h1 : (Finset.univ.biUnion cls).card ≤ ∑ i : Fin k, (cls i).card := by
      have := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := cls)
      simpa using this
    rw [hunion, Finset.card_range] at h1
    refine le_trans h1 (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    have hdvd : m i ∣ Q := dvd_lcm_univ m i
    have heq : Q = m i * (Q / m i) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel hdvd).symm
    have hrhs : m i * (Q / m i) / m i = Q / m i := by
      rw [Nat.mul_comm (m i) (Q / m i)]
      exact Nat.mul_div_cancel _ (hmpos i)
    have hc := card_class (hmpos i) (m := m i) (t := Q / m i) (a i)
    simp only [cls]
    rw [heq, hrhs]
    exact hc
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have h2 : (Q : ℝ) ≤ ∑ i : Fin k, (Q : ℝ) / (m i : ℝ) := by
    have hcast : ((Q : ℕ) : ℝ) ≤ ((∑ i : Fin k, Q / m i : ℕ) : ℝ) := by
      exact_mod_cast hbound
    refine le_trans hcast (le_of_eq ?_)
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.cast_div (dvd_lcm_univ m i) (by exact_mod_cast (hmpos i).ne')
  have h3 : (∑ i : Fin k, (Q : ℝ) / (m i : ℝ))
      = (Q : ℝ) * ∑ i : Fin k, (1 : ℝ) / (m i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hmpos i).ne'
    field_simp
  rw [h3] at h2
  nlinarith [h2, hQposR]

/-- Decomposing the count of uncovered residues along `Q = p ^ e * Q'`. -/
theorem counting_decomp (k p e Q' : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ)
    (hp : Nat.Prime p) (_hpQ' : ¬ p ∣ Q') (hQ' : 0 < Q') (_hm : ∀ i, 0 < m i)
    (hlcm : Finset.univ.lcm m = p ^ e * Q') :
    ((Finset.range (p ^ e * Q')).filter
        (fun n : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i)))).card
      = ∑ r ∈ Finset.range Q',
          ((Finset.range (p ^ e)).filter
            (fun t : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ (((r + t * Q' : ℕ) : ℤ) - a i)))).card := by
  have hP : 0 < p ^ e := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      simp
    · exact pow_pos hp.pos e
  simp only [Finset.card_filter]
  have h1 : (∑ n ∈ Finset.range (p ^ e * Q'),
      if (∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i))) then 1 else 0)
      = ∑ r ∈ Finset.range Q', ∑ t ∈ Finset.range (p ^ e),
          if (∀ i : Fin k, ¬ ((m i : ℤ) ∣ (((r + t * Q' : ℕ) : ℤ) - a i))) then 1 else 0 := by
    rw [mul_comm (p ^ e) Q']
    exact sum_range_mul_bij (M := ℕ) hQ'
      (fun n => if (∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i))) then 1 else 0)
  rw [h1]

end GoldbachCircleToolkit.CoveringSystem
