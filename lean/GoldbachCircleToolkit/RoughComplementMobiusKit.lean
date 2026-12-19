/-
Copyright (c) 2026 Xsingh-Luo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Rough complements collapse the Moebius window sum

Consider primes in a central window: p < N with N <= j * p <= (j - 1) * N, and a
weight w supported on admissible divisors d of the complement N - p, meaning
d^2 <= N, d squarefree, and every prime factor of d is at most N^(1/3) (an
Eratosthenes-type sieve level). The window quantity is the sum over the window
of the squared divisor sum of w over the divisors of N - p.

Three exact facts are proved here.

* Rough-support vanishing: if the complement is prime, or a product of two
  primes larger than N^(1/3), then no admissible divisor other than 1 divides
  it, so the inner divisor sum collapses to w 1 (divisor_sum_eq_one,
  inner_sum_eq_one_of_prime, inner_sum_eq_one_of_semiprime).
* Consequently the window quantity dominates the number of prime-pair
  complements plus the number of rough semiprime complements
  (card_add_card_le_sieveSum).
* The window is symmetric under p |-> N - p. If 4 divides N there is no fixed
  point, so any bound strictly below semiprime count + 2 forces the window to
  contain no prime-pair complement at all (no_pair_of_sieveSum_lt,
  window_free_of_sieveSum_lt).

Thus a sub-critical window bound is a parity-type statement about prime pairs,
not a statement about sieve error terms. As a calibration, the unit weight turns
the window quantity into the plain count of window primes (sieveSum_single_one).
-/

namespace GoldbachCircleToolkit.RoughComplementMobius
/-- Primes in the central window [N / j, (j - 1) * N / j]. -/
def windowPrimes (N j : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)

/-- Window primes whose complement is a product of two primes larger than N^(1/3). -/
noncomputable def windowSemis (N j : ℕ) : Finset ℕ := by
  classical
  exact (windowPrimes N j).filter (fun p =>
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p)

/-- Window primes whose complement is prime, i.e. ordered Goldbach representations. -/
def windowPairs (N j : ℕ) : Finset ℕ :=
  (windowPrimes N j).filter (fun p => (N - p).Prime)

/-- The frozen quantity upper N j w. -/
def sieveSum (N j : ℕ) (w : ℕ →₀ ℚ) : ℚ :=
  ∑ p ∈ windowPrimes N j, (∑ d ∈ (N - p).divisors, w d) ^ 2

/-- Admissibility of the sieve weight in the frozen statement. -/
def Admissible (N : ℕ) (w : ℕ →₀ ℚ) : Prop :=
  ∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N

lemma windowPrimes_mem_iff (N j p : ℕ) :
    p ∈ windowPrimes N j ↔ p < N ∧ Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N := by
  unfold windowPrimes
  simp only [Finset.mem_filter, Finset.mem_range]

lemma windowPairs_mem_iff (N j p : ℕ) :
    p ∈ windowPairs N j ↔ p ∈ windowPrimes N j ∧ Nat.Prime (N - p) := by
  unfold windowPairs
  exact Finset.mem_filter

lemma windowSemis_mem_iff (N j p : ℕ) :
    p ∈ windowSemis N j ↔ p ∈ windowPrimes N j ∧
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p := by
  classical
  simp only [windowSemis, Finset.mem_filter]

/-- A prime larger than N^(1/3) is rough. -/
lemma rough_of_prime {N m : ℕ} (hm : m.Prime) (hm3 : N < m ^ 3) :
    ∀ r ∈ m.primeFactors, N < r ^ 3 := by
  intro r hr
  obtain ⟨hrp, hrm, -⟩ := Nat.mem_primeFactors.mp hr
  rcases hm.eq_one_or_self_of_dvd r hrm with h | h
  · exact absurd h hrp.ne_one
  · rw [h]; exact hm3

/-- A product of two primes above N^(1/3) is rough. -/
lemma rough_of_semiprime {N r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≤ s) (hN : N < r ^ 3) : ∀ q ∈ (r * s).primeFactors, N < q ^ 3 := by
  intro q hq
  obtain ⟨hqprime, hqd, -⟩ := Nat.mem_primeFactors.mp hq
  rcases hqprime.dvd_mul.mp hqd with h | h
  · rcases hr.eq_one_or_self_of_dvd q h with hq1 | hqr
    · exact absurd hq1 hqprime.ne_one |> False.elim |> fun _ => by omega
    · rw [hqr]; exact hN
  · rcases hs.eq_one_or_self_of_dvd q h with hq1 | hqs
    · exact absurd hq1 hqprime.ne_one |> False.elim |> fun _ => by omega
    · rw [hqs]; exact lt_of_lt_of_le hN (Nat.pow_le_pow_left hrs 3)

/-- No admissible divisor d ≠ 1 divides a rough complement. -/
lemma not_mem_support_of_rough {N : ℕ} {w : ℕ →₀ ℚ} (hw : Admissible N w)
    {m d : ℕ} (hm0 : m ≠ 0) (hrough : ∀ r ∈ m.primeFactors, N < r ^ 3)
    (hdvd : d ∣ m) (hd1 : d ≠ 1) : w d = 0 := by
  by_contra hne
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm0 (Nat.zero_dvd.mp hdvd)
  have hsupp : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨-, -, hall⟩ := hw d hsupp
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hqm : q ∣ m := hqd.trans hdvd
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩
  have hq3 : q ^ 3 ≤ N := hall q (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩)
  have : N < q ^ 3 := hrough q hqmem
  omega

/-- The inner divisor sum is exactly the top coefficient on a rough complement. -/
lemma divisor_sum_eq_one {N : ℕ} {w : ℕ →₀ ℚ} (hw : Admissible N w) (hw1 : w 1 = 1)
    {m : ℕ} (hm0 : m ≠ 0) (hrough : ∀ r ∈ m.primeFactors, N < r ^ 3) :
    ∑ d ∈ m.divisors, w d = 1 := by
  rw [← hw1]
  refine Finset.sum_eq_single 1 ?_ ?_
  · intro d hd hd1
    exact not_mem_support_of_rough hw hm0 hrough (Nat.dvd_of_mem_divisors hd) hd1
  · intro h
    exact absurd (Nat.one_mem_divisors.mpr hm0) h

/-- The window complement is at least N / j. -/
lemma le_mul_sub {N j : ℕ} (hj : 1 ≤ j) {p : ℕ} (hp : p ∈ windowPrimes N j) :
    N ≤ j * (N - p) := by
  obtain ⟨hpN, -, hjp, hjple⟩ := (windowPrimes_mem_iff N j p).mp hp
  have hsplit : j * N = (j - 1) * N + N := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [Nat.add_mul, one_mul]
  have h1 : j * p + N ≤ j * N := by
    rw [hsplit]
    exact Nat.add_le_add_right hjple N
  have hsub : j * (N - p) = j * N - j * p := Nat.mul_sub j N p
  rw [hsub]
  omega

/-- N < m^3 for a window complement. -/
lemma cube_gt_of_le_mul {N j m : ℕ} (hj : j ^ 3 < N) (hm : N ≤ j * m) (hm1 : 1 ≤ m) :
    N < m ^ 3 := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hj
  have h1 : N ^ 3 ≤ (j * m) ^ 3 := Nat.pow_le_pow_left hm 3
  have h1' : (j * m) ^ 3 = j ^ 3 * m ^ 3 := Nat.mul_pow j m 3
  have hpos : 0 < m ^ 3 := pow_pos (by omega : 0 < m) 3
  have h2 : j ^ 3 * m ^ 3 < N * m ^ 3 := Nat.mul_lt_mul_of_pos_right hj hpos
  have h3 : N ^ 3 < N * m ^ 3 := by
    rw [h1'] at h1
    exact lt_of_le_of_lt h1 h2
  have h4 : N * N ^ 2 < N * m ^ 3 := by
    have hpow : N ^ 3 = N * N ^ 2 := by ring
    rwa [hpow] at h3
  have h5 : N ^ 2 < m ^ 3 := Nat.lt_of_mul_lt_mul_left h4
  have h6 : N ≤ N ^ 2 := by
    have hpow : N ^ 2 = N * N := by ring
    rw [hpow]
    exact Nat.le_mul_of_pos_right N hNpos
  exact lt_of_le_of_lt h6 h5

/-- The inner sum equals 1 on prime complements. -/
lemma inner_sum_eq_one_of_prime {N : ℕ} {w : ℕ →₀ ℚ} (hw : Admissible N w) (hw1 : w 1 = 1)
    {j p : ℕ} (hp : p ∈ windowPrimes N j) (hprime : (N - p).Prime) (hj3 : j ^ 3 < N)
    (hj : 1 ≤ j) : ∑ d ∈ (N - p).divisors, w d = 1 := by
  obtain ⟨hpN, -, -, -⟩ := (windowPrimes_mem_iff N j p).mp hp
  have hm0 : N - p ≠ 0 := by omega
  have hm1 : 1 ≤ N - p := by omega
  have hm3 : N < (N - p) ^ 3 := cube_gt_of_le_mul hj3 (le_mul_sub hj hp) hm1
  exact divisor_sum_eq_one hw hw1 hm0 (rough_of_prime hprime hm3)

/-- The inner sum equals 1 on rough semiprime complements. -/
lemma inner_sum_eq_one_of_semiprime {N : ℕ} {w : ℕ →₀ ℚ} (hw : Admissible N w)
    (hw1 : w 1 = 1) {j p : ℕ} (hp : p ∈ windowPrimes N j)
    (hsemi : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p) :
    ∑ d ∈ (N - p).divisors, w d = 1 := by
  obtain ⟨r, s, hr, hs, hrs, hr3, hrs_eq⟩ := hsemi
  obtain ⟨hpN, -, -, -⟩ := (windowPrimes_mem_iff N j p).mp hp
  have hm0 : N - p ≠ 0 := by omega
  have hprod : r * s ≠ 0 := by
    have hr0 : 0 < r := hr.pos
    have hs0 : 0 < s := hs.pos
    positivity
  rw [← hrs_eq]
  exact divisor_sum_eq_one hw hw1 hprod (rough_of_semiprime hr hs hrs hr3)

/-- Window sum dominates Goldbach pairs plus rough semiprimes. -/
lemma card_add_card_le_sieveSum {N j : ℕ} {w : ℕ →₀ ℚ} (hj : 3 ≤ j) (hj3 : j ^ 3 < N)
    (hw : Admissible N w) (hw1 : w 1 = 1) :
    ((windowPairs N j).card : ℚ) + ((windowSemis N j).card : ℚ) ≤ sieveSum N j w := by
  have hj1 : 1 ≤ j := by omega
  have hsubP : windowPairs N j ⊆ windowPrimes N j := by
    intro p hp; exact ((windowPairs_mem_iff N j p).mp hp).1
  have hsubS : windowSemis N j ⊆ windowPrimes N j := by
    intro p hp; exact ((windowSemis_mem_iff N j p).mp hp).1
  have hdisj : Disjoint (windowPairs N j) (windowSemis N j) := by
    rw [Finset.disjoint_left]
    intro p hp hpS
    have hprime : (N - p).Prime := ((windowPairs_mem_iff N j p).mp hp).2
    obtain ⟨-, r, s, hr, hs, hrs, -, hrs_eq⟩ := (windowSemis_mem_iff N j p).mp hpS
    have hcomp : ¬ (N - p).Prime := by
      rw [← hrs_eq]
      intro hcon
      have hdvd : r ∣ r * s := Dvd.intro s rfl
      rcases hcon.eq_one_or_self_of_dvd r hdvd with h1 | h1
      · exact hr.ne_one h1
      · have hs1 : s = 1 := by
          refine Nat.mul_left_cancel hr.pos ?_
          rw [mul_one]
          exact h1.symm
        exact hs.ne_one hs1
    exact hcomp hprime
  have hcard : ((windowPairs N j ∪ windowSemis N j).card : ℚ) =
      ((windowPairs N j).card : ℚ) + ((windowSemis N j).card : ℚ) := by
    rw [Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  rw [← hcard]
  have hunion : windowPairs N j ∪ windowSemis N j ⊆ windowPrimes N j :=
    Finset.union_subset hsubP hsubS
  have hterm : ∀ p ∈ windowPairs N j ∪ windowSemis N j,
      ((1 : ℚ)) = (∑ d ∈ (N - p).divisors, w d) ^ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpP | hpS
    · have hprime : (N - p).Prime := ((windowPairs_mem_iff N j p).mp hpP).2
      rw [inner_sum_eq_one_of_prime hw hw1 (hsubP hpP) hprime hj3 hj1]
      norm_num
    · obtain ⟨-, hsemi⟩ := (windowSemis_mem_iff N j p).mp hpS
      rw [inner_sum_eq_one_of_semiprime hw hw1 (hsubS hpS) hsemi]
      norm_num
  calc ((windowPairs N j ∪ windowSemis N j).card : ℚ)
      = ∑ p ∈ windowPairs N j ∪ windowSemis N j, (1 : ℚ) := by simp
    _ = ∑ p ∈ windowPairs N j ∪ windowSemis N j,
          (∑ d ∈ (N - p).divisors, w d) ^ 2 := by
        exact Finset.sum_congr rfl hterm
    _ ≤ ∑ p ∈ windowPrimes N j, (∑ d ∈ (N - p).divisors, w d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion (fun p _ _ => sq_nonneg _)

/-- The window is symmetric under p ↦ N - p. -/
lemma sub_mem_windowPairs {N j : ℕ} (hj : 1 ≤ j) {p : ℕ} (hp : p ∈ windowPairs N j) :
    N - p ∈ windowPairs N j := by
  obtain ⟨hpP, hcomp⟩ := (windowPairs_mem_iff N j p).mp hp
  obtain ⟨hpN, hpp, hjp, hjple⟩ := (windowPrimes_mem_iff N j p).mp hpP
  have hp0 : 0 < p := hpp.pos
  refine (windowPairs_mem_iff N j (N - p)).mpr ⟨?_, ?_⟩
  · refine (windowPrimes_mem_iff N j (N - p)).mpr ⟨by omega, hcomp, ?_, ?_⟩
    · exact le_mul_sub hj hpP
    · have hmul : j * (N - p) = j * N - j * p := Nat.mul_sub j N p
      have h1 : j * N - j * p ≤ j * N - N := Nat.sub_le_sub_left hjp (j * N)
      have h2 : j * N - N = (j - 1) * N := by
        have hsplit : j * N = (j - 1) * N + N := by
          conv_lhs => rw [← Nat.sub_add_cancel hj]
          rw [Nat.add_mul, one_mul]
        rw [hsplit, Nat.add_sub_cancel]
      rw [hmul]
      exact le_trans h1 (le_of_eq h2)
  · rw [Nat.sub_sub_self (le_of_lt hpN)]
    exact hpp

/-- Frozen inequality plus 4 ∣ N forces an empty Goldbach window. -/
theorem no_pair_of_sieveSum_lt {N j : ℕ} (hj : 3 ≤ j) (hjN : j ^ 3 < N) (h4 : 4 ∣ N)
    {w : ℕ →₀ ℚ} (hw : Admissible N w) (hw1 : w 1 = 1)
    (hlt : sieveSum N j w < ((windowSemis N j).card : ℚ) + 2) :
    windowPairs N j = ∅ := by
  have hj1 : 1 ≤ j := by omega
  have hmain := card_add_card_le_sieveSum hj hjN hw hw1
  have hcast : ((windowPairs N j).card : ℚ) < 2 := by linarith
  have hcard : (windowPairs N j).card < 2 := by exact_mod_cast hcast
  rcases Nat.eq_zero_or_pos (windowPairs N j).card with h0 | hpos
  · exact Finset.card_eq_zero.mp h0
  · exfalso
    have hone : (windowPairs N j).card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    have hmem0 : p ∈ windowPairs N j := by rw [hp]; exact Finset.mem_singleton_self p
    have hmem : N - p ∈ windowPairs N j := sub_mem_windowPairs hj1 hmem0
    rw [hp] at hmem
    have hpeq : N - p = p := Finset.mem_singleton.mp hmem
    obtain ⟨hpP, hcomp⟩ := (windowPairs_mem_iff N j p).mp hmem0
    obtain ⟨hpN, hpp, hjp, -⟩ := (windowPrimes_mem_iff N j p).mp hpP
    have hpN' : p ≤ N := le_of_lt hpN
    have hN2 : N = 2 * p := by omega
    obtain ⟨k, hk⟩ := h4
    have h4k : N = 4 * k := hk
    have hp2k : p = 2 * k := by omega
    have h2p : 2 ∣ p := ⟨k, hp2k⟩
    have hp2 : p = 2 := by
      rcases hpp.eq_one_or_self_of_dvd 2 h2p with h | h
      · exact absurd h (by norm_num)
      · exact h.symm
    have hbig : 27 ≤ j ^ 3 := by
      have := Nat.pow_le_pow_left hj 3
      norm_num at this
      exact this
    omega

/-- Human-readable form: the frozen inequality forbids every Goldbach representation
of N whose smaller prime lies in the central window. -/
theorem window_free_of_sieveSum_lt {N j : ℕ} (hj : 3 ≤ j) (hjN : j ^ 3 < N) (h4 : 4 ∣ N)
    {w : ℕ →₀ ℚ} (hw : Admissible N w) (hw1 : w 1 = 1)
    (hlt : sieveSum N j w < ((windowSemis N j).card : ℚ) + 2) :
    ∀ p : ℕ, Nat.Prime p → Nat.Prime (N - p) → ¬ (N ≤ j * p ∧ j * p ≤ (j - 1) * N) := by
  have hempty := no_pair_of_sieveSum_lt hj hjN h4 hw hw1 hlt
  intro p hpp hcomp hwin
  have hpN : p < N := by
    have := hcomp.two_le
    omega
  have hmem : p ∈ windowPrimes N j :=
    (windowPrimes_mem_iff N j p).mpr ⟨hpN, hpp, hwin.1, hwin.2⟩
  have hmemP : p ∈ windowPairs N j :=
    (windowPairs_mem_iff N j p).mpr ⟨hmem, hcomp⟩
  rw [hempty] at hmemP
  simp at hmemP


/-- Any weight supported only at 1 is admissible once N >= 1. -/
lemma admissible_single_one {N : ℕ} (hN : 1 ≤ N) (c : ℚ) :
    Admissible N (Finsupp.single 1 c) := by
  intro d hd
  have hd1 : d = 1 := by
    by_contra hne
    have hzero : (Finsupp.single 1 c) d = 0 := by
      simp [Finsupp.single_eq_of_ne hne]
    exact (Finsupp.mem_support_iff.mp hd) hzero
  subst hd1
  refine ⟨by simpa using hN, squarefree_one, ?_⟩
  intro r hr
  rw [Nat.primeFactors_one] at hr
  exact absurd hr (by simp)

/-- The unit weight turns the window quantity into the plain count of window primes. -/
lemma sieveSum_single_one (N j : ℕ) :
    sieveSum N j (Finsupp.single 1 (1 : ℚ)) = ((windowPrimes N j).card : ℚ) := by
  rw [sieveSum]
  calc (∑ p ∈ windowPrimes N j,
        (∑ d ∈ (N - p).divisors, (Finsupp.single 1 (1 : ℚ)) d) ^ 2)
      = ∑ _p ∈ windowPrimes N j, (1 : ℚ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        obtain ⟨hpN, -, -, -⟩ := (windowPrimes_mem_iff N j p).mp hp
        have hm0 : N - p ≠ 0 := by omega
        have hsum : (∑ d ∈ (N - p).divisors, (Finsupp.single 1 (1 : ℚ)) d) = 1 := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro d hd hd1
            rw [Finsupp.single_eq_of_ne hd1]
          · intro h
            exact absurd (Nat.one_mem_divisors.mpr hm0) h
        rw [hsum]
        norm_num
    _ = ((windowPrimes N j).card : ℚ) := by simp
end GoldbachCircleToolkit.RoughComplementMobius
