import Mathlib

/-!
# Elementary exponential sums below a modulus and the Möbius divisor sum

The sums here are the elementary exponential sums over the integers below a modulus, written
the way they are restated in the upstream certificates: the frequency `a` is a natural number,
the exponent is `((2 * π * a * b / q : ℝ) : ℂ) * I`, and the index set is `(range q).filter`
with the coprimality or divisibility condition spelled out.

* The Möbius divisor sum and its coprimality-indicator form are the two steps of the proof of
  the Ramanujan sum.  Over `ℂ` and over `ℝ` they are on `main` already (named below), so here
  they are private lemmas and not part of the interface.
* `exp_two_pi_phase_eq_pow`: the phase is a power of a root of unity.
  `geom_sum_coprime_eq_ite`: one period of it adds up to `1` when the modulus is `1` and to
  `0` otherwise, at a coprime frequency.
* `range_filter_dvd_eq_image_range_mul` and `sum_range_filter_dvd`: the multiples of a divisor
  `d` of `q` below `q`, reindexed by `0, …, q / d - 1`.  `divisor_slice_eq_ite`: the exponential
  sum over those multiples collapses to one period of the phase of modulus `q / d`.
* `ramanujan_sum_coprime_eq_moebius`: the Ramanujan sum at a coprime frequency is `μ q`;
  `ramanujan_sum_prime_eq_neg_one` is the prime case.

The statements, in this form, and the proofs of the geometric sum, the reindexing, the
divisor slice and the Ramanujan sum are adapted from `lean/Conjectures/Goldbach/Cert15.lean`
and `lean/Conjectures/Goldbach/Cert119.lean` of CGandGameEngineLearner/goldbach-proofs at
commit `1e0dc60e`, namespace `Conjectures.Goldbach` (Apache License 2.0, the licence of that
repository).  The second file names zhiyuan338 as the author of the five Ramanujan-sum lemmas,
originally in Goldbach PR #476.  The Möbius divisor sum is stated there over `ℂ` and over `ℝ`
in other files; the version over an arbitrary commutative ring, the sum form of the
reindexing and the prime case are new.  See `docs/attribution.d/CoprimeExponentialSumKit.md`.

What is already on `main`, and how this module relates to it:

* `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_divisors` (over `ℂ`) and
  `GoldbachCircleToolkit.SelbergSieve.sum_moebius_divisors_eq_ite` (over `ℝ`) are the Möbius
  divisor sum; `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_indicator` and
  `GoldbachCircleToolkit.SelbergSieve.coprime_indicator` its indicator form.  The private
  lemmas here repeat them for the proof of the Ramanujan sum.
* `GoldbachCircleToolkit.CoprimeRamanujan.sum_exp_mod_eq` and
  `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_E_range_mul` evaluate the full geometric sum
  at an integer frequency; `geom_sum_coprime_eq_ite` is the coprime case in the upstream form.
* `GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum_coprime_eq_moebius` and
  `GoldbachCircleToolkit.ramanujanSum_coprime_eq_moebius` (in `CongruenceVarianceCircleKit`)
  evaluate the Ramanujan sum at an integer frequency, each in its own exponent convention.

Those modules depend on heavier ones; this one depends on `Mathlib` only and states everything
in the upstream form, so that it can be exported as a small fragment.
-/

namespace GoldbachCircleToolkit.CoprimeExponentialSum

open Finset ArithmeticFunction

/-! ### The Möbius divisor sum -/

/-- The divisor sum of the Möbius function: `1` at `1` and `0` elsewhere, over any commutative
ring.  This is `ArithmeticFunction.coe_moebius_mul_coe_zeta` read at `n`.  Over `ℂ` it is
`GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_divisors` and over `ℝ` it is
`GoldbachCircleToolkit.SelbergSieve.sum_moebius_divisors_eq_ite`. -/
private theorem sum_moebius_divisors {R : Type*} [CommRing R] (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : R)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction R => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := R))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- The indicator of coprimality with `q` as a Möbius divisor sum: `1` on the units, `0`
elsewhere.  Over `ℂ` this is `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_indicator`
with the filtered sum unfolded, and over `ℝ` it is
`GoldbachCircleToolkit.SelbergSieve.coprime_indicator`. -/
private theorem coprime_indicator_eq_sum_moebius_dvd (q b : ℕ) (hq : 0 < q) :
    (if Nat.Coprime b q then (1 : ℂ) else 0)
      = ∑ d ∈ q.divisors, if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  have hgcd0 : Nat.gcd b q ≠ 0 :=
    (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b q) hq).ne'
  have hdiv : (Nat.gcd b q).divisors = q.divisors.filter (fun d => d ∣ b) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨⟨h2, hq.ne'⟩, h1⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨⟨h2, h1⟩, hgcd0⟩
  have hsum := sum_moebius_divisors (R := ℂ) (Nat.gcd b q)
  rw [hdiv, Finset.sum_filter] at hsum
  rw [hsum]

/-! ### One period of a root of unity -/

/-- The phase `exp (2πi a k / m)` written as the `k`-th power of the `a`-th power of the
standard root of unity `exp (2πi / m)`.  This is the step every upstream certificate repeats
before summing. -/
theorem exp_two_pi_phase_eq_pow (m a k : ℕ) :
    Complex.exp ((2 * Real.pi * (a : ℝ) * k / m : ℝ) * Complex.I)
      = ((Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ a) ^ k := by
  have hexp : ((2 * Real.pi * (a : ℝ) * k / m : ℝ) : ℂ) * Complex.I
      = ((a * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_nat_mul, pow_mul]

/-- A geometric sum of roots of unity of order `m`, averaged over one period: `1` when
`m = 1`, and `0` otherwise at a frequency coprime to `m`.  The full sum at an integer
frequency, `if m ∣ k then m else 0`, is `GoldbachCircleToolkit.CoprimeRamanujan.sum_exp_mod_eq` and
`GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_E_range_mul`. -/
theorem geom_sum_coprime_eq_ite (m : ℕ) (hm : 0 < m) (a : ℕ) (ha : Nat.Coprime a m) :
    (∑ k ∈ Finset.range m, Complex.exp ((2 * Real.pi * (a : ℝ) * k / m : ℝ) * Complex.I))
      = if m = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm.ne') with h1 | hm1
  · subst h1
    simp
  · rw [ite_eq_right (show ¬(m = 1) by omega)]
    rw [Finset.sum_congr rfl (fun k _ => exp_two_pi_phase_eq_pow m a k)]
    exact (Complex.isPrimitiveRoot_exp m hm.ne').pow_of_coprime a ha |>.geom_sum_eq_zero hm1

/-! ### The multiples of a divisor below the modulus -/

/-- The multiples of a divisor `d` of `q` below `q`, reindexed by `0, …, q / d - 1`. -/
theorem range_filter_dvd_eq_image_range_mul (q d : ℕ) (hd : d ∈ q.divisors) :
    (Finset.range q).filter (fun b => d ∣ b) = (Finset.range (q / d)).image (fun k => d * k) := by
  obtain ⟨hdvd, hq0⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hq0)
  have hkey : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hbq, ⟨k, rfl⟩⟩
    refine ⟨k, ?_, rfl⟩
    have hlt : d * k < d * (q / d) := by rwa [hkey]
    exact Nat.lt_of_mul_lt_mul_left hlt
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, dvd_mul_right d k⟩
    have hlt : d * k < d * (q / d) := (Nat.mul_lt_mul_left hd0).mpr hk
    rwa [hkey] at hlt

/-- Summing over the multiples of a divisor `d` of `q` below `q` is summing over
`0, …, q / d - 1` after the reindexing `k ↦ d * k`.  The same identity over `ℂ` is
`TwistedGRHResidue.aux_sum_filter_dvd_range`, in the conditional tier, which the certified
tier cannot use; `GoldbachCircleToolkit.SelbergApp.sum_multiples_divisors` is the analogue
for `Finset.divisors` instead of `Finset.range`. -/
theorem sum_range_filter_dvd {C : Type*} [AddCommMonoid C] (q d : ℕ) (hd : d ∈ q.divisors)
    (f : ℕ → C) :
    (∑ b ∈ (Finset.range q).filter (fun b => d ∣ b), f b)
      = ∑ k ∈ Finset.range (q / d), f (d * k) := by
  obtain ⟨hdvd, hq0⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hq0)
  rw [range_filter_dvd_eq_image_range_mul q d hd]
  exact Finset.sum_image (g := fun k => d * k) (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h)

/-- The sum over the multiples of one divisor `d` of `q`, collapsed to one period of the phase
of modulus `q / d`: `1` when `d = q`, and `0` otherwise at a frequency coprime to `q`. -/
theorem divisor_slice_eq_ite (q d : ℕ) (hq : 0 < q) (hd : d ∈ q.divisors) (a : ℕ)
    (ha : Nat.Coprime a q) :
    (∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I))
      = if q / d = 1 then 1 else 0 := by
  obtain ⟨hdvd, hq0⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hq0)
  have hkey : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd0
  have hcop : Nat.Coprime a (q / d) :=
    ha.coprime_dvd_right ⟨d, by rw [Nat.mul_comm]; exact hkey.symm⟩
  have hqcast : ((q : ℕ) : ℂ) = (d : ℂ) * ((q / d : ℕ) : ℂ) := by
    have h1 : (d : ℂ) * ((q / d : ℕ) : ℂ) = ((d * (q / d) : ℕ) : ℂ) := by push_cast; ring
    rw [h1, hkey]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hmC : ((q / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [sum_range_filter_dvd q d hd]
  refine Eq.trans (Finset.sum_congr rfl ?_) (geom_sum_coprime_eq_ite (q / d) hm0 a hcop)
  intro k _
  congr 1
  push_cast
  rw [hqcast]
  field_simp

/-! ### The Ramanujan sum at a coprime frequency -/

/-- The Ramanujan sum at a frequency `a` coprime to `q` is the Möbius function of `q`:
the sum of `exp (2πi a b / q)` over the integers `b < q` coprime to `q`.  The same identity at
an integer frequency is `GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum_coprime_eq_moebius` and
`GoldbachCircleToolkit.ramanujanSum_coprime_eq_moebius` (in `CongruenceVarianceCircleKit`). -/
theorem ramanujan_sum_coprime_eq_moebius (q : ℕ) (hq : 0 < q) (a : ℕ) (ha : Nat.Coprime a q) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I))
      = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  classical
  calc (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I))
      = ∑ b ∈ Finset.range q, (if Nat.Coprime b q then (1 : ℂ) else 0) *
          Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hc : Nat.Coprime b q <;> simp [hc]
    _ = ∑ b ∈ Finset.range q, Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I) *
          (∑ d ∈ q.divisors, if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [coprime_indicator_eq_sum_moebius_dvd q b hq, mul_comm]
    _ = ∑ b ∈ Finset.range q, ∑ d ∈ q.divisors,
          Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I) *
            (if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
    _ = ∑ d ∈ q.divisors, ∑ b ∈ Finset.range q,
          Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I) *
            (if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
            Complex.exp ((2 * Real.pi * (a : ℝ) * b / q : ℝ) * Complex.I) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hdb : d ∣ b <;> simp [hdb, mul_comm]
    _ = ∑ d ∈ q.divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if q / d = 1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [divisor_slice_eq_ite q d hq hd a ha]
    _ = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
      have hmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hq.ne'⟩
      rw [Finset.sum_eq_single q]
      · rw [Nat.div_self hq]; simp
      · intro d hd hdq
        have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
        have hne : q / d ≠ 1 := by
          intro h1
          refine hdq ?_
          have h2 : d * (q / d) = q := Nat.mul_div_cancel' hdvd
          rw [h1, Nat.mul_one] at h2
          exact h2
        simp [hne]
      · intro hqnot
        exact absurd hmem hqnot

/-- At a prime modulus the Ramanujan sum at a coprime frequency is `-1`. -/
theorem ramanujan_sum_prime_eq_neg_one {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : Nat.Coprime a p) :
    (∑ b ∈ (Finset.range p).filter (fun b => Nat.Coprime b p),
        Complex.exp ((2 * Real.pi * (a : ℝ) * b / p : ℝ) * Complex.I)) = -1 := by
  rw [ramanujan_sum_coprime_eq_moebius p (Nat.Prime.pos hp) a ha,
    ArithmeticFunction.moebius_apply_prime hp]
  norm_num

end GoldbachCircleToolkit.CoprimeExponentialSum
