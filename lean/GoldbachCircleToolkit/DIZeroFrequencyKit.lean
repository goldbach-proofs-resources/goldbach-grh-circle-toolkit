import GoldbachCircleToolkit.DICuspKloostermanKit
import GoldbachCircleToolkit.CongruenceVarianceCircleKit

set_option maxHeartbeats 1000000

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIZeroFrequency

open DICuspKloosterman

/-!
# Zero-frequency estimate for the cusp Kloosterman kernel

This shard carries the arithmetic scaffolding for the corrected zero-frequency bound

  | sum over delta in deltaSet of e(n delta / c) |  <=  2^(omega(gcd(w, q/w))) * gcd(n, c)

with `c = modulusC`.  The printed line of Deshouillers--Iwaniec p.257 is *not* this
statement: the printed form without the factor `2^(omega(gcd(w, q/w)))` is false, and
the factor is necessary.  Nothing here identifies the finite sum with the paper's
`S_aa(0, m1 - m2; c)`; that identification still requires an audit against the printed
page.

The declarations below are the parts that are already proved:

* the divisibility facts used by the localisation (blueprint step 1);
* the two completing-the-square identities used by the local substitutions;
* the geometric sum over a coset, in both directions, together with the
  characterisation of the phase ratio as a root of unity;
* the reduction of the zero-frequency kernel to the bare exponential sum, with the
  prefactor removed by taking the norm;
* the additive character on `ZMod c`, its reindexing from `Finset.range c`, and its
  factorisation across coprime moduli with the gcd with each factor preserved;
* the fact that over an odd prime power a unit has at most two square roots, which is
  the arithmetic core of the odd-prime branch of the local structure lemma;
* the odd-prime local structure of the solution set of `z ^ 2 ≡ D`, in the form that
  actually feeds the estimate: if some solution is not divisible by `p` then there are at
  most two solutions, and otherwise the sum reduces to the exponent `J - 2`.
* the odd-prime local bound itself: for an odd prime `p` and every exponent `J` the
  exponential sum over the solutions of `z ^ 2 ≡ D` modulo `p ^ J` is at most
  `2 * gcd m (p ^ J)`, and the same bound holds for the admissible part obtained by adding
  the two coprimality conditions `p ∤ z - γ` and `p ∤ z + γ`.
* the reduction from the modulus `p ^ k` to the local modulus `p ^ J`: the double sum over
  `y ∈ B` and `t ∈ range (p ^ (k - J))` is `p ^ (k - J)` times the local sum when the
  frequency is divisible by `p ^ (k - J)`, and is `0` otherwise, so a bound
  `C * gcd q (p ^ J)` at the local modulus becomes `C * gcd freq (p ^ k)` at the full
  modulus.  When `B ⊆ Z/p^J` the double sum is exactly the sum over the lifts of `B`; the
  lemma itself assumes no containment, `B` is an arbitrary `Finset ℕ`;
* the `j_p = 0` local bound: if `B ⊆ Z/p` misses at most one class then the exponential sum
  over `B` is at most `gcd m p`, with factor 1.  The statement carries `p.Prime`, which the
  proof uses to get `gcd m p = 1` when `p ∤ m`.
* the CRT bookkeeping used by the assembly: the two components of the Chinese remainder
  isomorphism on `ZMod (c₁ * c₂)` are the reductions of the canonical representative, and
  for coprime `c₁`, `c₂` the gcd with the product is the product of the two gcds;
* the rectangle sum decomposition: for coprime `c₁`, `c₂`, sets `B₁ ⊆ Z/c₁`, `B₂ ⊆ Z/c₂`
  and any frequency `n`, the sum over `δ ∈ Z/(c₁ c₂)` with `δ mod c₁ ∈ B₁` and
  `δ mod c₂ ∈ B₂` of `e(n δ / (c₁ c₂))` is the product of the two local sums at frequencies
  `m₁`, `m₂` with `gcd m₁ c₁ = gcd n c₁` and `gcd m₂ c₂ = gcd n c₂`; if the local sums are
  bounded by `C₁ * gcd m c₁` and `C₂ * gcd m c₂` for every frequency `m`, the product is
  bounded by `C₁ * C₂ * gcd n (c₁ c₂)`.  The assembly over the primes of `c` is done in
  blueprint step 11.
* the prime-power localisation of the admissible classes: the prime-local predicate `pAdm`,
  the equivalence between `deltaAdmissible δ` and the conjunction of `pAdm P p δ` over the
  primes dividing `P.modulusC`, and the fact that `pAdm P p δ` depends on `δ` only through
  `δ % p ^ J` for every `J` with `1 ≤ J` and `P.gcdWQ.factorization p ≤ J`.  The local
  bounds and the assembly over the primes of `c` are done in blueprint steps 7--11.
* the `j_p = 0` local shape: if `p` is prime and does not divide `P.gcdWQ`, then any two
  classes below `p` that both fail `pAdm P p` are equal, so for any `Finset` `A` that agrees
  with `pAdm` on `range p` the complement `(range p) \ A` has at most one element.  This
  discharges the cardinality hypothesis of `norm_sum_range_compl_le`; the factor-1 local
  bound then applies to the p-local admissible set once that set is identified with a
  `Finset`.  That identification and the containment hypothesis `B ⊆ Finset.range p` are
  supplied by the next bullet; the assembly over the primes of `c` is done in blueprint step 11.
* the `j_p = 0` local bound for the actual admissible set: with `pAdmSet P p` the `Finset`
  of classes below `p` satisfying `pAdm P p`, and `p` prime not dividing `P.gcdWQ`, the sum
  `∑ y ∈ pAdmSet P p, phase (m * y / p)` is bounded by `gcd m p` with factor 1, and for
  every `k` with `1 ≤ k` the sum over the lifts of `pAdmSet P p` to modulus `p ^ k` is
  bounded by `gcd n (p ^ k)`.  The identification of that lift with the classes below
  `p ^ k` satisfying `pAdm P p` is `sum_pAdmSetJ_lift_eq` at `j = 1`, which gives
  `norm_sum_pAdmSet_k_le`; the assembly over the primes of `c` is done in blueprint step 11.
* the `p = 2` local bound: if `4` does not divide `D`, then for every exponent `J` the
  exponential sum over the solutions of `z ^ 2 ≡ D` modulo `2 ^ J` is at most
  `2 * gcd m (2 ^ J)`.  This is the counterpart of the odd-prime bound, which carries
  `p ≠ 2`.  The hypothesis is stated as `¬ 4 ∣ D` because the `p = 2` substitution
  `z = u * δ + γ₁` of `two_completing_square` would produce `D = γ₁ ^ 2 + u ^ 2`, which
  is `1` or `2` modulo `4` when `u` is odd; whether the bound also holds without the
  hypothesis was not established.  The identification of the `p = 2` admissible set with
  this solution set and the frequency transport by the unit `u` are `pAdm_iff_mem_sqSolTwo`
  and `sum_pAdmSetJ_two_eq`; the odd-prime case is `pAdm_iff_mem_sqSolCond`/`norm_sum_pAdmSetJ_eq`.
* the `j_p ≥ 1` local bound at odd primes: with `p` an odd prime,
  `j = P.gcdWQ.factorization p` at least `1`, and `pAdmSetJ P p j` the `Finset` of classes
  below `p ^ j` satisfying `pAdm P p`, the substitution `z = 2 * u * δ + γ` modulo `p ^ j`
  gives `pAdm P p δ ↔ oddSub P p j δ ∈ sqSolCond p j (discOdd P) P.γ` with no bound on
  `δ`, so the sum `∑ δ ∈ pAdmSetJ P p j, phase (m * δ / p ^ j)` is bounded by
  `2 * gcd m (p ^ j)`, and for every `k` with `j ≤ k` the double sum over the lifts of
  `pAdmSetJ P p j` to modulus `p ^ k` is bounded by `2 * gcd m (p ^ k)`.  The identification
  of that double sum with the classes below `p ^ k` satisfying `pAdm P p` is `sum_pAdmSetJ_lift_eq`,
  giving `norm_sum_pAdmSetJ_k_le`; the `p = 2` branch is the next bullet.
* the `p = 2` branch of the `j_p ≥ 1` local bound: with `j = P.gcdWQ.factorization 2` at
  least `1` and `pAdmSetJ P 2 j` the `Finset` of classes below `2 ^ j` satisfying `pAdm P 2`,
  the substitution `twoSub P j δ = (twoMul P j * δ + P.γ / 2) % 2 ^ j` gives
  `pAdm P 2 δ ↔ 2 ∣ P.γ ∧ twoSub P j δ ∈ sqSol 2 j (discTwo P)` with no bound
  on `δ`, the admissible set is empty when `2` does not divide `P.γ`, and otherwise its image
  under `twoSub` is exactly `sqSol 2 j (discTwo P)`; `4` does not divide `discTwo P`, so the sum
  `∑ δ ∈ pAdmSetJ P 2 j, phase (m * δ / 2 ^ j)` is bounded by `2 * gcd m (2 ^ j)`, and for
  every `k` with `j ≤ k` the double sum over the lifts of `pAdmSetJ P 2 j` to modulus
  `2 ^ k` is bounded by `2 * gcd m (2 ^ k)`.  The identification of that double sum with the
  classes below `2 ^ k` satisfying `pAdm P 2` is `sum_pAdmSetJ_lift_eq`, which gives
  `norm_sum_pAdmSetJ_two_k_le`; the assembly over the primes of `c` is done in blueprint step 11.
* the identification of the lifted sums: for every `p` with `0 < p`, `1 ≤ j`,
  `P.gcdWQ.factorization p ≤ j` and `j ≤ k`, the map `x ↦ x.1 + p ^ j * x.2` is injective on
  `pAdmSetJ P p j ×ˢ range (p ^ (k - j))` and its image is `pAdmSetJ P p k`, so the double sum
  over the lifts of `pAdmSetJ P p j` to modulus `p ^ k` is the single sum over `pAdmSetJ P p k`.
  Together with `norm_sum_pAdmSet_lift_le`, `norm_sum_pAdmSetJ_lift_le` and
  `norm_sum_pAdmSetJ_two_lift_le` this gives, for prime `p`, the bounds at modulus `p ^ k` for
  the actual p-local admissible set, with factor 2 when `P.gcdWQ.factorization p ≥ 1` and
  factor 1 when it is `0`.  The assembly over the primes of `c` is done in blueprint step 11.
-/

/-! ## Blueprint step 1: divisibility facts for the localisation -/

/-- The cusp width divides the Kloosterman modulus. -/
theorem w_dvd_modulusC (P : CuspParameters) : P.w ∣ P.modulusC := by
  apply dvd_trans _ P.modulusTwo_dvd_modulusC
  rw [P.modulusTwo_eq_reducedGamma_mul_w]
  exact ⟨P.reducedGamma, by ring⟩

/-- The common factor of the cusp width and `q / w` divides the Kloosterman modulus. -/
theorem gcdWQ_dvd_modulusC (P : CuspParameters) : P.gcdWQ ∣ P.modulusC :=
  (Nat.gcd_dvd_left P.w P.qOverW).trans (w_dvd_modulusC P)

/-! ## The two completing-the-square identities -/

/-- The odd-prime substitution identity, as an identity over the integers. -/
theorem odd_completing_square (u g d : ℤ) :
    4 * u * (u * d ^ 2 + g * d - u) = (2 * u * d + g) ^ 2 - (g ^ 2 + 4 * u ^ 2) := by
  ring

/-- The `p = 2` substitution identity, as an identity over the integers. -/
theorem two_completing_square (u g d γ₁ : ℤ) (hg : g = 2 * γ₁) :
    (u * d + γ₁) ^ 2 - (γ₁ ^ 2 + u ^ 2) = u * (u * d ^ 2 + g * d - u) := by
  subst hg
  ring

/-! ## Geometric sum over a coset -/

/-- One term of the coset sum factors into a fixed phase times a power. -/
theorem phase_coset_term {N m a r : ℕ} (t : ℕ) :
    phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ))
      = phase ((a : ℝ) * (r : ℝ) / (N : ℝ)) * (phase ((a : ℝ) * (m : ℝ) / (N : ℝ))) ^ t := by
  have hsplit : ((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ)
      = (a : ℝ) * (r : ℝ) / (N : ℝ) + (t : ℝ) * ((a : ℝ) * (m : ℝ) / (N : ℝ)) := by
    ring
  rw [hsplit, phase_add, phase_mul_nat]

/-- If the frequency is divisible by the coset index, the coset sum is the full
multiplicity times one phase. -/
theorem sum_phase_coset_of_dvd {N m n a r : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : m * n = N)
    (hdvd : n ∣ a) :
    (∑ t ∈ Finset.range n, phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ)))
      = (n : ℂ) * phase ((a : ℝ) * (r : ℝ) / (N : ℝ)) := by
  have hterm : ∀ t ∈ Finset.range n,
      phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ))
        = phase ((a : ℝ) * (r : ℝ) / (N : ℝ))
            * (phase ((a : ℝ) * (m : ℝ) / (N : ℝ))) ^ t :=
    fun t _ => phase_coset_term t
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  obtain ⟨k, hk⟩ := hdvd
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hcalc : (a : ℝ) * (m : ℝ) / (N : ℝ) = (k : ℝ) := by
    have h1 : (a : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have h2 : (N : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast hN.symm
    rw [h1, h2]
    field_simp [hm0, hn0]
  have hz : phase ((a : ℝ) * (m : ℝ) / (N : ℝ)) = 1 := by
    rw [hcalc, phase_nat]
  rw [hz]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

/-! ## When a phase is one, and the vanishing direction of the coset sum -/

/-- The additive character `phase` equals one exactly at the integers. -/
theorem phase_eq_one_iff (x : ℝ) : phase x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    have hre : (phase x).re = 1 := by rw [h, Complex.one_re]
    have hcos : Real.cos (2 * Real.pi * x) = 1 := by
      unfold phase at hre
      rwa [Complex.exp_ofReal_mul_I_re] at hre
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * Real.pi * x)).mp hcos
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hk' : (2 * Real.pi : ℝ) * (k : ℝ) = (2 * Real.pi : ℝ) * x := by
      rw [mul_comm (2 * Real.pi : ℝ) (k : ℝ), hk]
    exact (mul_left_cancel₀ hpi hk').symm
  · rintro ⟨k, rfl⟩
    exact phase_int k

/-- For `N = m * n` with `m, n` positive, the coset phase ratio is one exactly
when the coset index `n` divides the frequency `a`. -/
theorem phase_mul_div_eq_one_iff {N m n a : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : m * n = N) :
    phase ((a : ℝ) * (m : ℝ) / (N : ℝ)) = 1 ↔ n ∣ a := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hNcast : (N : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast hN.symm
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (phase_eq_one_iff ((a : ℝ) * (m : ℝ) / (N : ℝ))).mp h
    have hN0 : (N : ℝ) ≠ 0 := by
      rw [hNcast]
      exact mul_ne_zero hm0 hn0
    have hmul : (a : ℝ) * (m : ℝ) = (k : ℝ) * (N : ℝ) := by
      have h1 : ((a : ℝ) * (m : ℝ) / (N : ℝ)) * (N : ℝ) = (k : ℝ) * (N : ℝ) :=
        congrArg (fun t : ℝ => t * (N : ℝ)) hk
      rwa [div_mul_cancel₀ _ hN0] at h1
    have hk2 : (a : ℝ) * (m : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) * (m : ℝ) := by
      rw [hmul, hNcast]
      push_cast
      ring
    have hk3 : (a : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) := mul_right_cancel₀ hm0 hk2
    have hk4 : (a : ℤ) = k * (n : ℤ) := by
      have hcast : ((a : ℤ) : ℝ) = ((k * (n : ℤ) : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
        exact hk3
      exact Int.cast_injective hcast
    exact (Int.ofNat_dvd (m := n) (n := a)).mp ⟨k, hk4.trans (mul_comm _ _)⟩
  · rintro ⟨k, hk⟩
    have hcalc : (a : ℝ) * (m : ℝ) / (N : ℝ) = (k : ℝ) := by
      have h1 : (a : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [h1, hNcast]
      field_simp [hm0, hn0]
    rw [hcalc, phase_nat]

/-- The coset phase ratio is an `n`-th root of unity. -/
theorem phase_coset_ratio_pow {N m n a : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : m * n = N) :
    (phase ((a : ℝ) * (m : ℝ) / (N : ℝ))) ^ n = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hNcast : (N : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast hN.symm
  have harg : (n : ℝ) * ((a : ℝ) * (m : ℝ) / (N : ℝ)) = (a : ℝ) := by
    rw [hNcast]
    field_simp [hm0, hn0]
  rw [← phase_mul_nat, harg, phase_nat]

/-- If the frequency is not divisible by the coset index, the coset sum vanishes. -/
theorem sum_phase_coset_of_not_dvd {N m n a r : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : m * n = N)
    (hndvd : ¬ n ∣ a) :
    (∑ t ∈ Finset.range n, phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ))) = 0 := by
  have hterm : ∀ t ∈ Finset.range n,
      phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ))
        = phase ((a : ℝ) * (r : ℝ) / (N : ℝ))
            * (phase ((a : ℝ) * (m : ℝ) / (N : ℝ))) ^ t :=
    fun t _ => phase_coset_term t
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hz1 : phase ((a : ℝ) * (m : ℝ) / (N : ℝ)) ≠ 1 := by
    intro hz
    exact hndvd ((phase_mul_div_eq_one_iff hm hn hN).mp hz)
  rw [geom_sum_eq hz1 n, phase_coset_ratio_pow hm hn hN, sub_self, zero_div, mul_zero]

/-- Coset orthogonality: the sum over a coset of index `n` is `n` times a single
phase when `n` divides the frequency, and vanishes otherwise. -/
theorem sum_phase_coset {N m n a r : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : m * n = N) :
    (∑ t ∈ Finset.range n, phase (((a : ℝ) * ((r : ℝ) + (m : ℝ) * (t : ℝ))) / (N : ℝ)))
      = if n ∣ a then (n : ℂ) * phase ((a : ℝ) * (r : ℝ) / (N : ℝ)) else 0 := by
  by_cases hdvd : n ∣ a
  · simp only [hdvd, ↓reduceIte]
    exact sum_phase_coset_of_dvd hm hn hN hdvd
  · simp only [hdvd, ↓reduceIte]
    exact sum_phase_coset_of_not_dvd hm hn hN hdvd

/-! ## Reduction of the zero-frequency kernel to the bare exponential sum -/

/-- At frequency `m = 0` the selector drops out and the summand is `e(n * delta / c)`. -/
theorem summand_zero (P : CuspParameters) (A : AlphaSelector P) (n δ : ℕ) :
    summand P A 0 n δ = phase ((n : ℝ) * (δ : ℝ) / (P.modulusC : ℝ)) := by
  simp [summand]

/-- The zero-frequency kernel is the prefactor times the bare exponential sum over
the admissible delta classes. -/
theorem cuspKloostermanSum_zero (P : CuspParameters) (A : AlphaSelector P) (n : ℕ) :
    cuspKloostermanSum P A 0 n
      = prefactor P 0 n
          * ∑ δ ∈ P.deltaSet, phase ((n : ℝ) * (δ : ℝ) / (P.modulusC : ℝ)) := by
  unfold cuspKloostermanSum
  congr 1
  exact Finset.sum_congr rfl (fun δ _ => summand_zero P A n δ)

/-- The prefactor has norm one, so the norm of the zero-frequency kernel is the norm
of the bare exponential sum. -/
theorem norm_cuspKloostermanSum_zero (P : CuspParameters) (A : AlphaSelector P) (n : ℕ) :
    ‖cuspKloostermanSum P A 0 n‖
      = ‖∑ δ ∈ P.deltaSet, phase ((n : ℝ) * (δ : ℝ) / (P.modulusC : ℝ))‖ := by
  rw [cuspKloostermanSum_zero, norm_mul, prefactor_norm, one_mul]

/-! ## The additive character on `ZMod c` -/

/-- The additive character `delta ↦ e(n * delta / c)` on `ZMod c`, read on the
canonical representative. -/
noncomputable def addChar (c : ℕ) (n : ℕ) (δ : ZMod c) : ℂ :=
  phase ((n : ℝ) * (δ.val : ℝ) / (c : ℝ))

/-- Every value of the character has norm one. -/
theorem norm_addChar (c n : ℕ) (δ : ZMod c) : ‖addChar c n δ‖ = 1 :=
  norm_phase _

/-- Subtracting an integer does not change the phase. -/
theorem phase_sub_int (x : ℝ) (k : ℤ) : phase (x - (k : ℝ)) = phase x := by
  have h : x - (k : ℝ) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, phase_add, phase_int, mul_one]

/-- On a natural representative below `c` the character is exactly `e(n * delta / c)`. -/
theorem addChar_natCast_of_lt {c δ : ℕ} (hδ : δ < c) (n : ℕ) :
    addChar c n (δ : ZMod c) = phase ((n : ℝ) * (δ : ℝ) / (c : ℝ)) := by
  unfold addChar
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hδ]

/-- Reindexing a sum over `Finset.range c` as a sum over `ZMod c`. -/
theorem sum_range_addChar {c : ℕ} [NeZero c] (f : ZMod c → ℂ) :
    (∑ δ ∈ Finset.range c, f (δ : ZMod c)) = ∑ δ : ZMod c, f δ := by
  refine Finset.sum_bij (fun δ _ => (δ : ZMod c)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    have h₁ : (a₁ : ZMod c).val = a₁ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₁)]
    have h₂ : (a₂ : ZMod c).val = a₂ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₂)]
    have hv : (a₁ : ZMod c).val = (a₂ : ZMod c).val := congrArg ZMod.val h
    omega
  · intro b _
    refine ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ?_⟩
    exact ZMod.natCast_zmod_val b
  · intro _ _
    rfl

/-- The zero-frequency sum over `Finset.range c` with a decidable predicate is the sum
over `ZMod c` of the indicator-weighted character. -/
theorem sum_range_phase_eq_sum_zmod {c n : ℕ} [NeZero c] (p : ℕ → Prop)
    [DecidablePred p] :
    (∑ δ ∈ Finset.range c, if p δ then phase ((n : ℝ) * (δ : ℝ) / (c : ℝ)) else 0)
      = ∑ δ : ZMod c, if p δ.val then addChar c n δ else 0 := by
  rw [← sum_range_addChar (fun δ : ZMod c => if p δ.val then addChar c n δ else 0)]
  refine Finset.sum_congr rfl ?_
  intro δ hδ
  have hlt : δ < c := Finset.mem_range.mp hδ
  have hval : (δ : ZMod c).val = δ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval, addChar_natCast_of_lt hlt n]

/-- The Kloosterman modulus is nonzero, as a typeclass instance for `ZMod`.
Kept `local` so that it cannot leak into downstream `NeZero` synthesis. -/
local instance instNeZeroModulusC (P : CuspParameters) : NeZero P.modulusC :=
  ⟨Nat.ne_of_gt P.modulusC_pos⟩

open scoped Classical in
/-- The bare zero-frequency sum over the admissible delta classes, written as a sum
over `ZMod P.modulusC`. -/
theorem sum_deltaSet_eq_sum_zmod (P : CuspParameters) (n : ℕ) :
    (∑ δ ∈ P.deltaSet, phase ((n : ℝ) * (δ : ℝ) / (P.modulusC : ℝ)))
      = ∑ δ : ZMod P.modulusC,
          if P.deltaAdmissible δ.val then addChar P.modulusC n δ else 0 := by
  rw [CuspParameters.deltaSet, Finset.sum_filter]
  exact sum_range_phase_eq_sum_zmod (fun δ => P.deltaAdmissible δ)

/-! ## Factorisation of the character across coprime moduli -/

/-- Subtracting a natural number does not change the phase. -/
theorem phase_sub_nat (x : ℝ) (k : ℕ) : phase (x - (k : ℝ)) = phase x := by
  have h : x - (k : ℝ) = x - ((k : ℤ) : ℝ) := by push_cast; ring
  rw [h, phase_sub_int]

/-- Multiplying the frequency by `m` is the same as multiplying the argument by `m`
inside `ZMod c`. -/
theorem addChar_mul_natCast {c : ℕ} [NeZero c] (m n : ℕ) (δ : ZMod c) :
    addChar c (m * n) δ = addChar c n ((m : ZMod c) * δ) := by
  unfold addChar
  have hval : ((m : ZMod c) * δ).val = (m * δ.val) % c := by
    have h : (m : ZMod c) * δ = ((m * δ.val : ℕ) : ZMod c) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast]
  rw [hval]
  have hmod : ((m * δ.val) % c : ℕ) + c * ((m * δ.val) / c) = m * δ.val :=
    Nat.mod_add_div (m * δ.val) c
  have hmodR : (((m * δ.val) % c : ℕ) : ℝ) + (c : ℝ) * (((m * δ.val) / c : ℕ) : ℝ)
      = (m : ℝ) * (δ.val : ℝ) := by exact_mod_cast hmod
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hrhs : (n : ℝ) * (((m * δ.val) % c : ℕ) : ℝ) / (c : ℝ)
      = (m : ℝ) * (n : ℝ) * (δ.val : ℝ) / (c : ℝ)
          - (((n * ((m * δ.val) / c) : ℕ)) : ℝ) := by
    have hn : (n : ℝ) * (((m * δ.val) % c : ℕ) : ℝ)
        + (c : ℝ) * ((n : ℝ) * (((m * δ.val) / c : ℕ) : ℝ))
        = (n : ℝ) * (m : ℝ) * (δ.val : ℝ) := by
      calc (n : ℝ) * (((m * δ.val) % c : ℕ) : ℝ)
            + (c : ℝ) * ((n : ℝ) * (((m * δ.val) / c : ℕ) : ℝ))
          = (n : ℝ) * ((((m * δ.val) % c : ℕ) : ℝ)
              + (c : ℝ) * (((m * δ.val) / c : ℕ) : ℝ)) := by ring
        _ = (n : ℝ) * ((m : ℝ) * (δ.val : ℝ)) := by rw [hmodR]
        _ = (n : ℝ) * (m : ℝ) * (δ.val : ℝ) := by ring
    have hcast : (((n * ((m * δ.val) / c) : ℕ)) : ℝ)
        = (n : ℝ) * (((m * δ.val) / c : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hc]
    linarith [hn]
  rw [hrhs, phase_sub_nat]
  congr 1
  push_cast
  ring

/-- Multiplying by a number coprime to `b` does not change the gcd with `b`. -/
theorem gcd_mul_of_coprime_right {a b k : ℕ} (h : k.Coprime b) :
    (a * k).gcd b = a.gcd b := by
  apply Nat.dvd_antisymm
  · have hd1 : (a * k).gcd b ∣ a * k := Nat.gcd_dvd_left _ _
    have hd2 : (a * k).gcd b ∣ b := Nat.gcd_dvd_right _ _
    have hcop : ((a * k).gcd b).Coprime k := Nat.Coprime.of_dvd_left hd2 h.symm
    have hd3 : (a * k).gcd b ∣ a := hcop.dvd_of_dvd_mul_right hd1
    exact Nat.dvd_gcd hd3 hd2
  · exact Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) k) (Nat.gcd_dvd_right a b)

/-- The character on `ZMod (c₁ * c₂)` factors as a product of characters on the two
coprime factors, with modified frequencies that preserve the gcd with each factor. -/
theorem exists_addChar_factor {c₁ c₂ n : ℕ} [NeZero c₁] [NeZero c₂]
    (hcop : c₁.Coprime c₂) :
    ∃ (m₁ m₂ : ℕ),
      (∀ δ : ZMod (c₁ * c₂),
        addChar (c₁ * c₂) n δ
          = addChar c₁ m₁ (δ.val : ZMod c₁) * addChar c₂ m₂ (δ.val : ZMod c₂)) ∧
      m₁.gcd c₁ = n.gcd c₁ ∧ m₂.gcd c₂ = n.gcd c₂ := by
  let v₁ : (ZMod c₁)ˣ := ZMod.unitOfCoprime c₂ hcop.symm
  let v₂ : (ZMod c₂)ˣ := ZMod.unitOfCoprime c₁ hcop
  let t₂ : ℕ := (((v₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)).val
  let t₁ : ℕ := (((v₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)).val
  have hv₁ : (v₁ : ZMod c₁) = (c₂ : ZMod c₁) := ZMod.coe_unitOfCoprime c₂ hcop.symm
  have hv₂ : (v₂ : ZMod c₂) = (c₁ : ZMod c₂) := ZMod.coe_unitOfCoprime c₁ hcop
  have ht₂ : (t₂ : ZMod c₁) * (c₂ : ZMod c₁) = 1 := by
    have h1 : (t₂ : ZMod c₁) = ((v₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) :=
      ZMod.natCast_zmod_val (((v₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁))
    rw [h1]
    have h2 := Units.mul_inv v₁
    rw [hv₁] at h2
    rw [mul_comm]
    exact h2
  have ht₁ : (t₁ : ZMod c₂) * (c₁ : ZMod c₂) = 1 := by
    have h1 : (t₁ : ZMod c₂) = ((v₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) :=
      ZMod.natCast_zmod_val (((v₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂))
    rw [h1]
    have h2 := Units.mul_inv v₂
    rw [hv₂] at h2
    rw [mul_comm]
    exact h2
  refine ⟨n * t₂, n * t₁, ?_, ?_, ?_⟩
  · intro δ
    let a₁ : ZMod c₁ := (t₂ : ZMod c₁) * (δ.val : ZMod c₁)
    let a₂ : ZMod c₂ := (t₁ : ZMod c₂) * (δ.val : ZMod c₂)
    let X : ℕ := a₁.val * c₂ + a₂.val * c₁
    have hX1 : (X : ZMod c₁) = (δ.val : ZMod c₁) := by
      have hcast : (X : ZMod c₁)
          = (a₁.val : ZMod c₁) * (c₂ : ZMod c₁) + (a₂.val : ZMod c₁) * (c₁ : ZMod c₁) := by
        simp [X, Nat.cast_add, Nat.cast_mul]
      rw [hcast, ZMod.natCast_zmod_val a₁, ZMod.natCast_self c₁]
      simp only [mul_zero, add_zero]
      calc a₁ * (c₂ : ZMod c₁)
          = (δ.val : ZMod c₁) * ((t₂ : ZMod c₁) * (c₂ : ZMod c₁)) := by
            dsimp only [a₁]; ring
        _ = (δ.val : ZMod c₁) := by rw [ht₂, mul_one]
    have hX2 : (X : ZMod c₂) = (δ.val : ZMod c₂) := by
      have hcast : (X : ZMod c₂)
          = (a₁.val : ZMod c₂) * (c₂ : ZMod c₂) + (a₂.val : ZMod c₂) * (c₁ : ZMod c₂) := by
        simp [X, Nat.cast_add, Nat.cast_mul]
      rw [hcast, ZMod.natCast_zmod_val a₂, ZMod.natCast_self c₂]
      simp only [mul_zero, zero_add]
      calc a₂ * (c₁ : ZMod c₂)
          = (δ.val : ZMod c₂) * ((t₁ : ZMod c₂) * (c₁ : ZMod c₂)) := by
            dsimp only [a₂]; ring
        _ = (δ.val : ZMod c₂) := by rw [ht₁, mul_one]
    have hmod1 : Nat.ModEq c₁ X δ.val :=
      (ZMod.natCast_eq_natCast_iff X δ.val c₁).mp hX1
    have hmod2 : Nat.ModEq c₂ X δ.val :=
      (ZMod.natCast_eq_natCast_iff X δ.val c₂).mp hX2
    have hdvd1 : (c₁ : ℤ) ∣ (δ.val : ℤ) - (X : ℤ) := Nat.modEq_iff_dvd.mp hmod1
    have hdvd2 : (c₂ : ℤ) ∣ (δ.val : ℤ) - (X : ℤ) := Nat.modEq_iff_dvd.mp hmod2
    have hdvd : (c₁ * c₂ : ℤ) ∣ (δ.val : ℤ) - (X : ℤ) := by
      have h1 : c₁ ∣ ((δ.val : ℤ) - (X : ℤ)).natAbs := Int.natCast_dvd.mp hdvd1
      have h2 : c₂ ∣ ((δ.val : ℤ) - (X : ℤ)).natAbs := Int.natCast_dvd.mp hdvd2
      have h3 : c₁ * c₂ ∣ ((δ.val : ℤ) - (X : ℤ)).natAbs :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
      exact Int.natCast_dvd.mpr h3
    obtain ⟨k, hk⟩ := hdvd
    have hc1 : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
    have hc2 : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
    have hkR : (δ.val : ℝ) = (X : ℝ) + (c₁ : ℝ) * (c₂ : ℝ) * (k : ℝ) := by
      have hk' : (δ.val : ℝ) - (X : ℝ) = (c₁ : ℝ) * (c₂ : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      linarith
    have hXR : (X : ℝ) = (a₁.val : ℝ) * (c₂ : ℝ) + (a₂.val : ℝ) * (c₁ : ℝ) := by
      simp [X, Nat.cast_add, Nat.cast_mul]
    have harg : (n : ℝ) * (δ.val : ℝ) / ((c₁ * c₂ : ℕ) : ℝ)
        = (n : ℝ) * (a₁.val : ℝ) / (c₁ : ℝ) + (n : ℝ) * (a₂.val : ℝ) / (c₂ : ℝ)
            + (n : ℝ) * (k : ℝ) := by
      have hden : ((c₁ * c₂ : ℕ) : ℝ) = (c₁ : ℝ) * (c₂ : ℝ) := by push_cast; ring
      rw [hden, hkR, hXR]
      field_simp [hc1, hc2]
    have hcore : addChar (c₁ * c₂) n δ = addChar c₁ n a₁ * addChar c₂ n a₂ := by
      unfold addChar
      rw [harg, phase_add, phase_add]
      have hk1 : phase ((n : ℝ) * (k : ℝ)) = 1 := by
        have h : (n : ℝ) * (k : ℝ) = (((n : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
        rw [h, phase_int]
      rw [hk1, mul_one]
    rw [hcore]
    have ha₁ : addChar c₁ n a₁ = addChar c₁ (n * t₂) (δ.val : ZMod c₁) := by
      have h := addChar_mul_natCast t₂ n (δ.val : ZMod c₁)
      rw [Nat.mul_comm] at h
      exact h.symm
    have ha₂ : addChar c₂ n a₂ = addChar c₂ (n * t₁) (δ.val : ZMod c₂) := by
      have h := addChar_mul_natCast t₁ n (δ.val : ZMod c₂)
      rw [Nat.mul_comm] at h
      exact h.symm
    rw [ha₁, ha₂]
  · have hcop₂ : t₂.Coprime c₁ := by
      have hu : IsUnit (t₂ : ZMod c₁) := IsUnit.of_mul_eq_one (c₂ : ZMod c₁) ht₂
      exact (ZMod.isUnit_iff_coprime t₂ c₁).mp hu
    exact gcd_mul_of_coprime_right hcop₂
  · have hcop₁ : t₁.Coprime c₂ := by
      have hu : IsUnit (t₁ : ZMod c₂) := IsUnit.of_mul_eq_one (c₁ : ZMod c₂) ht₁
      exact (ZMod.isUnit_iff_coprime t₁ c₂).mp hu
    exact gcd_mul_of_coprime_right hcop₁

/-! ## Square roots of a unit modulo an odd prime power -/

/-- Over an odd prime power, any two square roots of a unit are equal up to sign.
This is the arithmetic core of the odd-prime branch of the local structure lemma. -/
theorem sq_eq_eq_or_eq_neg {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n)
    [NeZero (p ^ n)] {D : ZMod (p ^ n)} (hD : IsUnit D) {w₁ w₂ : ZMod (p ^ n)}
    (h₁ : w₁ ^ 2 = D) (h₂ : w₂ ^ 2 = D) : w₂ = w₁ ∨ w₂ = -w₁ := by
  have hu₁ : IsUnit w₁ :=
    (isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp (by rw [h₁]; exact hD)
  have hu₂ : IsUnit w₂ :=
    (isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp (by rw [h₂]; exact hD)
  have hu₁' : IsUnit (w₁.val : ZMod (p ^ n)) := by rw [ZMod.natCast_zmod_val]; exact hu₁
  have hu₂' : IsUnit (w₂.val : ZMod (p ^ n)) := by rw [ZMod.natCast_zmod_val]; exact hu₂
  have hcop₁ : w₁.val.Coprime (p ^ n) := (ZMod.isUnit_iff_coprime w₁.val (p ^ n)).mp hu₁'
  have hcop₂ : w₂.val.Coprime (p ^ n) := (ZMod.isUnit_iff_coprime w₂.val (p ^ n)).mp hu₂'
  have hp : p ∣ p ^ n := dvd_pow_self p (by omega)
  have hpw₁ : ¬ p ∣ w₁.val := by
    intro hd
    have hg : p ∣ w₁.val.gcd (p ^ n) := Nat.dvd_gcd hd hp
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop₁] at hg
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hg)
  have hpw₂ : ¬ p ∣ w₂.val := by
    intro hd
    have hg : p ∣ w₂.val.gcd (p ^ n) := Nat.dvd_gcd hd hp
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop₂] at hg
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hg)
  set a := (w₂ - w₁).val
  set b := (w₂ + w₁).val
  have hprod : (w₂ - w₁) * (w₂ + w₁) = 0 := by
    calc (w₂ - w₁) * (w₂ + w₁) = w₂ ^ 2 - w₁ ^ 2 := by ring
      _ = D - D := by rw [h₂, h₁]
      _ = 0 := sub_self D
  have hab : p ^ n ∣ a * b := by
    apply Nat.dvd_of_mod_eq_zero
    have hv : a * b % p ^ n = ((w₂ - w₁) * (w₂ + w₁)).val := (ZMod.val_mul _ _).symm
    rw [hv, hprod, ZMod.val_zero]
  have hnotboth : ¬ (p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha, hb⟩
    have hπ : ∀ w : ZMod (p ^ n), ZMod.castHom hp (ZMod p) w = (w.val : ZMod p) := by
      intro w
      have hw : w = (w.val : ZMod (p ^ n)) := (ZMod.natCast_zmod_val w).symm
      conv_lhs => rw [hw]
      exact map_natCast (ZMod.castHom hp (ZMod p)) w.val
    have ha0 : ZMod.castHom hp (ZMod p) (w₂ - w₁) = 0 := by
      rw [hπ]
      exact (ZMod.natCast_eq_zero_iff a p).mpr ha
    have hb0 : ZMod.castHom hp (ZMod p) (w₂ + w₁) = 0 := by
      rw [hπ]
      exact (ZMod.natCast_eq_zero_iff b p).mpr hb
    rw [map_sub] at ha0
    rw [map_add] at hb0
    have e₁ : ZMod.castHom hp (ZMod p) w₂ = ZMod.castHom hp (ZMod p) w₁ :=
      sub_eq_zero.mp ha0
    have e₂ : ZMod.castHom hp (ZMod p) w₂ = -ZMod.castHom hp (ZMod p) w₁ :=
      eq_neg_of_add_eq_zero_left hb0
    have e₃ : ZMod.castHom hp (ZMod p) w₁ = -ZMod.castHom hp (ZMod p) w₁ :=
      e₁.symm.trans e₂
    have htwo : (2 : ZMod p) * ZMod.castHom hp (ZMod p) w₁ = 0 := by
      have hfour : ZMod.castHom hp (ZMod p) w₁ + ZMod.castHom hp (ZMod p) w₁ = 0 := by
        calc ZMod.castHom hp (ZMod p) w₁ + ZMod.castHom hp (ZMod p) w₁
            = -ZMod.castHom hp (ZMod p) w₁ + ZMod.castHom hp (ZMod p) w₁ := by
              nth_rw 1 [e₃]
          _ = 0 := by ring
      calc (2 : ZMod p) * ZMod.castHom hp (ZMod p) w₁
          = ZMod.castHom hp (ZMod p) w₁ + ZMod.castHom hp (ZMod p) w₁ := by ring
        _ = 0 := hfour
    rcases mul_eq_zero.mp htwo with h2 | hz
    · have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (by omega)
    · have hz' : (w₁.val : ZMod p) = 0 := by rw [← hπ]; exact hz
      exact hpw₁ ((ZMod.natCast_eq_zero_iff w₁.val p).mp hz')
  by_cases ha : p ∣ a
  · have hb : ¬ p ∣ b := fun h => hnotboth ⟨ha, h⟩
    have hbcop : b.Coprime (p ^ n) :=
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime) (n := b)).mpr hb).symm.pow_right n
    have hdvd : p ^ n ∣ a :=
      hbcop.symm.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hab)
    have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (w₂ - w₁))
    have hsub : w₂ - w₁ = 0 := by
      have hv : (w₂ - w₁).val = 0 := ha0
      rw [← ZMod.natCast_zmod_val (w₂ - w₁), hv]
      simp
    exact Or.inl (sub_eq_zero.mp hsub)
  · have hacop : a.Coprime (p ^ n) :=
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime) (n := a)).mpr ha).symm.pow_right n
    have hdvd : p ^ n ∣ b := hacop.symm.dvd_of_dvd_mul_left hab
    have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (w₂ + w₁))
    have hadd : w₂ + w₁ = 0 := by
      have hv : (w₂ + w₁).val = 0 := hb0
      rw [← ZMod.natCast_zmod_val (w₂ + w₁), hv]
      simp
    exact Or.inr (eq_neg_of_add_eq_zero_left hadd)

/-- Over an odd prime power, a unit has at most two square roots. -/
theorem card_sq_eq_le_two {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n)
    [NeZero (p ^ n)] {D : ZMod (p ^ n)} (hD : IsUnit D) :
    (Finset.univ.filter (fun w : ZMod (p ^ n) => w ^ 2 = D)).card ≤ 2 := by
  by_contra h
  have hlt : 2 < (Finset.univ.filter (fun w : ZMod (p ^ n) => w ^ 2 = D)).card :=
    Nat.lt_of_not_ge h
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hne₁₂, hne₁₃, hne₂₃⟩ :=
    Finset.two_lt_card_iff.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂ hw₃
  have h₁₂ := sq_eq_eq_or_eq_neg hp2 hn hD hw₁ hw₂
  have h₁₃ := sq_eq_eq_or_eq_neg hp2 hn hD hw₁ hw₃
  rcases h₁₂ with e₂ | e₂ <;> rcases h₁₃ with e₃ | e₃
  · exact hne₁₂ e₂.symm
  · exact hne₁₂ e₂.symm
  · exact hne₁₃ e₃.symm
  · exact hne₂₃ (e₂.trans e₃.symm)

/-! ## Odd-prime local bound: the direct induction route

The blueprint of 9.29.3 reduced the local estimate to a structure lemma on the solution set
of a quadratic congruence and then to a fibre analysis.  This section replaces both by a
direct strong induction on the exponent `J`, which needs neither `v_p` nor the lifting maps
that obstructed the `ZMod` formulation.  Everything here is stated on `Finset.range`.
-/

/-- The solutions of `z ^ 2 ≡ D` modulo `p ^ J`, represented inside `Finset.range (p ^ J)`. -/
def sqSol (p J D : ℕ) : Finset ℕ :=
  (Finset.range (p ^ J)).filter (fun z => (z * z) % p ^ J = D % p ^ J)

/-- If `p ^ J` divides `a * b` and `p` does not divide `b`, then `p ^ J` divides `a`. -/
theorem pow_dvd_of_dvd_mul_of_not_dvd {p J a b : ℕ} (hp : p.Prime)
    (h : p ^ J ∣ a * b) (hb : ¬ p ∣ b) : p ^ J ∣ a := by
  induction J generalizing a with
  | zero => simp
  | succ J ih =>
    have h1 : p ∣ a * b := dvd_trans (dvd_pow_self p (by omega)) h
    rcases (Nat.Prime.dvd_mul hp).mp h1 with ha | hb'
    · obtain ⟨c, hc⟩ := ha
      have h2 : p ^ J ∣ c * b := by
        rw [Nat.pow_succ'] at h
        have h3 : p * p ^ J ∣ p * (c * b) := by
          have h4 : p * (c * b) = a * b := by rw [hc]; ring
          rw [h4]; exact h
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp h3
      have h5 : p ^ J ∣ c := ih h2
      rw [Nat.pow_succ', hc]
      exact (mul_dvd_mul_iff_left hp.ne_zero).mpr h5
    · exact absurd hb' hb

/-- Reduction of `p ^ 2 * x` modulo `p ^ J` for `J ≥ 2`. -/
theorem mul_pow_mod_eq {p J : ℕ} (hp : p.Prime) (hJ : 2 ≤ J) (x : ℕ) :
    (p ^ 2 * x) % p ^ J = p ^ 2 * (x % p ^ (J - 2)) := by
  have h2J : 2 + (J - 2) = J := by omega
  have hJJ : p ^ J = p ^ 2 * p ^ (J - 2) := by rw [← pow_add, h2J]
  have hp2 : 0 < p ^ 2 := Nat.pow_pos hp.pos
  have hlt : p ^ 2 * (x % p ^ (J - 2)) < p ^ J := by
    rw [hJJ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x (Nat.pow_pos hp.pos)) hp2
  have hd : p ^ (J - 2) * (x / p ^ (J - 2)) + x % p ^ (J - 2) = x :=
    Nat.div_add_mod x (p ^ (J - 2))
  have hdecomp : p ^ 2 * x = p ^ J * (x / p ^ (J - 2)) + p ^ 2 * (x % p ^ (J - 2)) := by
    calc p ^ 2 * x
        = p ^ 2 * (p ^ (J - 2) * (x / p ^ (J - 2)) + x % p ^ (J - 2)) :=
          (congrArg (p ^ 2 * ·) hd).symm
      _ = p ^ 2 * p ^ (J - 2) * (x / p ^ (J - 2)) + p ^ 2 * (x % p ^ (J - 2)) := by ring
      _ = p ^ J * (x / p ^ (J - 2)) + p ^ 2 * (x % p ^ (J - 2)) := by rw [← hJJ]
  rw [hdecomp, Nat.add_comm (p ^ J * (x / p ^ (J - 2))) _, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]

/-- If `p ^ J` divides `a * b`, `p` does not divide both factors, `a < p ^ J`, `0 < b` and
`b < 2 * p ^ J`, then `a = 0` or `b = p ^ J`. -/
theorem eq_zero_or_eq_of_pow_dvd_mul {p J a b : ℕ} (hp : p.Prime)
    (ha : a < p ^ J) (hb0 : 0 < b) (hb : b < 2 * p ^ J) (hab : p ^ J ∣ a * b)
    (hnot : ¬ (p ∣ a ∧ p ∣ b)) : a = 0 ∨ b = p ^ J := by
  have hpJ : 0 < p ^ J := Nat.pow_pos hp.pos
  by_cases hpa : p ∣ a
  · have hnb : ¬ p ∣ b := fun h => hnot ⟨hpa, h⟩
    have hcop : b.Coprime (p ^ J) :=
      ((Nat.Prime.coprime_iff_not_dvd hp (n := b)).mpr hnb).symm.pow_right J
    have hd : p ^ J ∣ a := hcop.symm.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hab)
    exact Or.inl (Nat.eq_zero_of_dvd_of_lt hd ha)
  · have hcop : a.Coprime (p ^ J) :=
      ((Nat.Prime.coprime_iff_not_dvd hp (n := a)).mpr hpa).symm.pow_right J
    have hd : p ^ J ∣ b := hcop.symm.dvd_of_dvd_mul_left hab
    obtain ⟨k, hk⟩ := hd
    have hk2 : k < 2 := by
      have h5 : p ^ J * k < p ^ J * 2 := by rw [← hk]; omega
      exact (Nat.mul_lt_mul_left hpJ).mp h5
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · rw [hk] at hb0; simp at hb0
      · exact h
    have hk1 : k = 1 := by omega
    exact Or.inr (by rw [hk, hk1, mul_one])

/-- Over an odd prime power, if `z₁` is a solution that is not divisible by `p`, then every
solution is `z₁` or `p ^ J - z₁`. -/
theorem sq_sol_eq_or_eq_neg {p J D z₁ z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz₁ : z₁ < p ^ J) (hnd : ¬ p ∣ z₁)
    (h₁ : (z₁ * z₁) % p ^ J = D % p ^ J) (hz : z < p ^ J)
    (h : (z * z) % p ^ J = D % p ^ J) : z = z₁ ∨ z + z₁ = p ^ J := by
  have hz₁0 : 0 < z₁ := by
    rcases Nat.eq_zero_or_pos z₁ with rfl | h
    · exact absurd (dvd_zero p) hnd
    · exact h
  have hmod : Nat.ModEq (p ^ J) (z * z) (z₁ * z₁) := h.trans h₁.symm
  by_cases hle : z₁ ≤ z
  · have hab : p ^ J ∣ (z - z₁) * (z + z₁) := by
      have hdZ : ((p ^ J : ℕ) : ℤ) ∣ ((z * z : ℕ) : ℤ) - ((z₁ * z₁ : ℕ) : ℤ) :=
        Nat.modEq_iff_dvd.mp hmod.symm
      have heq : ((z - z₁ : ℕ) : ℤ) * ((z + z₁ : ℕ) : ℤ)
          = ((z * z : ℕ) : ℤ) - ((z₁ * z₁ : ℕ) : ℤ) := by
        zify [hle]; ring
      have hdZ' : ((p ^ J : ℕ) : ℤ) ∣ ((z - z₁ : ℕ) : ℤ) * ((z + z₁ : ℕ) : ℤ) := by
        rw [heq]; exact hdZ
      have hdZ'' : ((p ^ J : ℕ) : ℤ) ∣ (((z - z₁) * (z + z₁) : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; exact hdZ'
      exact Int.ofNat_dvd.mp hdZ''
    have hnot : ¬ (p ∣ (z - z₁) ∧ p ∣ (z + z₁)) := by
      rintro ⟨ha, hb⟩
      have hsub : p ∣ (z + z₁) - (z - z₁) := Nat.dvd_sub hb ha
      have heq : (z + z₁) - (z - z₁) = 2 * z₁ := by omega
      rw [heq] at hsub
      rcases (Nat.Prime.dvd_mul hp).mp hsub with h2 | hz₁'
      · have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        have hge2 : 2 ≤ p := hp.two_le
        exact hp2 (by omega)
      · exact hnd hz₁'
    rcases eq_zero_or_eq_of_pow_dvd_mul hp (by omega) (by omega) (by omega) hab hnot with
      h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr h1
  · have hab : p ^ J ∣ (z₁ - z) * (z + z₁) := by
      have hdZ : ((p ^ J : ℕ) : ℤ) ∣ ((z₁ * z₁ : ℕ) : ℤ) - ((z * z : ℕ) : ℤ) :=
        Nat.modEq_iff_dvd.mp hmod
      have heq : ((z₁ - z : ℕ) : ℤ) * ((z + z₁ : ℕ) : ℤ)
          = ((z₁ * z₁ : ℕ) : ℤ) - ((z * z : ℕ) : ℤ) := by
        have hle' : z ≤ z₁ := by omega
        zify [hle']; ring
      have hdZ' : ((p ^ J : ℕ) : ℤ) ∣ ((z₁ - z : ℕ) : ℤ) * ((z + z₁ : ℕ) : ℤ) := by
        rw [heq]; exact hdZ
      have hdZ'' : ((p ^ J : ℕ) : ℤ) ∣ (((z₁ - z) * (z + z₁) : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; exact hdZ'
      exact Int.ofNat_dvd.mp hdZ''
    have hnot : ¬ (p ∣ (z₁ - z) ∧ p ∣ (z + z₁)) := by
      rintro ⟨ha, hb⟩
      have hadd : p ∣ (z₁ - z) + (z + z₁) := dvd_add ha hb
      have heq : (z₁ - z) + (z + z₁) = 2 * z₁ := by omega
      rw [heq] at hadd
      rcases (Nat.Prime.dvd_mul hp).mp hadd with h2 | hz₁'
      · have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        have hge2 : 2 ≤ p := hp.two_le
        exact hp2 (by omega)
      · exact hnd hz₁'
    rcases eq_zero_or_eq_of_pow_dvd_mul hp (by omega) (by omega) (by omega) hab hnot with
      h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr h1

/-- Over an odd prime power, if the solution set contains an element not divisible by `p`,
then it has at most two elements. -/
theorem card_sqSol_le_two_of_not_dvd {p J D z₀ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz₀ : z₀ ∈ sqSol p J D) (hnd : ¬ p ∣ z₀) : (sqSol p J D).card ≤ 2 := by
  have hz₀lt : z₀ < p ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hz₀).1
  have hz₀sol : (z₀ * z₀) % p ^ J = D % p ^ J := (Finset.mem_filter.mp hz₀).2
  have key : ∀ z ∈ sqSol p J D, z = z₀ ∨ z = p ^ J - z₀ := by
    intro z hz
    have hzlt : z < p ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    have hzsol : (z * z) % p ^ J = D % p ^ J := (Finset.mem_filter.mp hz).2
    rcases sq_sol_eq_or_eq_neg hp hp2 hz₀lt hnd hz₀sol hzlt hzsol with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)
  by_contra h
  have hlt : 2 < (sqSol p J D).card := Nat.lt_of_not_ge h
  obtain ⟨a, b, c, ha, hb, hc, hne₁, hne₂, hne₃⟩ := Finset.two_lt_card_iff.mp hlt
  rcases key a ha with ha1 | ha2 <;> rcases key b hb with hb1 | hb2 <;> rcases key c hc with hc1 | hc2
  · exact hne₁ (ha1.trans hb1.symm)
  · exact hne₁ (ha1.trans hb1.symm)
  · exact hne₂ (ha1.trans hc1.symm)
  · exact hne₃ (hb2.trans hc2.symm)
  · exact hne₃ (hb1.trans hc1.symm)
  · exact hne₂ (ha2.trans hc2.symm)
  · exact hne₁ (ha2.trans hb2.symm)
  · exact hne₁ (ha2.trans hb2.symm)

/-- A gcd with a positive right argument is positive. -/
theorem gcd_pos_of_pos_right' {a b : ℕ} (hb : 0 < b) : 0 < a.gcd b := by
  have hd := Nat.gcd_dvd_right a b
  rcases Nat.eq_zero_or_pos (a.gcd b) with h0 | h
  · rw [h0] at hd
    have h1 : b = 0 := zero_dvd_iff.mp hd
    omega
  · exact h

/-- The elementary lower bound `1 ≤ 2 * gcd m n` in the reals. -/
theorem one_le_two_mul_gcd {m n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ 2 * ((m.gcd n : ℕ) : ℝ) := by
  have h1 : 1 ≤ m.gcd n := by
    have h2 : 0 < m.gcd n := gcd_pos_of_pos_right' hn
    omega
  have h3 : (1 : ℝ) ≤ ((m.gcd n : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- The elementary lower bound `2 ≤ 2 * gcd m n` in the reals. -/
theorem two_le_two_mul_gcd {m n : ℕ} (hn : 0 < n) : (2 : ℝ) ≤ 2 * ((m.gcd n : ℕ) : ℝ) := by
  have h1 : 1 ≤ m.gcd n := by
    have h2 : 0 < m.gcd n := gcd_pos_of_pos_right' hn
    omega
  have h3 : (1 : ℝ) ≤ ((m.gcd n : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- If every solution of `z ^ 2 ≡ D` modulo `p ^ J` is divisible by `p`, and `D = p ^ 2 * D'`,
then the sum over the solution set reindexes as a double sum over the solution set modulo
`p ^ (J - 2)` and the `p` lifts. -/
theorem sum_sqSol_of_dvd {p J : ℕ} (hp : p.Prime) (hJ : 2 ≤ J) (D D' : ℕ)
    (hD : D = p ^ 2 * D') (g : ℕ → ℂ)
    (hall : ∀ z ∈ sqSol p J D, p ∣ z) :
    (∑ z ∈ sqSol p J D, g z)
      = ∑ z'' ∈ sqSol p (J - 2) D', ∑ t ∈ Finset.range p, g (p * z'' + p ^ (J - 1) * t) := by
  have hJJ : p ^ J = p ^ 2 * p ^ (J - 2) := by
    have h1 : J = 2 + (J - 2) := by omega
    conv_lhs => rw [h1]
    rw [pow_add]
  have hJJ1 : p ^ (J - 1) = p * p ^ (J - 2) := by
    have h1 : J - 1 = 1 + (J - 2) := by omega
    conv_lhs => rw [h1]
    rw [pow_add, pow_one]
  have hJJ1' : p ^ (J - 1) = p ^ (J - 2) * p := by
    have h1 : J - 1 = (J - 2) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_add, pow_one]
  have hJJ1b : p ^ (J - 1) * p = p ^ J := by
    have h1 : J = (J - 1) + 1 := by omega
    conv_rhs => rw [h1]
    rw [pow_add, pow_one]
  symm
  have hprod : (∑ z'' ∈ sqSol p (J - 2) D', ∑ t ∈ Finset.range p, g (p * z'' + p ^ (J - 1) * t))
      = ∑ x ∈ sqSol p (J - 2) D' ×ˢ Finset.range p, g (p * x.1 + p ^ (J - 1) * x.2) :=
    (Finset.sum_product (sqSol p (J - 2) D') (Finset.range p)
      (fun x => g (p * x.1 + p ^ (J - 1) * x.2))).symm
  rw [hprod]
  refine Finset.sum_bij (fun x _ => p * x.1 + p ^ (J - 1) * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hz'', ht⟩ := Finset.mem_product.mp hx
    have hz''lt : x.1 < p ^ (J - 2) := Finset.mem_range.mp (Finset.mem_filter.mp hz'').1
    have hz''sol : (x.1 * x.1) % p ^ (J - 2) = D' % p ^ (J - 2) :=
      (Finset.mem_filter.mp hz'').2
    have htlt : x.2 < p := Finset.mem_range.mp ht
    simp only [sqSol, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hA : p * x.1 + p ≤ p ^ (J - 1) := by
        have h6 : p * (x.1 + 1) = p * x.1 + p := by ring
        rw [← h6]
        calc p * (x.1 + 1) ≤ p * p ^ (J - 2) := Nat.mul_le_mul_left p (by omega)
          _ = p ^ (J - 1) := by rw [← hJJ1]
      have hB : p ^ (J - 1) * x.2 + p ^ (J - 1) ≤ p ^ J := by
        have h6 : p ^ (J - 1) * (x.2 + 1) = p ^ (J - 1) * x.2 + p ^ (J - 1) := by ring
        rw [← h6]
        calc p ^ (J - 1) * (x.2 + 1) ≤ p ^ (J - 1) * p := Nat.mul_le_mul_left _ (by omega)
          _ = p ^ J := hJJ1b
      have hp1 : 1 ≤ p := hp.one_le
      omega
    · set w : ℕ := x.1 + p ^ (J - 2) * x.2
      have hφ : p * x.1 + p ^ (J - 1) * x.2 = p * w := by
        dsimp [w]; rw [hJJ1]; ring
      rw [hφ]
      have hsq : (p * w) * (p * w) = p ^ 2 * (w * w) := by ring
      rw [hsq, mul_pow_mod_eq hp hJ (w * w)]
      have hwmod : w % p ^ (J - 2) = x.1 := by
        dsimp [w]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz''lt]
      have hw2 : (w * w) % p ^ (J - 2) = (x.1 * x.1) % p ^ (J - 2) := by
        rw [Nat.mul_mod, hwmod]
      rw [hw2, hz''sol, ← mul_pow_mod_eq hp hJ D', hD]
  · intro x₁ hx₁ x₂ hx₂ h
    obtain ⟨hz₁, ht₁⟩ := Finset.mem_product.mp hx₁
    obtain ⟨hz₂, ht₂⟩ := Finset.mem_product.mp hx₂
    have hz₁lt : x₁.1 < p ^ (J - 2) := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
    have hz₂lt : x₂.1 < p ^ (J - 2) := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
    have ht₁lt : x₁.2 < p := Finset.mem_range.mp ht₁
    have ht₂lt : x₂.2 < p := Finset.mem_range.mp ht₂
    have h' : x₁.1 + p ^ (J - 2) * x₁.2 = x₂.1 + p ^ (J - 2) * x₂.2 := by
      have h6 : p * (x₁.1 + p ^ (J - 2) * x₁.2) = p * (x₂.1 + p ^ (J - 2) * x₂.2) := by
        calc p * (x₁.1 + p ^ (J - 2) * x₁.2)
            = p * x₁.1 + p ^ (J - 1) * x₁.2 := by rw [hJJ1]; ring
          _ = p * x₂.1 + p ^ (J - 1) * x₂.2 := h
          _ = p * (x₂.1 + p ^ (J - 2) * x₂.2) := by rw [hJJ1]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h6
    have hmod1 : (x₁.1 + p ^ (J - 2) * x₁.2) % p ^ (J - 2) = x₁.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz₁lt]
    have hmod2 : (x₂.1 + p ^ (J - 2) * x₂.2) % p ^ (J - 2) = x₂.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz₂lt]
    have hz : x₁.1 = x₂.1 := by
      have h8 : (x₁.1 + p ^ (J - 2) * x₁.2) % p ^ (J - 2)
          = (x₂.1 + p ^ (J - 2) * x₂.2) % p ^ (J - 2) :=
        congrArg (· % p ^ (J - 2)) h'
      omega
    have ht : x₁.2 = x₂.2 := by
      have h7 : p ^ (J - 2) * x₁.2 = p ^ (J - 2) * x₂.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h7
    exact Prod.ext hz ht
  · intro z hz
    have hzlt : z < p ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    have hzsol : (z * z) % p ^ J = D % p ^ J := (Finset.mem_filter.mp hz).2
    obtain ⟨z', rfl⟩ := hall z hz
    have hz'lt : z' < p ^ (J - 1) := by
      have h6 : p * z' < p * p ^ (J - 1) := by
        have h7 : p * p ^ (J - 1) = p ^ J := by rw [mul_comm, hJJ1b]
        rw [h7]; exact hzlt
      exact (Nat.mul_lt_mul_left hp.pos).mp h6
    set q : ℕ := z' % p ^ (J - 2)
    set t : ℕ := z' / p ^ (J - 2)
    have hqlt : q < p ^ (J - 2) := Nat.mod_lt z' (Nat.pow_pos hp.pos)
    have htlt : t < p := by
      by_contra h
      have hge : p ≤ t := Nat.le_of_not_lt h
      have h6 : p ^ (J - 2) * p ≤ p ^ (J - 2) * t := Nat.mul_le_mul_left _ hge
      have h7 : z' = p ^ (J - 2) * t + q := (Nat.div_add_mod z' (p ^ (J - 2))).symm
      have h9 : z' < p ^ (J - 2) * p := by rw [← hJJ1']; exact hz'lt
      rw [h7] at h9
      exact absurd (le_trans h6 (Nat.le_add_right _ q)) (Nat.not_le.mpr h9)
    refine ⟨(q, t), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr htlt⟩, ?_⟩
    · simp only [sqSol, Finset.mem_filter, Finset.mem_range]
      refine ⟨hqlt, ?_⟩
      have hz'2 : (z' * z') % p ^ (J - 2) = D' % p ^ (J - 2) := by
        have h6 : (p ^ 2 * (z' * z')) % p ^ J = (p ^ 2 * D') % p ^ J := by
          have h7 : (p * z') * (p * z') = p ^ 2 * (z' * z') := by ring
          rw [h7, hD] at hzsol
          exact hzsol
        rw [mul_pow_mod_eq hp hJ (z' * z'), mul_pow_mod_eq hp hJ D'] at h6
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h6
      have hq2 : (q * q) % p ^ (J - 2) = (z' * z') % p ^ (J - 2) := by
        dsimp [q]
        exact (Nat.mul_mod z' z' (p ^ (J - 2))).symm
      rw [hq2, hz'2]
    · dsimp only
      have h6 : p * q + p ^ (J - 1) * t = p * z' := by
        rw [hJJ1]
        calc p * q + p * p ^ (J - 2) * t = p * (q + p ^ (J - 2) * t) := by ring
          _ = p * z' := by rw [Nat.mod_add_div]
      exact h6
  · intro x _
    rfl

/-- The odd-prime local bound: for an odd prime `p` and any exponent `J`, the exponential sum
over the solutions of `z ^ 2 ≡ D` modulo `p ^ J` is bounded by `2 * gcd m (p ^ J)`. -/
theorem norm_sum_sqSol_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (J : ℕ) (D m : ℕ) :
    ‖∑ z ∈ sqSol p J D, phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (p ^ J) : ℕ) : ℝ) := by
  revert D m
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    intro D m
    by_cases hJ0 : J = 0
    · subst hJ0
      have hS : sqSol p 0 D = {0} := by
        ext z
        simp only [sqSol, Finset.mem_filter, Finset.mem_range, pow_zero, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, _⟩; omega
        · rintro rfl; refine ⟨by omega, by omega⟩
      rw [hS, Finset.sum_singleton]
      have harg : (m : ℝ) * ((0 : ℕ) : ℝ) / (((p ^ 0 : ℕ) : ℝ)) = 0 := by simp
      rw [harg, norm_phase 0]
      have hg : m.gcd (p ^ 0) = 1 := by rw [pow_zero, Nat.gcd_one_right]
      rw [hg]
      norm_num
    · by_cases hS : sqSol p J D = ∅
      · rw [hS, Finset.sum_empty, norm_zero]
        have h1 := one_le_two_mul_gcd (m := m) (n := p ^ J) (Nat.pow_pos hp.pos)
        linarith
      · obtain ⟨z₁, hz₁S⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        by_cases hnd : ∃ z ∈ sqSol p J D, ¬ p ∣ z
        · obtain ⟨z₀, hz₀S, hz₀nd⟩ := hnd
          have hcard : (sqSol p J D).card ≤ 2 := card_sqSol_le_two_of_not_dvd hp hp2 hz₀S hz₀nd
          calc ‖∑ z ∈ sqSol p J D, phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖
              ≤ ∑ z ∈ sqSol p J D, ‖phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖ :=
                norm_sum_le _ _
            _ = ∑ _z ∈ sqSol p J D, (1 : ℝ) := by
                refine Finset.sum_congr rfl (fun z _ => norm_phase _)
            _ = ((sqSol p J D).card : ℝ) := by simp
            _ ≤ 2 := by exact_mod_cast hcard
            _ ≤ 2 * ((m.gcd (p ^ J) : ℕ) : ℝ) :=
              two_le_two_mul_gcd (m := m) (n := p ^ J) (Nat.pow_pos hp.pos)
        · have hall : ∀ z ∈ sqSol p J D, p ∣ z := by
            intro z hz
            by_contra h
            exact hnd ⟨z, hz, h⟩
          by_cases hJ1 : J = 1
          · subst hJ1
            have hcard : (sqSol p 1 D).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              have halt : a < p := by
                have h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
                rwa [pow_one] at h
              have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt (hall a ha) halt
              have hblt : b < p := by
                have h := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                rwa [pow_one] at h
              have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt (hall b hb) hblt
              exact ha0.trans hb0.symm
            calc ‖∑ z ∈ sqSol p 1 D, phase ((m : ℝ) * (z : ℝ) / ((p ^ 1 : ℕ) : ℝ))‖
                ≤ ∑ z ∈ sqSol p 1 D, ‖phase ((m : ℝ) * (z : ℝ) / ((p ^ 1 : ℕ) : ℝ))‖ :=
                  norm_sum_le _ _
              _ = ∑ _z ∈ sqSol p 1 D, (1 : ℝ) := by
                  refine Finset.sum_congr rfl (fun z _ => norm_phase _)
              _ = ((sqSol p 1 D).card : ℝ) := by simp
              _ ≤ 1 := by exact_mod_cast hcard
              _ ≤ 2 * ((m.gcd (p ^ 1) : ℕ) : ℝ) :=
                one_le_two_mul_gcd (m := m) (n := p ^ 1) (Nat.pow_pos hp.pos)
          · have hJ2 : 2 ≤ J := by omega
            have hz₁lt : z₁ < p ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hz₁S).1
            have hz₁sol : (z₁ * z₁) % p ^ J = D % p ^ J := (Finset.mem_filter.mp hz₁S).2
            have hz₁div : p ∣ z₁ := hall z₁ hz₁S
            have hD2 : p ^ 2 ∣ D := by
              have hmodD : Nat.ModEq (p ^ J) (z₁ * z₁) D := hz₁sol
              have hdZ : ((p ^ J : ℕ) : ℤ) ∣ (D : ℤ) - ((z₁ * z₁ : ℕ) : ℤ) :=
                Nat.modEq_iff_dvd.mp hmodD
              have hp2z : ((p ^ 2 : ℕ) : ℤ) ∣ ((z₁ * z₁ : ℕ) : ℤ) := by
                obtain ⟨c, hc⟩ := hz₁div
                have h6 : ((z₁ * z₁ : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) * ((c : ℤ) * (c : ℤ)) := by
                  rw [hc]; push_cast; ring
                rw [h6]; exact dvd_mul_right _ _
              have hp2J : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ J : ℕ) : ℤ) :=
                Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
              have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (D : ℤ) - ((z₁ * z₁ : ℕ) : ℤ) :=
                dvd_trans hp2J hdZ
              have hd3 : ((p ^ 2 : ℕ) : ℤ) ∣ (D : ℤ) := by
                have h6 := dvd_add hd2 hp2z
                have h7 : (D : ℤ) - ((z₁ * z₁ : ℕ) : ℤ) + ((z₁ * z₁ : ℕ) : ℤ) = (D : ℤ) := by ring
                rwa [h7] at h6
              exact Int.ofNat_dvd.mp hd3
            obtain ⟨D', hD'⟩ := hD2
            have hJJ1 : p ^ (J - 1) = p * p ^ (J - 2) := by
              have h1 : J - 1 = 1 + (J - 2) := by omega
              rw [h1, pow_add, pow_one]
            have hJJ1' : p ^ (J - 1) = p ^ (J - 2) * p := by
              have h1 : J - 1 = (J - 2) + 1 := by omega
              rw [h1, pow_add, pow_one]
            have hJJ1b : p ^ (J - 1) * p = p ^ J := by
              have h1 : J = (J - 1) + 1 := by omega
              conv_rhs => rw [h1]
              rw [pow_add, pow_one]
            have hsum : (∑ z ∈ sqSol p J D, phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ)))
                = ∑ z'' ∈ sqSol p (J - 2) D', ∑ t ∈ Finset.range p,
                    phase ((m : ℝ) * ((p * z'' + p ^ (J - 1) * t : ℕ) : ℝ)
                      / ((p ^ J : ℕ) : ℝ)) :=
              sum_sqSol_of_dvd hp hJ2 D D' hD' _ hall
            rw [hsum]
            by_cases hpm : p ∣ m
            · obtain ⟨m₁, rfl⟩ := hpm
              have hinner : ∀ z'' ∈ sqSol p (J - 2) D',
                  (∑ t ∈ Finset.range p,
                    phase (((p * m₁ : ℕ) : ℝ) * ((p * z'' + p ^ (J - 1) * t : ℕ) : ℝ)
                      / ((p ^ J : ℕ) : ℝ)))
                    = (p : ℂ) * phase ((m₁ : ℝ) * (z'' : ℝ) / ((p ^ (J - 2) : ℕ) : ℝ)) := by
                intro z'' _
                have hconv : ∀ t : ℕ,
                    phase (((p * m₁ : ℕ) : ℝ) * ((p * z'' + p ^ (J - 1) * t : ℕ) : ℝ)
                        / ((p ^ J : ℕ) : ℝ))
                      = phase (((p * m₁ : ℕ) : ℝ)
                          * (((p * z'' : ℕ) : ℝ) + ((p ^ (J - 1) : ℕ) : ℝ) * (t : ℝ))
                          / ((p ^ J : ℕ) : ℝ)) := by
                  intro t
                  congr 1
                  push_cast
                  ring
                rw [Finset.sum_congr rfl (fun t _ => hconv t)]
                rw [sum_phase_coset (Nat.pow_pos hp.pos) hp.pos hJJ1b]
                simp only [Nat.dvd_mul_right, ↓reduceIte]
                congr 1
                have hp0 : ((p ^ J : ℕ) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (pow_ne_zero J hp.ne_zero)
                have hp20 : ((p ^ (J - 2) : ℕ) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (pow_ne_zero (J - 2) hp.ne_zero)
                have hJJr : ((p ^ J : ℕ) : ℝ)
                    = ((p ^ 2 : ℕ) : ℝ) * ((p ^ (J - 2) : ℕ) : ℝ) := by
                  have h6 : p ^ J = p ^ 2 * p ^ (J - 2) := by
                    have h1 : J = 2 + (J - 2) := by omega
                    conv_lhs => rw [h1]
                    rw [pow_add]
                  exact_mod_cast h6
                congr 1
                rw [div_eq_div_iff hp0 hp20, hJJr]
                push_cast
                ring
              rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
              have hnorm : ‖(p : ℂ) * ∑ z'' ∈ sqSol p (J - 2) D',
                    phase ((m₁ : ℝ) * (z'' : ℝ) / ((p ^ (J - 2) : ℕ) : ℝ))‖
                  = (p : ℝ) * ‖∑ z'' ∈ sqSol p (J - 2) D',
                    phase ((m₁ : ℝ) * (z'' : ℝ) / ((p ^ (J - 2) : ℕ) : ℝ))‖ := by
                rw [norm_mul, Complex.norm_natCast]
              rw [hnorm]
              have hih := ih (J - 2) (by omega) D' m₁
              have hg1 : p * m₁.gcd (p ^ (J - 2)) = (p * m₁).gcd (p ^ (J - 1)) := by
                rw [← Nat.gcd_mul_left, ← hJJ1]
              have hg2 : (p * m₁).gcd (p ^ (J - 1)) ∣ (p * m₁).gcd (p ^ J) :=
                Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                  (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.pow_dvd_pow p (by omega)))
              have hg3 : p * m₁.gcd (p ^ (J - 2)) ≤ (p * m₁).gcd (p ^ J) := by
                rw [hg1]
                exact Nat.le_of_dvd (gcd_pos_of_pos_right' (Nat.pow_pos hp.pos)) hg2
              have hg4 : ((p * m₁.gcd (p ^ (J - 2)) : ℕ) : ℝ)
                  ≤ (((p * m₁).gcd (p ^ J) : ℕ) : ℝ) := by exact_mod_cast hg3
              have hmul : (p : ℝ) * ‖∑ z'' ∈ sqSol p (J - 2) D',
                    phase ((m₁ : ℝ) * (z'' : ℝ) / ((p ^ (J - 2) : ℕ) : ℝ))‖
                  ≤ (p : ℝ) * (2 * ((m₁.gcd (p ^ (J - 2)) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg p)
              have hcast : (p : ℝ) * (2 * ((m₁.gcd (p ^ (J - 2)) : ℕ) : ℝ))
                  = 2 * ((p * m₁.gcd (p ^ (J - 2)) : ℕ) : ℝ) := by push_cast; ring
              linarith
            · have hinner0 : ∀ z'' ∈ sqSol p (J - 2) D',
                  (∑ t ∈ Finset.range p,
                    phase ((m : ℝ) * ((p * z'' + p ^ (J - 1) * t : ℕ) : ℝ)
                      / ((p ^ J : ℕ) : ℝ))) = 0 := by
                intro z'' _
                have hconv : ∀ t : ℕ,
                    phase ((m : ℝ) * ((p * z'' + p ^ (J - 1) * t : ℕ) : ℝ)
                        / ((p ^ J : ℕ) : ℝ))
                      = phase ((m : ℝ)
                          * (((p * z'' : ℕ) : ℝ) + ((p ^ (J - 1) : ℕ) : ℝ) * (t : ℝ))
                          / ((p ^ J : ℕ) : ℝ)) := by
                  intro t
                  congr 1
                  push_cast
                  ring
                rw [Finset.sum_congr rfl (fun t _ => hconv t)]
                rw [sum_phase_coset (Nat.pow_pos hp.pos) hp.pos hJJ1b]
                simp only [hpm, ↓reduceIte]
              rw [Finset.sum_eq_zero hinner0, norm_zero]
              have h1 := one_le_two_mul_gcd (m := m) (n := p ^ J) (Nat.pow_pos hp.pos)
              linarith

/-- The admissible part of the solution set: the solutions `z` of `z ^ 2 ≡ D` modulo `p ^ J`
that also satisfy the two conditions `¬ (p : ℤ) ∣ (z : ℤ) - (γ : ℤ)` and
`¬ (p : ℤ) ∣ (z : ℤ) + (γ : ℤ)`.  For an odd prime `p` with `j = P.gcdWQ.factorization p`
at least `1`, and with `D = discOdd P` and `γ = P.γ`, the substitution `z = 2 * u * δ + γ`
modulo `p ^ j` identifies membership with `pAdm P p δ`; see `pAdm_iff_mem_sqSolCond`. -/
def sqSolCond (p J D γ : ℕ) : Finset ℕ :=
  (Finset.range (p ^ J)).filter (fun z =>
    (z * z) % p ^ J = D % p ^ J ∧
    ¬ ((p : ℤ) ∣ (z : ℤ) - (γ : ℤ)) ∧
    ¬ ((p : ℤ) ∣ (z : ℤ) + (γ : ℤ)))

/-- The odd-prime local bound with the two coprimality conditions.  This is the form
that feeds the localisation: for an odd prime `p` with `j = P.gcdWQ.factorization p ≥ 1`
the substitution `z = 2 * u * δ + γ` modulo `p ^ j` sends `pAdmSetJ P p j` onto
`sqSolCond p j (discOdd P) P.γ` (`image_oddSub_pAdmSetJ_eq_sqSolCond`); the frequency
transport `norm_sum_pAdmSetJ_eq` with `gcd_eq_of_int_dvd` gives `norm_sum_pAdmSetJ_le`.

The identification is not available for the primes with `j_p = 0`: there the admissible
set is `Z/p` with at most one class removed, and the bound needed there carries the
factor 1.  Applying this lemma to those primes would replace the assembled constant
`2 ^ omega(gcd(w, q/w))` by `2 ^ omega(c)`, so the range restriction is part of the
statement of the assembly and not an afterthought. -/
theorem norm_sum_sqSolCond_le {p J D γ m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ‖∑ z ∈ sqSolCond p J D γ, phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (p ^ J) : ℕ) : ℝ) := by
  have hZsub : sqSolCond p J D γ ⊆ sqSol p J D := by
    intro z hz
    simp only [sqSolCond, sqSol, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  by_cases hnd : ∃ z₀ ∈ sqSol p J D, ¬ p ∣ z₀
  · obtain ⟨z₀, hz₀S, hz₀nd⟩ := hnd
    have hcard : (sqSolCond p J D γ).card ≤ 2 :=
      le_trans (Finset.card_le_card hZsub)
        (card_sqSol_le_two_of_not_dvd hp hp2 hz₀S hz₀nd)
    calc ‖∑ z ∈ sqSolCond p J D γ, phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖
        ≤ ∑ z ∈ sqSolCond p J D γ, ‖phase ((m : ℝ) * (z : ℝ) / ((p ^ J : ℕ) : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ _z ∈ sqSolCond p J D γ, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun z _ => norm_phase _)
      _ = ((sqSolCond p J D γ).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard
      _ ≤ 2 * ((m.gcd (p ^ J) : ℕ) : ℝ) :=
          two_le_two_mul_gcd (m := m) (n := p ^ J) (Nat.pow_pos hp.pos)
  · have hall : ∀ z ∈ sqSol p J D, p ∣ z := by
      intro z hz
      by_contra h
      exact hnd ⟨z, hz, h⟩
    by_cases hγ : p ∣ γ
    · have hZempty : sqSolCond p J D γ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [sqSolCond, Finset.mem_filter] at hz
        have hzS : z ∈ sqSol p J D := by
          simp only [sqSol, Finset.mem_filter]
          exact ⟨hz.1, hz.2.1⟩
        have hzZ : ((p : ℕ) : ℤ) ∣ (z : ℤ) := Int.ofNat_dvd.mpr (hall z hzS)
        have hγZ : ((p : ℕ) : ℤ) ∣ (γ : ℤ) := Int.ofNat_dvd.mpr hγ
        exact hz.2.2.1 (dvd_sub hzZ hγZ)
      rw [hZempty, Finset.sum_empty, norm_zero]
      have h1 := one_le_two_mul_gcd (m := m) (n := p ^ J) (Nat.pow_pos hp.pos)
      linarith
    · have hZeq : sqSolCond p J D γ = sqSol p J D := by
        ext z
        constructor
        · intro hz
          exact hZsub hz
        · intro hzS
          have hzr : z ∈ Finset.range (p ^ J) := (Finset.mem_filter.mp hzS).1
          have hzs : (z * z) % p ^ J = D % p ^ J := (Finset.mem_filter.mp hzS).2
          have hzZ : ((p : ℕ) : ℤ) ∣ (z : ℤ) := Int.ofNat_dvd.mpr (hall z hzS)
          refine Finset.mem_filter.mpr ⟨hzr, hzs, ?_, ?_⟩
          · rintro h1
            have h2 : ((p : ℕ) : ℤ) ∣ (γ : ℤ) := by
              have h3 := dvd_sub hzZ h1
              have h4 : (z : ℤ) - ((z : ℤ) - (γ : ℤ)) = (γ : ℤ) := by ring
              rwa [h4] at h3
            exact hγ (Int.ofNat_dvd.mp h2)
          · rintro h1
            have h2 : ((p : ℕ) : ℤ) ∣ (γ : ℤ) := by
              have h3 := dvd_sub h1 hzZ
              have h4 : ((z : ℤ) + (γ : ℤ)) - (z : ℤ) = (γ : ℤ) := by ring
              rwa [h4] at h3
            exact hγ (Int.ofNat_dvd.mp h2)
      rw [hZeq]
      exact norm_sum_sqSol_le hp hp2 J D m

/-! ## Blueprint step 6: coset lifting and the `j_p = 0` local bound -/

/-- Coset lifting: summing over the lifts of `y` from modulus `p ^ J` to modulus `p ^ k`
multiplies the sum by `p ^ (k - J)` when the frequency is divisible by `p ^ (k - J)`,
and kills it otherwise. -/
theorem sum_lift_eq {p J k : ℕ} (hJk : J ≤ k) (hp : 0 < p) (B : Finset ℕ) (freq : ℕ) :
    (∑ y ∈ B, ∑ t ∈ Finset.range (p ^ (k - J)),
        phase ((freq : ℝ) * ((y + p ^ J * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
      = if p ^ (k - J) ∣ freq then
          ((p ^ (k - J) : ℕ) : ℂ)
            * ∑ y ∈ B,
                phase ((((freq / p ^ (k - J)) : ℕ) : ℝ) * (y : ℝ) / ((p ^ J : ℕ) : ℝ))
        else 0 := by
  have hpow : p ^ J * p ^ (k - J) = p ^ k := by
    rw [← pow_add]; congr 1; omega
  have hk0 : ((p ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have hJ0 : ((p ^ J : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero J hp.ne_zero)
  have hpowr : ((p ^ k : ℕ) : ℝ) = ((p ^ J : ℕ) : ℝ) * ((p ^ (k - J) : ℕ) : ℝ) := by
    exact_mod_cast hpow.symm
  have hinner : ∀ y ∈ B,
      (∑ t ∈ Finset.range (p ^ (k - J)),
        phase ((freq : ℝ) * ((y + p ^ J * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
      = if p ^ (k - J) ∣ freq then
          ((p ^ (k - J) : ℕ) : ℂ) * phase ((freq : ℝ) * (y : ℝ) / ((p ^ k : ℕ) : ℝ))
        else 0 := by
    intro y _
    have hconv : ∀ t : ℕ,
        phase ((freq : ℝ) * ((y + p ^ J * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))
          = phase ((freq : ℝ) * ((y : ℝ) + ((p ^ J : ℕ) : ℝ) * (t : ℝ))
              / ((p ^ k : ℕ) : ℝ)) := by
      intro t
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun t _ => hconv t)]
    rw [sum_phase_coset (Nat.pow_pos hp) (Nat.pow_pos hp) hpow]
  rw [Finset.sum_congr rfl hinner]
  by_cases h : p ^ (k - J) ∣ freq
  · simp only [h, ↓reduceIte]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    obtain ⟨q, hq⟩ := h
    have hq' : freq / p ^ (k - J) = q := by
      rw [hq, Nat.mul_div_right _ (Nat.pow_pos hp)]
    rw [hq']
    congr 1
    rw [div_eq_div_iff hk0 hJ0]
    rw [hq, hpowr]
    push_cast
    ring
  · simp only [h, ↓reduceIte]
    simp

/-- Norm form of `sum_lift_eq`, with an arbitrary non-negative constant: if the sum at
modulus `p ^ J` is bounded by `C * gcd q (p ^ J)` for every frequency `q`, then the lifted
sum at modulus `p ^ k` is bounded by `C * gcd freq (p ^ k)`.  The constant `C` is left free
so that the same lemma can be applied in both the `j_p ≥ 1` branch (factor 2) and the
`j_p = 0` branch (factor 1); the assembly over the primes is not carried out here. -/
theorem norm_sum_lift_le {p J k : ℕ} (hJk : J ≤ k) (hp : 0 < p) (B : Finset ℕ) (freq : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ q : ℕ, ‖∑ y ∈ B, phase ((q : ℝ) * (y : ℝ) / ((p ^ J : ℕ) : ℝ))‖
      ≤ C * ((q.gcd (p ^ J) : ℕ) : ℝ)) :
    ‖∑ y ∈ B, ∑ t ∈ Finset.range (p ^ (k - J)),
        phase ((freq : ℝ) * ((y + p ^ J * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖
      ≤ C * ((freq.gcd (p ^ k) : ℕ) : ℝ) := by
  rw [sum_lift_eq hJk hp B freq]
  by_cases h : p ^ (k - J) ∣ freq
  · simp only [h, ↓reduceIte]
    rw [norm_mul, Complex.norm_natCast]
    obtain ⟨q, hq⟩ := h
    have hq' : freq / p ^ (k - J) = q := by
      rw [hq, Nat.mul_div_right _ (Nat.pow_pos hp)]
    rw [hq']
    have h1 := hb q
    have h2 : ((p ^ (k - J) : ℕ) : ℝ)
          * ‖∑ y ∈ B, phase ((q : ℝ) * (y : ℝ) / ((p ^ J : ℕ) : ℝ))‖
        ≤ ((p ^ (k - J) : ℕ) : ℝ) * (C * ((q.gcd (p ^ J) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 : ((p ^ (k - J) : ℕ) : ℝ) * (C * ((q.gcd (p ^ J) : ℕ) : ℝ))
        = C * ((p ^ (k - J) * q.gcd (p ^ J) : ℕ) : ℝ) := by push_cast; ring
    have hg : p ^ (k - J) * q.gcd (p ^ J) = freq.gcd (p ^ k) := by
      rw [← Nat.gcd_mul_left]
      have hpow : p ^ (k - J) * p ^ J = p ^ k := by
        rw [mul_comm, ← pow_add]; congr 1; omega
      rw [hpow, hq]
    have hgR : ((p ^ (k - J) * q.gcd (p ^ J) : ℕ) : ℝ) = ((freq.gcd (p ^ k) : ℕ) : ℝ) := by
      exact_mod_cast hg
    have h4 := h2
    rw [h3, hgR] at h4
    exact h4
  · simp only [h, ↓reduceIte]
    rw [norm_zero]
    exact mul_nonneg hC (Nat.cast_nonneg _)

/-- The `j_p = 0` local bound: if `B ⊆ Z/p` misses at most one class, then the exponential
sum over `B` is bounded by `gcd m p`, with factor 1.  Factor 1 is what the planned assembly
needs here: charging factor 2 at every prime would replace the target constant
`2 ^ omega(gcd(w, q/w))` by `2 ^ omega(c)`.  That assembly is not proved here, and neither
is the fact that the local admissible set at `j_p = 0` really misses at most one class; the
hypothesis below is exactly that missing-class bound. -/
theorem norm_sum_range_compl_le {p m : ℕ} (hp : p.Prime) (B : Finset ℕ)
    (hB : B ⊆ Finset.range p) (hc : ((Finset.range p) \ B).card ≤ 1) :
    ‖∑ y ∈ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))‖ ≤ ((m.gcd p : ℕ) : ℝ) := by
  by_cases hpm : p ∣ m
  · obtain ⟨m', hm'⟩ := hpm
    have hterm : ∀ y ∈ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ)) = 1 := by
      intro y _
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hph : phase ((m : ℝ) * (y : ℝ) / (p : ℝ)) = phase (((m' * y : ℕ)) : ℝ) := by
        congr 1
        rw [div_eq_iff hp0, hm']
        push_cast
        ring
      rw [hph]
      exact phase_nat (m' * y)
    rw [Finset.sum_congr rfl hterm]
    have hsum : (∑ _y ∈ B, (1 : ℂ)) = ((B.card : ℕ) : ℂ) := by simp
    rw [hsum, Complex.norm_natCast]
    have hg : m.gcd p = p := by
      have h1 : (p * m').gcd p = (p * m').gcd (p * 1) := by rw [mul_one]
      rw [hm', h1, Nat.gcd_mul_left, Nat.gcd_one_right, mul_one]
    rw [hg]
    have hcard : B.card ≤ p :=
      le_trans (Finset.card_le_card hB) (by simp)
    exact_mod_cast hcard
  · have hfull : (∑ y ∈ Finset.range p, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))) = 0 := by
      have hconv : ∀ y : ℕ,
          phase ((m : ℝ) * (y : ℝ) / (p : ℝ))
            = phase ((m : ℝ) * (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (y : ℝ)) / (p : ℝ)) := by
        intro y
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun y _ => hconv y)]
      have hone : (1 : ℕ) * p = p := one_mul p
      rw [sum_phase_coset (by norm_num) hp.pos hone]
      simp only [hpm, ↓reduceIte]
    have hB' : (∑ y ∈ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ)))
        = - (∑ y ∈ (Finset.range p) \ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))) := by
      refine eq_neg_of_add_eq_zero_right ?_
      rw [← hfull]
      exact Finset.sum_sdiff hB
    rw [hB', norm_neg]
    have hnorm : ‖∑ y ∈ (Finset.range p) \ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))‖
        ≤ (((Finset.range p) \ B).card : ℝ) := by
      calc ‖∑ y ∈ (Finset.range p) \ B, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))‖
          ≤ ∑ y ∈ (Finset.range p) \ B, ‖phase ((m : ℝ) * (y : ℝ) / (p : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ _y ∈ (Finset.range p) \ B, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun y _ => norm_phase _)
        _ = (((Finset.range p) \ B).card : ℝ) := by simp
    have hcop : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp (n := m)).mpr hpm
    have hg : m.gcd p = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop.symm
    rw [hg, Nat.cast_one]
    have h1 : (((Finset.range p) \ B).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

/-! ## CRT assembly: rectangle sums over coprime moduli -/

/-- The first component of the Chinese remainder isomorphism on `ZMod (c₁ * c₂)` is the
reduction modulo `c₁` of the canonical representative. -/
theorem chineseRemainder_fst_val {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (hcop : c₁.Coprime c₂)
    (δ : ZMod (c₁ * c₂)) :
    (ZMod.chineseRemainder hcop δ).1 = (δ.val : ZMod c₁) := by
  have hδ : δ = (δ.val : ZMod (c₁ * c₂)) := (ZMod.natCast_zmod_val δ).symm
  conv_lhs => rw [hδ]
  rw [map_natCast]
  rfl

/-- The second component of the Chinese remainder isomorphism on `ZMod (c₁ * c₂)` is the
reduction modulo `c₂` of the canonical representative. -/
theorem chineseRemainder_snd_val {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (hcop : c₁.Coprime c₂)
    (δ : ZMod (c₁ * c₂)) :
    (ZMod.chineseRemainder hcop δ).2 = (δ.val : ZMod c₂) := by
  have hδ : δ = (δ.val : ZMod (c₁ * c₂)) := (ZMod.natCast_zmod_val δ).symm
  conv_lhs => rw [hδ]
  rw [map_natCast]
  rfl

/-- For coprime moduli the gcd with the product is the product of the two gcds. -/
theorem gcd_mul_of_coprime {c₁ c₂ n : ℕ} (hcop : c₁.Coprime c₂) :
    n.gcd (c₁ * c₂) = n.gcd c₁ * n.gcd c₂ := by
  apply Nat.dvd_antisymm
  · have hle : n.gcd (c₁ * c₂) ∣ n.gcd c₁ * n.gcd c₂ :=
      gcd_mul_dvd_mul_gcd n c₁ c₂
    exact hle
  · have hcopg : (n.gcd c₁).Coprime (n.gcd c₂) :=
      Nat.Coprime.of_dvd (Nat.gcd_dvd_right n c₁) (Nat.gcd_dvd_right n c₂) hcop
    refine Nat.dvd_gcd ?_ ?_
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopg (Nat.gcd_dvd_left n c₁) (Nat.gcd_dvd_left n c₂)
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopg
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right n c₁) c₂)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n c₂) c₁)

/-- A sum over `ZMod c` restricted by the canonical representative is the exponential sum over
a set of natural representatives below `c`. -/
theorem sum_addChar_of_mem_val {c : ℕ} [NeZero c] (B : Finset ℕ) (hB : B ⊆ Finset.range c)
    (m : ℕ) :
    (∑ a : ZMod c, if a.val ∈ B then addChar c m a else 0)
      = ∑ y ∈ B, phase ((m : ℝ) * (y : ℝ) / (c : ℝ)) := by
  rw [← sum_range_addChar (fun a : ZMod c => if a.val ∈ B then addChar c m a else 0)]
  have hcongr : ∀ y ∈ Finset.range c,
      (if (y : ZMod c).val ∈ B then addChar c m (y : ZMod c) else 0)
        = if y ∈ B then phase ((m : ℝ) * (y : ℝ) / (c : ℝ)) else 0 := by
    intro y hy
    have hlt : y < c := Finset.mem_range.mp hy
    have hval : (y : ZMod c).val = y := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, addChar_natCast_of_lt hlt m]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hB]

/-- The rectangle sum decomposition over two coprime moduli, in the form indexed by residue
classes: for any `A₁ ⊆ ZMod c₁` and `A₂ ⊆ ZMod c₂` the character sum over the classes of
`ZMod (c₁ * c₂)` whose reductions lie in `A₁` and `A₂` is the product of the two local sums,
at frequencies that preserve the gcd with each modulus. -/
theorem sum_addChar_crt {c₁ c₂ n : ℕ} [NeZero c₁] [NeZero c₂] (hcop : c₁.Coprime c₂)
    (A₁ : Finset (ZMod c₁)) (A₂ : Finset (ZMod c₂)) :
    ∃ (m₁ m₂ : ℕ),
      (∑ δ : ZMod (c₁ * c₂),
          if (δ.val : ZMod c₁) ∈ A₁ ∧ (δ.val : ZMod c₂) ∈ A₂ then addChar (c₁ * c₂) n δ else 0)
        = (∑ a ∈ A₁, addChar c₁ m₁ a) * (∑ b ∈ A₂, addChar c₂ m₂ b) ∧
      m₁.gcd c₁ = n.gcd c₁ ∧ m₂.gcd c₂ = n.gcd c₂ := by
  obtain ⟨m₁, m₂, hfac, hg₁, hg₂⟩ := exists_addChar_factor (n := n) hcop
  refine ⟨m₁, m₂, ?_, hg₁, hg₂⟩
  have hterm : ∀ δ : ZMod (c₁ * c₂),
      (if (δ.val : ZMod c₁) ∈ A₁ ∧ (δ.val : ZMod c₂) ∈ A₂ then addChar (c₁ * c₂) n δ else 0)
        = if (ZMod.chineseRemainder hcop δ).1 ∈ A₁ ∧ (ZMod.chineseRemainder hcop δ).2 ∈ A₂
            then addChar c₁ m₁ (ZMod.chineseRemainder hcop δ).1
              * addChar c₂ m₂ (ZMod.chineseRemainder hcop δ).2
            else 0 := by
    intro δ
    rw [chineseRemainder_fst_val hcop δ, chineseRemainder_snd_val hcop δ, hfac δ]
  have hstep1 : (∑ δ : ZMod (c₁ * c₂),
      if (δ.val : ZMod c₁) ∈ A₁ ∧ (δ.val : ZMod c₂) ∈ A₂ then addChar (c₁ * c₂) n δ else 0)
      = ∑ x : ZMod c₁ × ZMod c₂,
          if x.1 ∈ A₁ ∧ x.2 ∈ A₂ then addChar c₁ m₁ x.1 * addChar c₂ m₂ x.2 else 0 :=
    Fintype.sum_bijective (ZMod.chineseRemainder hcop)
      (ZMod.chineseRemainder hcop).toEquiv.bijective _ _ (fun δ => hterm δ)
  have hinner : ∀ a : ZMod c₁,
      (∑ b : ZMod c₂,
          if a ∈ A₁ ∧ b ∈ A₂ then addChar c₁ m₁ a * addChar c₂ m₂ b else 0)
        = if a ∈ A₁ then ∑ b ∈ A₂, addChar c₁ m₁ a * addChar c₂ m₂ b else 0 := by
    intro a
    by_cases ha : a ∈ A₁
    · have hb : ∀ b : ZMod c₂,
          (if a ∈ A₁ ∧ b ∈ A₂ then addChar c₁ m₁ a * addChar c₂ m₂ b else 0)
            = if b ∈ A₂ then addChar c₁ m₁ a * addChar c₂ m₂ b else 0 := by
        intro b
        by_cases hb' : b ∈ A₂ <;> simp [ha, hb']
      rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_ite_mem, Finset.univ_inter]
      simp only [ha, ↓reduceIte]
    · have hb : ∀ b : ZMod c₂,
          (if a ∈ A₁ ∧ b ∈ A₂ then addChar c₁ m₁ a * addChar c₂ m₂ b else 0) = 0 := by
        intro b
        by_cases hb' : b ∈ A₂ <;> simp [ha, hb']
      rw [Finset.sum_congr rfl (fun b _ => hb b)]
      simp [ha]
  have houter : (∑ a : ZMod c₁, ∑ b : ZMod c₂,
        if a ∈ A₁ ∧ b ∈ A₂ then addChar c₁ m₁ a * addChar c₂ m₂ b else 0)
      = ∑ a ∈ A₁, ∑ b ∈ A₂, addChar c₁ m₁ a * addChar c₂ m₂ b := by
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_ite_mem, Finset.univ_inter]
  rw [hstep1, Fintype.sum_prod_type, houter]
  exact (Finset.sum_mul_sum A₁ A₂ (addChar c₁ m₁) (addChar c₂ m₂)).symm

/-- The rectangle sum decomposition in the form indexed by natural representatives, so that the
local sums are exactly the exponential sums over `Finset ℕ` that the local bounds of chunks 7
and 8 are stated for. -/
theorem sum_addChar_crt_range {c₁ c₂ n : ℕ} [NeZero c₁] [NeZero c₂] (hcop : c₁.Coprime c₂)
    (B₁ B₂ : Finset ℕ) (hB₁ : B₁ ⊆ Finset.range c₁) (hB₂ : B₂ ⊆ Finset.range c₂) :
    ∃ (m₁ m₂ : ℕ),
      (∑ δ : ZMod (c₁ * c₂),
          if δ.val % c₁ ∈ B₁ ∧ δ.val % c₂ ∈ B₂ then addChar (c₁ * c₂) n δ else 0)
        = (∑ y ∈ B₁, phase ((m₁ : ℝ) * (y : ℝ) / (c₁ : ℝ)))
            * (∑ y ∈ B₂, phase ((m₂ : ℝ) * (y : ℝ) / (c₂ : ℝ))) ∧
      m₁.gcd c₁ = n.gcd c₁ ∧ m₂.gcd c₂ = n.gcd c₂ := by
  obtain ⟨m₁, m₂, h, hg₁, hg₂⟩ := sum_addChar_crt (n := n) hcop
    (Finset.univ.filter (fun a : ZMod c₁ => a.val ∈ B₁))
    (Finset.univ.filter (fun b : ZMod c₂ => b.val ∈ B₂))
  refine ⟨m₁, m₂, ?_, hg₁, hg₂⟩
  have hp₁ : ∀ δ : ZMod (c₁ * c₂),
      (δ.val : ZMod c₁) ∈ Finset.univ.filter (fun a : ZMod c₁ => a.val ∈ B₁)
        ↔ δ.val % c₁ ∈ B₁ := by
    intro δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
  have hp₂ : ∀ δ : ZMod (c₁ * c₂),
      (δ.val : ZMod c₂) ∈ Finset.univ.filter (fun b : ZMod c₂ => b.val ∈ B₂)
        ↔ δ.val % c₂ ∈ B₂ := by
    intro δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
  have hlhs : (∑ δ : ZMod (c₁ * c₂),
        if δ.val % c₁ ∈ B₁ ∧ δ.val % c₂ ∈ B₂ then addChar (c₁ * c₂) n δ else 0)
      = ∑ δ : ZMod (c₁ * c₂),
        if (δ.val : ZMod c₁) ∈ Finset.univ.filter (fun a : ZMod c₁ => a.val ∈ B₁) ∧
            (δ.val : ZMod c₂) ∈ Finset.univ.filter (fun b : ZMod c₂ => b.val ∈ B₂)
          then addChar (c₁ * c₂) n δ else 0 := by
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    simp only [hp₁ δ, hp₂ δ]
  rw [hlhs, h, Finset.sum_filter, Finset.sum_filter]
  rw [sum_addChar_of_mem_val B₁ hB₁ m₁, sum_addChar_of_mem_val B₂ hB₂ m₂]

/-- Norm form of the rectangle sum decomposition: if the two local sums are bounded by
`C₁ * gcd m c₁` and `C₂ * gcd m c₂` for every frequency `m`, then the sum over the rectangle
is bounded by `C₁ * C₂ * gcd n (c₁ * c₂)`.  The assembly over the primes of `c` is not carried
out here. -/
theorem norm_sum_addChar_crt_range {c₁ c₂ n : ℕ} [NeZero c₁] [NeZero c₂] (hcop : c₁.Coprime c₂)
    (B₁ B₂ : Finset ℕ) (hB₁ : B₁ ⊆ Finset.range c₁) (hB₂ : B₂ ⊆ Finset.range c₂)
    (C₁ C₂ : ℝ)
    (hb₁ : ∀ m : ℕ, ‖∑ y ∈ B₁, phase ((m : ℝ) * (y : ℝ) / (c₁ : ℝ))‖
      ≤ C₁ * ((m.gcd c₁ : ℕ) : ℝ))
    (hb₂ : ∀ m : ℕ, ‖∑ y ∈ B₂, phase ((m : ℝ) * (y : ℝ) / (c₂ : ℝ))‖
      ≤ C₂ * ((m.gcd c₂ : ℕ) : ℝ)) :
    ‖∑ δ : ZMod (c₁ * c₂),
        if δ.val % c₁ ∈ B₁ ∧ δ.val % c₂ ∈ B₂ then addChar (c₁ * c₂) n δ else 0‖
      ≤ C₁ * C₂ * ((n.gcd (c₁ * c₂) : ℕ) : ℝ) := by
  obtain ⟨m₁, m₂, h, hg₁, hg₂⟩ := sum_addChar_crt_range (n := n) hcop B₁ B₂ hB₁ hB₂
  rw [h, norm_mul]
  have h₁ := hb₁ m₁
  have h₂ := hb₂ m₂
  rw [hg₁] at h₁
  rw [hg₂] at h₂
  have hC₂g : (0 : ℝ) ≤ C₂ * ((n.gcd c₂ : ℕ) : ℝ) := le_trans (norm_nonneg _) (hb₂ n)
  have t1 : ‖∑ y ∈ B₁, phase ((m₁ : ℝ) * (y : ℝ) / (c₁ : ℝ))‖
        * ‖∑ y ∈ B₂, phase ((m₂ : ℝ) * (y : ℝ) / (c₂ : ℝ))‖
      ≤ ‖∑ y ∈ B₁, phase ((m₁ : ℝ) * (y : ℝ) / (c₁ : ℝ))‖
        * (C₂ * ((n.gcd c₂ : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  have t2 : ‖∑ y ∈ B₁, phase ((m₁ : ℝ) * (y : ℝ) / (c₁ : ℝ))‖
        * (C₂ * ((n.gcd c₂ : ℕ) : ℝ))
      ≤ (C₁ * ((n.gcd c₁ : ℕ) : ℝ)) * (C₂ * ((n.gcd c₂ : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right h₁ hC₂g
  have hmul : ‖∑ y ∈ B₁, phase ((m₁ : ℝ) * (y : ℝ) / (c₁ : ℝ))‖
        * ‖∑ y ∈ B₂, phase ((m₂ : ℝ) * (y : ℝ) / (c₂ : ℝ))‖
      ≤ (C₁ * ((n.gcd c₁ : ℕ) : ℝ)) * (C₂ * ((n.gcd c₂ : ℕ) : ℝ)) := le_trans t1 t2
  have hcast : (C₁ * ((n.gcd c₁ : ℕ) : ℝ)) * (C₂ * ((n.gcd c₂ : ℕ) : ℝ))
      = C₁ * C₂ * ((n.gcd c₁ * n.gcd c₂ : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, ← gcd_mul_of_coprime hcop] at hmul
  exact hmul

/-! ## Prime-power localisation of the admissible classes

The corrected zero-frequency bound needs the admissible set to split along the prime
factorisation of `P.modulusC`.  This chunk supplies the propositional half of that
split: it defines the prime-local predicate `pAdm`, proves that `deltaAdmissible` is
exactly the conjunction of its prime-local parts over `P.modulusC.primeFactors`, and
proves that each part depends on `δ` only through `δ % p ^ J` for every
`J` with `1 ≤ J` and `P.gcdWQ.factorization p ≤ J`.

Nothing here bounds a single exponential sum; that is the next step.  The predicate `pAdm` is a
`Prop` and none of the statements below introduces a `Finset` of its own, so that the split can
be combined with the CRT decomposition of the preceding chunk without having to match a
decidability instance. -/

/-- Divisibility is insensitive to replacing `a` by `b` when `a - b` is divisible. -/
theorem dvd_iff_of_dvd_sub {R : Type*} [CommRing R] {d a b : R} (h : d ∣ a - b) :
    d ∣ a ↔ d ∣ b := by
  constructor
  · intro ha
    have heq : b = a - (a - b) := by ring
    rw [heq]
    exact dvd_sub ha h
  · intro hb
    have heq : a = b + (a - b) := by ring
    rw [heq]
    exact dvd_add hb h

/-- Coprimality of natural numbers, characterised prime by prime. -/
theorem nat_coprime_iff_forall_prime_not_dvd (a b : ℕ) :
    Nat.Coprime a b ↔ ∀ p : ℕ, p.Prime → ¬(p ∣ a ∧ p ∣ b) := by
  constructor
  · intro h p hp hpd
    have hg : a.gcd b = 1 := (Nat.coprime_iff_gcd_eq_one).mp h
    have hd : p ∣ a.gcd b := Nat.dvd_gcd hpd.1 hpd.2
    rw [hg] at hd
    exact (Nat.Prime.ne_one hp) ((Nat.dvd_one).mp hd)
  · intro h
    by_contra hnc
    have hg : a.gcd b ≠ 1 := by
      intro heq
      exact hnc ((Nat.coprime_iff_gcd_eq_one).mpr heq)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    exact h p hp ⟨hpd.trans (Nat.gcd_dvd_left a b), hpd.trans (Nat.gcd_dvd_right a b)⟩

/-- Coprimality of integers, characterised prime by prime. -/
theorem int_isCoprime_iff_forall_prime_not_dvd (a b : ℤ) :
    IsCoprime a b ↔ ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
  constructor
  · intro h p hp hpd
    have hg : a.gcd b = 1 := (Int.isCoprime_iff_gcd_eq_one).mp h
    have hpa : p ∣ a.natAbs := (Int.natCast_dvd).mp hpd.1
    have hpb : p ∣ b.natAbs := (Int.natCast_dvd).mp hpd.2
    have hd : p ∣ a.natAbs.gcd b.natAbs := Nat.dvd_gcd hpa hpb
    have hge : a.natAbs.gcd b.natAbs = a.gcd b :=
      (Int.gcd_eq_natAbs_gcd_natAbs a b).symm
    rw [hge, hg] at hd
    exact (Nat.Prime.ne_one hp) ((Nat.dvd_one).mp hd)
  · intro h
    by_contra hnc
    have hg : a.gcd b ≠ 1 := by
      intro heq
      exact hnc ((Int.isCoprime_iff_gcd_eq_one).mpr heq)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hd : (p : ℤ) ∣ ((a.gcd b : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hpd
    exact h p hp ⟨hd.trans (Int.gcd_dvd_left a b), hd.trans (Int.gcd_dvd_right a b)⟩

/-- The prime-local part of `deltaAdmissible` at a prime `p`.  The three clauses are
the prime-wise forms of the three clauses of `deltaAdmissible`; the sign of the third
clause matches the `b - a` shape produced by `Int.modEq_iff_dvd`. -/
def pAdm (P : CuspParameters) (p δ : ℕ) : Prop :=
  (p ∣ P.modulusOne → ¬p ∣ δ) ∧
    (p ∣ P.w → ¬(p : ℤ) ∣ (P.γ : ℤ) + P.u * (δ : ℤ)) ∧
    ((p : ℤ) ^ (P.gcdWQ.factorization p) ∣
      P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)))

/-- The admissible classes are exactly the classes whose prime-local parts all hold. -/
theorem deltaAdmissible_iff_forall_pAdm (P : CuspParameters) (δ : ℕ) :
    P.deltaAdmissible δ ↔ ∀ p ∈ P.modulusC.primeFactors, pAdm P p δ := by
  have hcpos : P.modulusC ≠ 0 := ne_of_gt P.modulusC_pos
  have hgpos : P.gcdWQ ≠ 0 := ne_of_gt P.gcdWQ_pos
  constructor
  · intro h p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    unfold pAdm
    refine ⟨?_, ?_, ?_⟩
    · intro hpm hpd
      have hg : δ.gcd P.modulusOne = 1 := (Nat.coprime_iff_gcd_eq_one).mp h.1
      have hd : p ∣ δ.gcd P.modulusOne := Nat.dvd_gcd hpd hpm
      rw [hg] at hd
      exact (Nat.Prime.ne_one hprime) ((Nat.dvd_one).mp hd)
    · intro hpw hpd
      have hg : ((P.γ : ℤ) + P.u * (δ : ℤ)).gcd (P.w : ℤ) = 1 :=
        (Int.isCoprime_iff_gcd_eq_one).mp h.2.1
      have hpa : p ∣ ((P.γ : ℤ) + P.u * (δ : ℤ)).natAbs := (Int.natCast_dvd).mp hpd
      have hpwN : p ∣ (P.w : ℤ).natAbs :=
        (Int.natCast_dvd).mp ((Int.ofNat_dvd).mpr hpw)
      have hd : p ∣ ((P.γ : ℤ) + P.u * (δ : ℤ)).natAbs.gcd (P.w : ℤ).natAbs :=
        Nat.dvd_gcd hpa hpwN
      have hge : ((P.γ : ℤ) + P.u * (δ : ℤ)).natAbs.gcd (P.w : ℤ).natAbs =
          ((P.γ : ℤ) + P.u * (δ : ℤ)).gcd (P.w : ℤ) :=
        (Int.gcd_eq_natAbs_gcd_natAbs _ _).symm
      rw [hge, hg] at hd
      exact (Nat.Prime.ne_one hprime) ((Nat.dvd_one).mp hd)
    · have hd : (P.gcdWQ : ℤ) ∣ P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) :=
        (Int.modEq_iff_dvd).mp h.2.2
      have hpow : p ^ (P.gcdWQ.factorization p) ∣ P.gcdWQ :=
        (Nat.Prime.pow_dvd_iff_le_factorization hprime hgpos).mpr le_rfl
      have hpowZ : ((p ^ (P.gcdWQ.factorization p) : ℕ) : ℤ) ∣ (P.gcdWQ : ℤ) :=
        (Int.ofNat_dvd).mpr hpow
      rw [Int.natCast_pow] at hpowZ
      exact hpowZ.trans hd
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hnc
      have hg : δ.gcd P.modulusOne ≠ 1 := by
        intro heq
        exact hnc ((Nat.coprime_iff_gcd_eq_one).mpr heq)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
      have hpm : p ∣ P.modulusOne := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpc : p ∣ P.modulusC := hpm.trans P.modulusOne_dvd_modulusC
      have hmem : p ∈ P.modulusC.primeFactors := Nat.Prime.mem_primeFactors hp hpc hcpos
      exact (h p hmem).1 hpm (hpd.trans (Nat.gcd_dvd_left _ _))
    · by_contra hnc
      have hg : ((P.γ : ℤ) + P.u * (δ : ℤ)).gcd (P.w : ℤ) ≠ 1 := by
        intro heq
        exact hnc ((Int.isCoprime_iff_gcd_eq_one).mpr heq)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
      have hd : (p : ℤ) ∣
          ((((P.γ : ℤ) + P.u * (δ : ℤ)).gcd (P.w : ℤ) : ℕ) : ℤ) :=
        (Int.ofNat_dvd).mpr hpd
      have hpa : (p : ℤ) ∣ (P.γ : ℤ) + P.u * (δ : ℤ) :=
        hd.trans (Int.gcd_dvd_left _ _)
      have hpb : (p : ℤ) ∣ (P.w : ℤ) := hd.trans (Int.gcd_dvd_right _ _)
      have hpw : p ∣ P.w := (Int.ofNat_dvd).mp hpb
      have hpc : p ∣ P.modulusC := hpw.trans (w_dvd_modulusC P)
      have hmem : p ∈ P.modulusC.primeFactors := Nat.Prime.mem_primeFactors hp hpc hcpos
      exact (h p hmem).2.1 hpw hpa
    · rw [Int.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hp1 : p ∣ p ^ k := by
          have hstep : p ^ 1 ∣ p ^ k := Nat.pow_dvd_pow p hkpos
          rwa [pow_one] at hstep
        have hpc : p ∣ P.modulusC := (hp1.trans hpk).trans (gcdWQ_dvd_modulusC P)
        have hmem : p ∈ P.modulusC.primeFactors := Nat.Prime.mem_primeFactors hp hpc hcpos
        have hle : k ≤ P.gcdWQ.factorization p :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hgpos).mp hpk
        have hstep1 : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (P.gcdWQ.factorization p) : ℕ) : ℤ) :=
          (Int.ofNat_dvd).mpr (Nat.pow_dvd_pow p hle)
        have hstep2 : ((p ^ (P.gcdWQ.factorization p) : ℕ) : ℤ) ∣
            P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
          have h0 := (h p hmem).2.2
          simpa only [← Int.natCast_pow] using h0
        exact (Int.natCast_dvd).mp (hstep1.trans hstep2)

/-- The prime-local part at `p` depends on `δ` only through `δ % p ^ J`, for every `J`
that is at least `1` and at least `P.gcdWQ.factorization p`.  No primality of `p` is
needed, so the statement holds for every `p : ℕ`. -/
theorem pAdm_congr_mod (P : CuspParameters) (p δ δ' : ℕ)
    (J : ℕ) (h1 : 1 ≤ J) (hj : P.gcdWQ.factorization p ≤ J)
    (h : δ ≡ δ' [MOD p ^ J]) :
    pAdm P p δ ↔ pAdm P p δ' := by
  have hpJ : p ∣ p ^ J := by
    have hstep : p ^ 1 ∣ p ^ J := Nat.pow_dvd_pow p h1
    rwa [pow_one] at hstep
  have hmodp : δ ≡ δ' [MOD p] := Nat.ModEq.of_dvd hpJ h
  have hd1 : (p : ℤ) ∣ (δ : ℤ) - (δ' : ℤ) :=
    (Nat.modEq_iff_dvd).mp (Nat.ModEq.symm hmodp)
  have hd2 : (p : ℤ) ∣ ((P.γ : ℤ) + P.u * (δ : ℤ)) - ((P.γ : ℤ) + P.u * (δ' : ℤ)) := by
    have heq : ((P.γ : ℤ) + P.u * (δ : ℤ)) - ((P.γ : ℤ) + P.u * (δ' : ℤ)) =
        P.u * ((δ : ℤ) - (δ' : ℤ)) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_right hd1 P.u
  have hd3 : (p : ℤ) ^ (P.gcdWQ.factorization p) ∣
      (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) -
        (P.u - (δ' : ℤ) * ((P.γ : ℤ) + P.u * (δ' : ℤ))) := by
    have heq : (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) -
        (P.u - (δ' : ℤ) * ((P.γ : ℤ) + P.u * (δ' : ℤ))) =
        ((δ' : ℤ) - (δ : ℤ)) * ((P.γ : ℤ) + P.u * ((δ : ℤ) + (δ' : ℤ))) := by ring
    rw [heq]
    have hpowj : ((p ^ (P.gcdWQ.factorization p) : ℕ) : ℤ) ∣ ((p ^ J : ℕ) : ℤ) :=
      (Int.ofNat_dvd).mpr (Nat.pow_dvd_pow p hj)
    rw [Int.natCast_pow, Int.natCast_pow] at hpowj
    have hdj : (p : ℤ) ^ (P.gcdWQ.factorization p) ∣ (δ' : ℤ) - (δ : ℤ) :=
      hpowj.trans ((Nat.modEq_iff_dvd).mp h)
    exact dvd_mul_of_dvd_left hdj _
  have hc1 : p ∣ δ ↔ p ∣ δ' := by
    have hZ : (p : ℤ) ∣ (δ : ℤ) ↔ (p : ℤ) ∣ (δ' : ℤ) := dvd_iff_of_dvd_sub hd1
    simpa only [Int.ofNat_dvd] using hZ
  constructor
  · intro h'
    unfold pAdm at h'
    obtain ⟨h1', h2', h3'⟩ := h'
    unfold pAdm
    refine ⟨?_, ?_, ?_⟩
    · intro hpw hpd'
      exact h1' hpw (hc1.mpr hpd')
    · intro hpw hpd'
      exact h2' hpw ((dvd_iff_of_dvd_sub hd2).mpr hpd')
    · exact (dvd_iff_of_dvd_sub hd3).mp h3'
  · intro h'
    unfold pAdm at h'
    obtain ⟨h1', h2', h3'⟩ := h'
    unfold pAdm
    refine ⟨?_, ?_, ?_⟩
    · intro hpw hpd
      exact h1' hpw (hc1.mp hpd)
    · intro hpw hpd
      exact h2' hpw ((dvd_iff_of_dvd_sub hd2).mp hpd)
    · exact (dvd_iff_of_dvd_sub hd3).mpr h3'

/-- The `p`-adic valuation of `P.gcdWQ` is bounded by that of `P.modulusC`. -/
theorem factorization_gcdWQ_le (P : CuspParameters) (p : ℕ) (hp : p.Prime) :
    P.gcdWQ.factorization p ≤ P.modulusC.factorization p :=
  (Nat.factorization_prime_le_iff_dvd (ne_of_gt P.gcdWQ_pos)
    (ne_of_gt P.modulusC_pos)).mpr (gcdWQ_dvd_modulusC P) p hp

/-- A prime dividing `P.modulusC` occurs in it with exponent at least one. -/
theorem one_le_factorization_of_mem_primeFactors (P : CuspParameters)
    {p : ℕ} (hp : p ∈ P.modulusC.primeFactors) :
    1 ≤ P.modulusC.factorization p := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ P.modulusC := Nat.dvd_of_mem_primeFactors hp
  have hdvd1 : p ^ 1 ∣ P.modulusC := by rwa [pow_one]
  exact (Nat.Prime.pow_dvd_iff_le_factorization hprime
    (ne_of_gt P.modulusC_pos)).mp hdvd1

/-- The admissible classes are exactly the classes whose prime-local parts all hold at
the canonical residues `δ % p ^ k` with `k = P.modulusC.factorization p`.  This is the
form consumed by the CRT decomposition. -/
theorem deltaAdmissible_iff_forall_pAdm_mod (P : CuspParameters) (δ : ℕ) :
    P.deltaAdmissible δ ↔
      ∀ p ∈ P.modulusC.primeFactors,
        pAdm P p (δ % (p ^ (P.modulusC.factorization p))) := by
  rw [deltaAdmissible_iff_forall_pAdm]
  constructor
  · intro h p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ P.modulusC.factorization p := one_le_factorization_of_mem_primeFactors P hp
    have hj : P.gcdWQ.factorization p ≤ P.modulusC.factorization p :=
      factorization_gcdWQ_le P p hprime
    have hmod : δ ≡ δ % (p ^ (P.modulusC.factorization p)) [MOD p ^ (P.modulusC.factorization p)] :=
      (Nat.mod_modEq δ _).symm
    exact (pAdm_congr_mod P p δ (δ % (p ^ (P.modulusC.factorization p)))
      (P.modulusC.factorization p) h1 hj hmod).mp (h p hp)
  · intro h p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ P.modulusC.factorization p := one_le_factorization_of_mem_primeFactors P hp
    have hj : P.gcdWQ.factorization p ≤ P.modulusC.factorization p :=
      factorization_gcdWQ_le P p hprime
    have hmod : δ ≡ δ % (p ^ (P.modulusC.factorization p)) [MOD p ^ (P.modulusC.factorization p)] :=
      (Nat.mod_modEq δ _).symm
    exact (pAdm_congr_mod P p δ (δ % (p ^ (P.modulusC.factorization p)))
      (P.modulusC.factorization p) h1 hj hmod).mpr (h p hp)

/-!
## Blueprint step 7: the `j_p = 0` local shape

The `j_p = 0` branch needs the hypothesis of `norm_sum_range_compl_le`: the complement of the
local admissible set inside `range p` has at most one element.  This chunk proves that shape
for the actual predicate `pAdm`, assuming only that `p` is prime and does not divide
`P.gcdWQ`.  The hypothesis `p ∣ P.modulusC` is not needed, so the statements below are
slightly stronger than what `verify_chunk11_shape.py` scans, which restricts to the primes
dividing `P.modulusC`.

The mechanism is that with `p` not dividing `P.gcdWQ` the third clause of `pAdm` is vacuous,
and each coprimality clause can exclude at most one class.  Clause 1, when it is active,
excludes exactly `y = 0`.  Clause 2 can exclude at most one class, because `p ∤ u` makes
`γ + u y` vanish at most once modulo `p`.  If both clauses are active then
`p ∣ P.modulusOne` together with `p ∣ P.w` forces `p ∣ P.γ`, so clause 2 then excludes
`y = 0` as well and the two exclusions coincide.

Nothing here bounds an exponential sum; the bound itself is `norm_sum_range_compl_le`.  This
chunk discharges its cardinality hypothesis `((Finset.range p) \ B).card ≤ 1` for any
`Finset` that agrees with `pAdm` on `range p`; the containment hypothesis
`B ⊆ Finset.range p` is not supplied here.
-/

/-- If `p` is prime and does not divide `P.gcdWQ`, then `p` does not occur in the
factorisation of `P.gcdWQ`. -/
theorem factorization_gcdWQ_eq_zero_of_not_dvd (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) : P.gcdWQ.factorization p = 0 := by
  have hpos : P.gcdWQ ≠ 0 := ne_of_gt P.gcdWQ_pos
  by_contra hne
  have h1 : 1 ≤ P.gcdWQ.factorization p := by omega
  have hd : p ^ 1 ∣ P.gcdWQ :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp hpos).mpr h1
  rw [pow_one] at hd
  exact hnp hd

/-- With `p` not dividing `P.gcdWQ` the third clause of `pAdm` is vacuous. -/
theorem pAdm_third_of_not_dvd_gcdWQ (P : CuspParameters) (p δ : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) :
    (p : ℤ) ^ (P.gcdWQ.factorization p) ∣
      P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
  have h0 : P.gcdWQ.factorization p = 0 := factorization_gcdWQ_eq_zero_of_not_dvd P p hp hnp
  rw [h0, pow_zero]
  exact one_dvd _

/-- The mechanism behind the `j_p = 0` shape: if `p` divides both `P.modulusOne` and `P.w`
but does not divide `P.gcdWQ`, then `p` divides `P.γ`. -/
theorem dvd_gamma_of_dvd_modulusOne_of_dvd_w (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (hm1 : p ∣ P.modulusOne) (hw : p ∣ P.w) : p ∣ P.γ := by
  have hmul : p ∣ P.γ * P.qOverW := hm1
  rcases (Nat.Prime.dvd_mul hp).mp hmul with hg | hq
  · exact hg
  · exfalso
    have hgd : p ∣ Nat.gcd P.w P.qOverW := Nat.dvd_gcd hw hq
    exact hnp hgd

/-- A prime dividing `P.w` does not divide `P.u`. -/
theorem not_int_dvd_u_of_dvd_w (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hw : p ∣ P.w) : ¬ (p : ℤ) ∣ P.u := by
  intro hu
  have hnot : ¬ ((p : ℤ) ∣ P.u ∧ (p : ℤ) ∣ (P.w : ℤ)) :=
    (int_isCoprime_iff_forall_prime_not_dvd P.u (P.w : ℤ)).mp P.huw p hp
  exact hnot ⟨hu, (Int.ofNat_dvd).mpr hw⟩

/-- The `j_p = 0` shape: if `p` does not divide `P.gcdWQ`, then two classes below `p` that
both fail `pAdm` are equal. -/
theorem pAdm_eq_of_not_pAdm_of_lt (P : CuspParameters) (p y y' : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (hy : y < p) (hy' : y' < p)
    (h : ¬ pAdm P p y) (h' : ¬ pAdm P p y') : y = y' := by
  have hex : ∀ z : ℕ, ¬ pAdm P p z →
      (p ∣ P.modulusOne ∧ p ∣ z) ∨
        (p ∣ P.w ∧ (p : ℤ) ∣ (P.γ : ℤ) + P.u * (z : ℤ)) := by
    intro z hz
    have hz3 : (p : ℤ) ^ (P.gcdWQ.factorization p) ∣
        P.u - (z : ℤ) * ((P.γ : ℤ) + P.u * (z : ℤ)) :=
      pAdm_third_of_not_dvd_gcdWQ P p z hp hnp
    by_cases hc1 : p ∣ P.modulusOne → ¬ p ∣ z
    · right
      by_cases hc2 : p ∣ P.w → ¬ (p : ℤ) ∣ (P.γ : ℤ) + P.u * (z : ℤ)
      · exfalso
        unfold pAdm at hz
        exact hz ⟨hc1, hc2, hz3⟩
      · have hw : p ∣ P.w := by
          by_contra hnw
          exact hc2 (fun hw' => absurd hw' hnw)
        have hd : (p : ℤ) ∣ (P.γ : ℤ) + P.u * (z : ℤ) := by
          by_contra hnd
          exact hc2 (fun _ => hnd)
        exact ⟨hw, hd⟩
    · left
      have hm1 : p ∣ P.modulusOne := by
        by_contra hnm
        exact hc1 (fun hm => absurd hm hnm)
      have hz0 : p ∣ z := by
        by_contra hnz
        exact hc1 (fun _ => hnz)
      exact ⟨hm1, hz0⟩
  rcases hex y h with ⟨hm1, hy0⟩ | ⟨hw, hyu⟩
  · rcases hex y' h' with ⟨_, hy0'⟩ | ⟨hw', hy'u⟩
    · have hz0 : y = 0 := Nat.eq_zero_of_dvd_of_lt hy0 hy
      have hz0' : y' = 0 := Nat.eq_zero_of_dvd_of_lt hy0' hy'
      rw [hz0, hz0']
    · have hz0 : y = 0 := Nat.eq_zero_of_dvd_of_lt hy0 hy
      have hg : p ∣ P.γ := dvd_gamma_of_dvd_modulusOne_of_dvd_w P p hp hnp hm1 hw'
      have hpn : ¬ (p : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P p hp hw'
      have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hdu : (p : ℤ) ∣ P.u * (y' : ℤ) := by
        have heq : P.u * (y' : ℤ) =
            ((P.γ : ℤ) + P.u * (y' : ℤ)) - (P.γ : ℤ) := by ring
        rw [heq]
        exact dvd_sub hy'u ((Int.ofNat_dvd).mpr hg)
      rcases (Prime.dvd_mul hprime).mp hdu with hu | hyz
      · exact absurd hu hpn
      · have hy0' : p ∣ y' := (Int.ofNat_dvd).mp hyz
        have hz0' : y' = 0 := Nat.eq_zero_of_dvd_of_lt hy0' hy'
        rw [hz0, hz0']
  · rcases hex y' h' with ⟨hm1', hy0'⟩ | ⟨hw', hy'u⟩
    · have hz0' : y' = 0 := Nat.eq_zero_of_dvd_of_lt hy0' hy'
      have hg : p ∣ P.γ := dvd_gamma_of_dvd_modulusOne_of_dvd_w P p hp hnp hm1' hw
      have hpn : ¬ (p : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P p hp hw
      have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hdu : (p : ℤ) ∣ P.u * (y : ℤ) := by
        have heq : P.u * (y : ℤ) =
            ((P.γ : ℤ) + P.u * (y : ℤ)) - (P.γ : ℤ) := by ring
        rw [heq]
        exact dvd_sub hyu ((Int.ofNat_dvd).mpr hg)
      rcases (Prime.dvd_mul hprime).mp hdu with hu | hyz
      · exact absurd hu hpn
      · have hy0 : p ∣ y := (Int.ofNat_dvd).mp hyz
        have hz0 : y = 0 := Nat.eq_zero_of_dvd_of_lt hy0 hy
        rw [hz0, hz0']
    · have hpn : ¬ (p : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P p hp hw
      have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hd0 : (p : ℤ) ∣ ((P.γ : ℤ) + P.u * (y' : ℤ)) - ((P.γ : ℤ) + P.u * (y : ℤ)) :=
        dvd_sub hy'u hyu
      have heq : P.u * ((y' : ℤ) - (y : ℤ)) =
          ((P.γ : ℤ) + P.u * (y' : ℤ)) - ((P.γ : ℤ) + P.u * (y : ℤ)) := by ring
      rw [← heq] at hd0
      rcases (Prime.dvd_mul hprime).mp hd0 with hu | hdiff
      · exact absurd hu hpn
      · have hmod : (y : ℤ) ≡ (y' : ℤ) [ZMOD (p : ℤ)] :=
          (Int.modEq_iff_dvd).mpr hdiff
        have hmodN : y ≡ y' [MOD p] := (Int.natCast_modEq_iff).mp hmod
        exact Nat.ModEq.eq_of_lt_of_lt hmodN hy hy'

/-- The `j_p = 0` shape in the form consumed by `norm_sum_range_compl_le`: for any `Finset`
that agrees with `pAdm` on `range p`, the complement of that set inside `range p` has at
most one element. -/
theorem card_compl_le_one_of_pAdm (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (A : Finset ℕ)
    (hmem : ∀ y ∈ Finset.range p, y ∈ A ↔ pAdm P p y) :
    ((Finset.range p) \ A).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro y hy y' hy'
  have hy1 : y ∈ Finset.range p := (Finset.mem_sdiff.mp hy).1
  have hy2 : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hy1' : y' ∈ Finset.range p := (Finset.mem_sdiff.mp hy').1
  have hy2' : y' ∉ A := (Finset.mem_sdiff.mp hy').2
  have hnp1 : ¬ pAdm P p y := fun h1 => hy2 ((hmem y hy1).mpr h1)
  have hnp2 : ¬ pAdm P p y' := fun h2 => hy2' ((hmem y' hy1').mpr h2)
  exact pAdm_eq_of_not_pAdm_of_lt P p y y' hp hnp
    (Finset.mem_range.mp hy1) (Finset.mem_range.mp hy1') hnp1 hnp2

/-!
## Blueprint step 8: the `j_p = 0` local bound for the actual admissible set

The previous step discharges the cardinality hypothesis of `norm_sum_range_compl_le` for any
`Finset` that agrees with `pAdm` on `range p`.  This step supplies that `Finset`: `pAdmSet P p`
is `range p` filtered by `pAdm P p`.  With `p` prime and not dividing `P.gcdWQ` the complement
of `pAdmSet P p` inside `range p` has at most one element, so the exponential sum over
`pAdmSet P p` at modulus `p` is bounded by `gcd m p` with factor 1, and for every `k` with
`1 ≤ k` `norm_sum_lift_le` lifts this to modulus `p ^ k` with the bound `gcd n (p ^ k)`.

The predicate `pAdm P p` is also shown to depend on `δ` only through `δ % p` in this branch.
That is the ingredient needed to identify the lift of `pAdmSet P p` with the classes below
`p ^ k` satisfying `pAdm P p`; `sum_pAdmSetJ_lift_eq` at `j = 1` carries out that
identification, and the assembly over the primes of `c` is not carried out here.
-/

/-- The p-local admissible set: the classes below `p` satisfying `pAdm P p`. -/
noncomputable def pAdmSet (P : CuspParameters) (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range p).filter (pAdm P p)

/-- Membership in the p-local admissible set. -/
theorem mem_pAdmSet (P : CuspParameters) (p y : ℕ) :
    y ∈ pAdmSet P p ↔ y < p ∧ pAdm P p y := by
  classical
  unfold pAdmSet
  rw [Finset.mem_filter, Finset.mem_range]

/-- The p-local admissible set is contained in `range p`. -/
theorem pAdmSet_subset_range (P : CuspParameters) (p : ℕ) :
    pAdmSet P p ⊆ Finset.range p := by
  classical
  unfold pAdmSet
  exact Finset.filter_subset (pAdm P p) (Finset.range p)

/-- The `j_p = 0` shape for the actual admissible set: with `p` prime and not dividing
`P.gcdWQ`, the complement of `pAdmSet P p` inside `range p` has at most one element. -/
theorem card_compl_pAdmSet_le_one (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) :
    ((Finset.range p) \ pAdmSet P p).card ≤ 1 := by
  refine card_compl_le_one_of_pAdm P p hp hnp (pAdmSet P p) ?_
  intro y hy
  rw [mem_pAdmSet]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp hy, h⟩⟩

/-- The `j_p = 0` local bound at modulus `p` for the actual admissible set, with factor 1. -/
theorem norm_sum_pAdmSet_le (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (m : ℕ) :
    ‖∑ y ∈ pAdmSet P p, phase ((m : ℝ) * (y : ℝ) / (p : ℝ))‖ ≤ ((m.gcd p : ℕ) : ℝ) :=
  norm_sum_range_compl_le hp (pAdmSet P p) (pAdmSet_subset_range P p)
    (card_compl_pAdmSet_le_one P p hp hnp)

/-- With `p` prime and not dividing `P.gcdWQ`, the predicate `pAdm P p` depends on `δ` only
through `δ % p`. -/
theorem pAdm_iff_pAdm_mod (P : CuspParameters) (p δ : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) : pAdm P p δ ↔ pAdm P p (δ % p) := by
  have h0 : P.gcdWQ.factorization p = 0 :=
    factorization_gcdWQ_eq_zero_of_not_dvd P p hp hnp
  have hj : P.gcdWQ.factorization p ≤ 1 := by omega
  refine pAdm_congr_mod P p δ (δ % p) 1 le_rfl hj ?_
  rw [pow_one]
  exact (Nat.mod_modEq δ p).symm

/-- The `j_p = 0` local bound at modulus `p ^ k` for the lifts of the actual admissible set,
with factor 1. -/
theorem norm_sum_pAdmSet_lift_le (P : CuspParameters) (p k : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (hk : 1 ≤ k) (n : ℕ) :
    ‖∑ y ∈ pAdmSet P p, ∑ t ∈ Finset.range (p ^ (k - 1)),
        phase ((n : ℝ) * ((y + p * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖
      ≤ ((n.gcd (p ^ k) : ℕ) : ℝ) := by
  have h := norm_sum_lift_le hk (Nat.Prime.pos hp) (pAdmSet P p) n 1 zero_le_one
    (fun q => by
      have hq := norm_sum_pAdmSet_le P p hp hnp q
      simpa only [pow_one, one_mul] using hq)
  simpa only [pow_one, one_mul] using h

/-! ## Blueprint step 6b: the `p = 2` local bound -/

/-- The solutions of `z ^ 2 ≡ D` modulo `2 ^ J` that lie below `2 ^ (J - 1)`. -/
def sqSolHalf (J D : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (J - 1))).filter (fun z => (z * z) % 2 ^ J = D % 2 ^ J)

/-- Shifting by `2 ^ (J - 1)` does not change a square modulo `2 ^ J` once `2 ≤ J`, because
`2 ^ (2 * J - 2)` is then a multiple of `2 ^ J`. -/
theorem sq_add_pow_sq_mod_two {J a t : ℕ} (hJ : 2 ≤ J) :
    ((a + 2 ^ (J - 1) * t) * (a + 2 ^ (J - 1) * t)) % 2 ^ J = (a * a) % 2 ^ J := by
  have hJ1 : 2 ^ (J - 1) * 2 = 2 ^ J := by
    rw [← pow_succ]
    congr 1
    omega
  have hb2 : 2 ^ (J - 1) * 2 ^ (J - 1) = 2 ^ (2 * J - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hc : 2 ^ (2 * J - 2) = 2 ^ J * 2 ^ (J - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hsq : (a + 2 ^ (J - 1) * t) * (a + 2 ^ (J - 1) * t)
      = a * a + 2 ^ J * (a * t) + 2 ^ (2 * J - 2) * (t * t) := by
    calc (a + 2 ^ (J - 1) * t) * (a + 2 ^ (J - 1) * t)
        = a * a + (2 ^ (J - 1) * 2) * (a * t) + (2 ^ (J - 1) * 2 ^ (J - 1)) * (t * t) := by ring
      _ = a * a + 2 ^ J * (a * t) + 2 ^ (2 * J - 2) * (t * t) := by rw [hJ1, hb2]
  rw [hsq, hc]
  have hre : a * a + 2 ^ J * (a * t) + 2 ^ J * 2 ^ (J - 2) * (t * t)
      = a * a + 2 ^ J * (a * t + 2 ^ (J - 2) * (t * t)) := by ring
  rw [hre, Nat.add_mul_mod_self_left]

/-- For `2 ≤ J` the solution set of `z ^ 2 ≡ D` modulo `2 ^ J` is the disjoint union of
`sqSolHalf J D` and its translate by `2 ^ (J - 1)`, so a sum over the solution set is the
double sum over the half set and the two shifts. -/
theorem sum_sqSol_two_of_half {J D : ℕ} (hJ : 2 ≤ J) (g : ℕ → ℂ) :
    (∑ z ∈ sqSol 2 J D, g z)
      = ∑ z₀ ∈ sqSolHalf J D, ∑ t ∈ Finset.range 2, g (z₀ + 2 ^ (J - 1) * t) := by
  symm
  have hprod : (∑ z₀ ∈ sqSolHalf J D, ∑ t ∈ Finset.range 2, g (z₀ + 2 ^ (J - 1) * t))
      = ∑ x ∈ sqSolHalf J D ×ˢ Finset.range 2, g (x.1 + 2 ^ (J - 1) * x.2) :=
    (Finset.sum_product (sqSolHalf J D) (Finset.range 2)
      (fun x => g (x.1 + 2 ^ (J - 1) * x.2))).symm
  rw [hprod]
  refine Finset.sum_bij (fun x _ => x.1 + 2 ^ (J - 1) * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hz₀, ht⟩ := Finset.mem_product.mp hx
    have hz₀lt : x.1 < 2 ^ (J - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hz₀).1
    have hz₀sol : (x.1 * x.1) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hz₀).2
    have htlt : x.2 < 2 := Finset.mem_range.mp ht
    simp only [sqSol, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hc2 : 2 ^ J = 2 ^ (J - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      have hx2 : x.2 = 0 ∨ x.2 = 1 := by omega
      rcases hx2 with h | h
      · rw [h, mul_zero, add_zero, hc2]
        omega
      · rw [h, mul_one, hc2]
        omega
    · rw [sq_add_pow_sq_mod_two hJ, hz₀sol]
  · intro x₁ hx₁ x₂ hx₂ h
    obtain ⟨hz₁, ht₁⟩ := Finset.mem_product.mp hx₁
    obtain ⟨hz₂, ht₂⟩ := Finset.mem_product.mp hx₂
    have h1 : x₁.1 < 2 ^ (J - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
    have h2 : x₂.1 < 2 ^ (J - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
    have h3 : x₁.2 < 2 := Finset.mem_range.mp ht₁
    have h4 : x₂.2 < 2 := Finset.mem_range.mp ht₂
    have hc0 : 0 < 2 ^ (J - 1) := Nat.pow_pos (by norm_num)
    have h5 : x₁.2 = 0 ∨ x₁.2 = 1 := by omega
    have h6 : x₂.2 = 0 ∨ x₂.2 = 1 := by omega
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
    · rw [h5, h6] at h
      simp only [mul_zero, add_zero] at h
      exact Prod.ext (by omega) (by omega)
    · rw [h5, h6] at h
      simp only [mul_zero, add_zero, mul_one] at h
      omega
    · rw [h5, h6] at h
      simp only [mul_zero, add_zero, mul_one] at h
      omega
    · rw [h5, h6] at h
      simp only [mul_one] at h
      exact Prod.ext (by omega) (by omega)
  · intro z hz
    have hzlt : z < 2 ^ J := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    have hzsol : (z * z) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hz).2
    have hc0 : 0 < 2 ^ (J - 1) := Nat.pow_pos (by norm_num)
    refine ⟨(z % 2 ^ (J - 1), z / 2 ^ (J - 1)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [sqSolHalf, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt z hc0, ?_⟩
        have hsq : (z % 2 ^ (J - 1) * (z % 2 ^ (J - 1))) % 2 ^ J = (z * z) % 2 ^ J := by
          have h := sq_add_pow_sq_mod_two (a := z % 2 ^ (J - 1)) (t := z / 2 ^ (J - 1)) hJ
          rw [Nat.mod_add_div] at h
          rw [← h]
        rw [hsq, hzsol]
      · refine Finset.mem_range.mpr ?_
        have hc2 : 2 ^ J = 2 ^ (J - 1) * 2 := by
          rw [← pow_succ]
          congr 1
          omega
        exact Nat.div_lt_of_lt_mul (by rw [← hc2]; exact hzlt)
    · rw [Nat.mod_add_div]
  · intro x _
    rfl

/-- If `D` is odd and `2 ≤ J`, then at most two solutions of `z ^ 2 ≡ D` modulo `2 ^ J`
lie below `2 ^ (J - 1)`: any two distinct ones add up to `2 ^ (J - 1)`. -/
theorem card_sqSolHalf_le_two {J D : ℕ} (hJ : 2 ≤ J) (hD : ¬ 2 ∣ D) :
    (sqSolHalf J D).card ≤ 2 := by
  by_contra h
  have hlt : 2 < (sqSolHalf J D).card := Nat.lt_of_not_ge h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (sqSolHalf J D).card)
  have hodd : ∀ z ∈ sqSolHalf J D, ¬ 2 ∣ z := by
    intro z hz h2z
    have hzsol : (z * z) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hz).2
    have hmod2 : (z * z) % 2 = D % 2 :=
      Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hzsol
    have hD2 : D % 2 ≠ 0 := fun h => hD (Nat.dvd_of_mod_eq_zero h)
    have hzz : 2 ∣ z * z := dvd_mul_of_dvd_left h2z z
    have hzz0 : (z * z) % 2 = 0 := Nat.mod_eq_zero_of_dvd hzz
    rw [hmod2] at hzz0
    exact hD2 hzz0
  have hpair : ∀ x ∈ sqSolHalf J D, ∀ y ∈ sqSolHalf J D, x < y → x + y = 2 ^ (J - 1) := by
    intro x hx y hy hxy
    have hxlt : x < 2 ^ (J - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt : y < 2 ^ (J - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hxsol : (x * x) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hx).2
    have hysol : (y * y) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hy).2
    have hxodd : ¬ 2 ∣ x := hodd x hx
    have hyodd : ¬ 2 ∣ y := hodd y hy
    have hdvd : 2 ^ J ∣ (y - x) * (y + x) := by
      have hmod : Nat.ModEq (2 ^ J) (y * y) (x * x) := hysol.trans hxsol.symm
      have hZ : ((2 ^ J : ℕ) : ℤ) ∣ ((y * y : ℕ) : ℤ) - ((x * x : ℕ) : ℤ) :=
        Nat.modEq_iff_dvd.mp hmod.symm
      have heq : ((y - x : ℕ) : ℤ) * ((y + x : ℕ) : ℤ)
          = ((y * y : ℕ) : ℤ) - ((x * x : ℕ) : ℤ) := by
        zify [le_of_lt hxy]
        ring
      have hZ' : ((2 ^ J : ℕ) : ℤ) ∣ ((y - x : ℕ) : ℤ) * ((y + x : ℕ) : ℤ) := by
        rw [heq]
        exact hZ
      have hZ'' : ((2 ^ J : ℕ) : ℤ) ∣ (((y - x) * (y + x) : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact hZ'
      exact Int.ofNat_dvd.mp hZ''
    have hx1 : x % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) hxodd
      · exact h
    have hy1 : y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) hyodd
      · exact h
    have hd2 : 2 ∣ y - x := by omega
    have hs2 : 2 ∣ y + x := by omega
    obtain ⟨d', hd'⟩ := hd2
    obtain ⟨s', hs'⟩ := hs2
    have hJ2 : 2 ^ J = 2 ^ 2 * 2 ^ (J - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hprod : (y - x) * (y + x) = 2 ^ 2 * (d' * s') := by
      rw [hd', hs']
      ring
    rw [hprod, hJ2] at hdvd
    have hdvd' : 2 ^ (J - 2) ∣ d' * s' :=
      (mul_dvd_mul_iff_left (by norm_num)).mp hdvd
    have hds : d' + s' = y := by omega
    have hnot : ¬ (2 ∣ d' ∧ 2 ∣ s') := by
      rintro ⟨h1, h2⟩
      have h3 : 2 ∣ d' + s' := dvd_add h1 h2
      rw [hds] at h3
      exact hyodd h3
    have hJ1 : 2 ^ (J - 1) = 2 * 2 ^ (J - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have hc2 : 2 ^ (J - 1) * 2 = 2 ^ J := by
      rw [← pow_succ]
      congr 1
      omega
    by_cases hd'2 : 2 ∣ d'
    · have hs'2 : ¬ 2 ∣ s' := fun h => hnot ⟨hd'2, h⟩
      have h1 : 2 ^ (J - 2) ∣ d' := pow_dvd_of_dvd_mul_of_not_dvd Nat.prime_two hdvd' hs'2
      have h2 : 2 ^ (J - 1) ∣ y - x := by
        rw [hJ1, hd']
        exact mul_dvd_mul_left 2 h1
      have hlt' : y - x < 2 ^ (J - 1) := by omega
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt h2 hlt'
      omega
    · have h1 : 2 ^ (J - 2) ∣ s' := by
        have hcomm : 2 ^ (J - 2) ∣ s' * d' := by
          rw [mul_comm]
          exact hdvd'
        exact pow_dvd_of_dvd_mul_of_not_dvd Nat.prime_two hcomm hd'2
      have h2 : 2 ^ (J - 1) ∣ y + x := by
        rw [hJ1, hs']
        exact mul_dvd_mul_left 2 h1
      have hlt' : y + x < 2 ^ J := by omega
      obtain ⟨k, hk⟩ := h2
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | hp
        · rw [h0, mul_zero] at hk
          omega
        · exact hp
      have hklt : k < 2 := by
        have h3 : 2 ^ (J - 1) * k < 2 ^ (J - 1) * 2 := by
          calc 2 ^ (J - 1) * k = y + x := hk.symm
            _ < 2 ^ J := hlt'
            _ = 2 ^ (J - 1) * 2 := hc2.symm
        exact (Nat.mul_lt_mul_left (Nat.pow_pos (by norm_num))).mp h3
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      omega
  have key : ∀ b ∈ sqSolHalf J D, b = a ∨ b = 2 ^ (J - 1) - a := by
    intro b hb
    by_cases hab : b = a
    · exact Or.inl hab
    · rcases lt_or_gt_of_ne hab with h1 | h2
      · have h3 := hpair b hb a ha h1
        exact Or.inr (by omega)
      · have h3 := hpair a ha b hb h2
        exact Or.inr (by omega)
  have hsub : sqSolHalf J D ⊆ ({a, 2 ^ (J - 1) - a} : Finset ℕ) := by
    intro b hb
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact key b hb
  have hcard : (sqSolHalf J D).card ≤ ({a, 2 ^ (J - 1) - a} : Finset ℕ).card :=
    Finset.card_le_card hsub
  have hcard2 : ({a, 2 ^ (J - 1) - a} : Finset ℕ).card ≤ 2 := by
    have h1 := Finset.card_insert_le a ({2 ^ (J - 1) - a} : Finset ℕ)
    rw [Finset.card_singleton] at h1
    omega
  omega

/-- If `4` does not divide `D` but `2` does, and `2 ≤ J`, then `z ^ 2 ≡ D` modulo `2 ^ J`
has no solution: an even square is divisible by `4`, and an odd square is not divisible
by `2` at all. -/
theorem sqSol_two_eq_empty_of_dvd_two {J D : ℕ} (hJ : 2 ≤ J) (hD2 : 2 ∣ D) (hD4 : ¬ 4 ∣ D) :
    sqSol 2 J D = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hzsol : (z * z) % 2 ^ J = D % 2 ^ J := (Finset.mem_filter.mp hz).2
  have hmod : Nat.ModEq (2 ^ J) (z * z) D := hzsol
  have hmod2 : (z * z) % 2 = D % 2 :=
    Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hmod
  have hD2' : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hD2
  have hzz : 2 ∣ z * z := by
    have h0 : (z * z) % 2 = 0 := by rw [hmod2, hD2']
    exact Nat.dvd_of_mod_eq_zero h0
  have hz2 : 2 ∣ z := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hzz with h | h <;> exact h
  have hzz4 : 4 ∣ z * z := by
    obtain ⟨w, hw⟩ := hz2
    refine ⟨w * w, by rw [hw]; ring⟩
  have h4 : 4 ∣ 2 ^ J := by
    have hp : 2 ^ 2 ∣ 2 ^ J := Nat.pow_dvd_pow 2 hJ
    have he : 2 ^ 2 = 4 := by norm_num
    rwa [he] at hp
  have hmod4 : (z * z) % 4 = D % 4 := Nat.ModEq.of_dvd h4 hmod
  have hzz4' : (z * z) % 4 = 0 := Nat.mod_eq_zero_of_dvd hzz4
  rw [hzz4'] at hmod4
  exact hD4 (Nat.dvd_of_mod_eq_zero hmod4.symm)

/-- The `p = 2` local bound: if `4` does not divide `D`, then for every exponent `J` the
exponential sum over the solutions of `z ^ 2 ≡ D` modulo `2 ^ J` is bounded by
`2 * gcd m (2 ^ J)`.  This is the `p = 2` counterpart of `norm_sum_sqSol_le`, which carries
`p ≠ 2`.  The hypothesis `¬ 4 ∣ D` is discharged for the discriminant of the `p = 2`
substitution `z = u * δ + γ₁` by `not_four_dvd_discTwo`, because `D = γ₁ ^ 2 + u ^ 2` with `u`
odd is `1` or `2` modulo `4`.  Whether the bound also holds without that hypothesis was not established here. -/
theorem norm_sum_sqSol_le_two {D J m : ℕ} (hD : ¬ 4 ∣ D) :
    ‖∑ z ∈ sqSol 2 J D, phase ((m : ℝ) * (z : ℝ) / ((2 ^ J : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (2 ^ J) : ℕ) : ℝ) := by
  by_cases hJ0 : J = 0
  · subst hJ0
    have hS : sqSol 2 0 D = {0} := by
      ext z
      simp only [sqSol, Finset.mem_filter, Finset.mem_range, pow_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, _⟩
        omega
      · rintro rfl
        refine ⟨by omega, by omega⟩
    rw [hS, Finset.sum_singleton]
    have harg : (m : ℝ) * ((0 : ℕ) : ℝ) / (((2 ^ 0 : ℕ) : ℝ)) = 0 := by simp
    rw [harg, norm_phase 0]
    have hg : m.gcd (2 ^ 0) = 1 := by rw [pow_zero, Nat.gcd_one_right]
    rw [hg]
    norm_num
  · by_cases hJ1 : J = 1
    · subst hJ1
      have hsub : sqSol 2 1 D ⊆ Finset.range (2 ^ 1) := by
        unfold sqSol
        exact Finset.filter_subset _ _
      have hcard : (sqSol 2 1 D).card ≤ 2 := by
        calc (sqSol 2 1 D).card ≤ (Finset.range (2 ^ 1)).card := Finset.card_le_card hsub
          _ = 2 := by simp
      calc ‖∑ z ∈ sqSol 2 1 D, phase ((m : ℝ) * (z : ℝ) / ((2 ^ 1 : ℕ) : ℝ))‖
          ≤ ∑ z ∈ sqSol 2 1 D, ‖phase ((m : ℝ) * (z : ℝ) / ((2 ^ 1 : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ _z ∈ sqSol 2 1 D, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun z _ => norm_phase _)
        _ = ((sqSol 2 1 D).card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hcard
        _ ≤ 2 * ((m.gcd (2 ^ 1) : ℕ) : ℝ) :=
            two_le_two_mul_gcd (m := m) (n := 2 ^ 1) (Nat.pow_pos (by norm_num))
    · have hJ2 : 2 ≤ J := by omega
      by_cases hD2 : 2 ∣ D
      · have hS : sqSol 2 J D = ∅ := sqSol_two_eq_empty_of_dvd_two hJ2 hD2 hD
        rw [hS, Finset.sum_empty, norm_zero]
        have h1 := one_le_two_mul_gcd (m := m) (n := 2 ^ J) (Nat.pow_pos (by norm_num))
        linarith
      · have hcard : (sqSolHalf J D).card ≤ 2 := card_sqSolHalf_le_two hJ2 hD2
        rw [sum_sqSol_two_of_half hJ2
          (fun z => phase ((m : ℝ) * (z : ℝ) / ((2 ^ J : ℕ) : ℝ)))]
        have hinner : ∀ z₀ ∈ sqSolHalf J D,
            (∑ t ∈ Finset.range 2,
              phase ((m : ℝ) * ((z₀ + 2 ^ (J - 1) * t : ℕ) : ℝ) / ((2 ^ J : ℕ) : ℝ)))
              = if 2 ∣ m then
                  ((2 : ℕ) : ℂ) * phase ((m : ℝ) * (z₀ : ℝ) / ((2 ^ J : ℕ) : ℝ))
                else 0 := by
          intro z₀ _
          have hconv : ∀ t ∈ Finset.range 2,
              phase ((m : ℝ) * ((z₀ + 2 ^ (J - 1) * t : ℕ) : ℝ) / ((2 ^ J : ℕ) : ℝ))
                = phase ((m : ℝ) * ((z₀ : ℝ) + ((2 ^ (J - 1) : ℕ) : ℝ) * (t : ℝ))
                    / ((2 ^ J : ℕ) : ℝ)) := by
            intro t _
            congr 1
            push_cast
            ring
          rw [Finset.sum_congr rfl hconv]
          have hc2 : 2 ^ (J - 1) * 2 = 2 ^ J := by
            rw [← pow_succ]
            congr 1
            omega
          rw [sum_phase_coset (Nat.pow_pos (by norm_num)) (by norm_num) hc2]
        rw [Finset.sum_congr rfl hinner]
        by_cases hm2 : 2 ∣ m
        · simp only [hm2, ↓reduceIte]
          rw [← Finset.mul_sum, norm_mul, Complex.norm_natCast]
          have hsum : ‖∑ z₀ ∈ sqSolHalf J D,
              phase ((m : ℝ) * (z₀ : ℝ) / ((2 ^ J : ℕ) : ℝ))‖
              ≤ ((sqSolHalf J D).card : ℝ) := by
            calc ‖∑ z₀ ∈ sqSolHalf J D, phase ((m : ℝ) * (z₀ : ℝ) / ((2 ^ J : ℕ) : ℝ))‖
                ≤ ∑ z₀ ∈ sqSolHalf J D, ‖phase ((m : ℝ) * (z₀ : ℝ) / ((2 ^ J : ℕ) : ℝ))‖ :=
                  norm_sum_le _ _
              _ = ∑ _z₀ ∈ sqSolHalf J D, (1 : ℝ) := by
                  refine Finset.sum_congr rfl (fun z₀ _ => norm_phase _)
              _ = ((sqSolHalf J D).card : ℝ) := by simp
          have hcardR : ((sqSolHalf J D).card : ℝ) ≤ 2 := by exact_mod_cast hcard
          have hgcd : (2 : ℝ) ≤ ((m.gcd (2 ^ J) : ℕ) : ℝ) := by
            have h1 : 2 ∣ m.gcd (2 ^ J) := Nat.dvd_gcd hm2 (dvd_pow_self 2 (by omega))
            have hpos : 0 < m.gcd (2 ^ J) := gcd_pos_of_pos_right' (Nat.pow_pos (by norm_num))
            obtain ⟨k, hk⟩ := h1
            have h2 : 2 ≤ m.gcd (2 ^ J) := by
              rcases Nat.eq_zero_or_pos k with h0 | hp
              · rw [h0, mul_zero] at hk
                omega
              · rw [hk]
                omega
            exact_mod_cast h2
          linarith
        · simp only [hm2, ↓reduceIte, Finset.sum_const_zero, norm_zero]
          have h1 := one_le_two_mul_gcd (m := m) (n := 2 ^ J) (Nat.pow_pos (by norm_num))
          linarith

/-!
## Blueprint step 8: the `j_p ≥ 1` bridge at odd primes

This chunk connects the prime-local predicate `pAdm` with the quadratic solution set
`sqSolCond`, which is the missing link of the `j_p ≥ 1` branch of the corrected zero-frequency
bound.  Throughout `p` is an odd prime and `j = P.gcdWQ.factorization p ≥ 1`, so that `p`
divides both `P.w` and `P.modulusOne` and does not divide `P.u`.

The substitution is `z = 2 * u * δ + γ` modulo `p ^ j`, with discriminant
`D = γ ^ 2 + 4 * u ^ 2`.  The identity

  (2 * u * δ + γ) ^ 2 - (γ ^ 2 + 4 * u ^ 2) = -4 * u * (u - δ * (γ + u * δ))

turns the third clause of `pAdm` into `z ^ 2 ≡ D`, and the first two clauses into
`¬ p ∣ z - γ` and `¬ p ∣ z + γ`.  The multiplier `2 * u` is a unit modulo `p ^ j`, so the
substitution is a bijection of `range (p ^ j)`, and the frequency `m` is transported to the
frequency `m'` with `p ^ j ∣ m - 2 * u * m'`, which preserves the gcd with `p ^ j`.

What is proved here: the biconditional `pAdm P p δ ↔ oddSub P p j δ ∈ sqSolCond p j (discOdd P) P.γ`,
the bijection statement, the transport of the exponential sum, the local bound
`2 * gcd m (p ^ j)` for the actual p-local admissible set, and its lift to modulus `p ^ k`
for `k ≥ j` as a double sum over the lifts of the classes below `p ^ j`.

What is not proved here: the assembly over the primes of `c`.  That double sum is identified
with the classes below `p ^ k` satisfying `pAdm P p` by `sum_pAdmSetJ_lift_eq`.
-/

/-- The residue of `2 * P.u` modulo `p ^ j`, the multiplier of the odd-prime substitution. -/
def oddMul (P : CuspParameters) (p j : ℕ) : ℕ :=
  ((2 * P.u) % ((p ^ j : ℕ) : ℤ)).toNat

/-- The odd-prime substitution `z = 2 * u * δ + γ`, taken modulo `p ^ j`. -/
def oddSub (P : CuspParameters) (p j δ : ℕ) : ℕ :=
  (oddMul P p j * δ + P.γ) % (p ^ j)

/-- The discriminant `γ ^ 2 + 4 * u ^ 2` of the odd-prime substitution. -/
def discOdd (P : CuspParameters) : ℕ :=
  P.γ ^ 2 + 4 * P.u.natAbs ^ 2

/-- The p-local admissible set at modulus `p ^ j`: the classes below `p ^ j` satisfying
`pAdm P p`. -/
noncomputable def pAdmSetJ (P : CuspParameters) (p j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (p ^ j)).filter (pAdm P p)

/-- Membership in the p-local admissible set at modulus `p ^ j`. -/
theorem mem_pAdmSetJ (P : CuspParameters) (p j y : ℕ) :
    y ∈ pAdmSetJ P p j ↔ y < p ^ j ∧ pAdm P p y := by
  classical
  unfold pAdmSetJ
  rw [Finset.mem_filter, Finset.mem_range]

/-- The p-local admissible set at modulus `p ^ j` is contained in `range (p ^ j)`. -/
theorem pAdmSetJ_subset_range (P : CuspParameters) (p j : ℕ) :
    pAdmSetJ P p j ⊆ Finset.range (p ^ j) := by
  classical
  unfold pAdmSetJ
  exact Finset.filter_subset (pAdm P p) (Finset.range (p ^ j))

/-- Cancellation of a factor not divisible by `p`, at the prime-power level, over the
integers.  The proof goes through `natAbs` and the natural-number lemma
`pow_dvd_of_dvd_mul_of_not_dvd`. -/
theorem int_pow_dvd_mul_iff_of_not_dvd {p : ℕ} (hp : p.Prime) {a x : ℤ} {j : ℕ}
    (ha : ¬ (p : ℤ) ∣ a) : ((p : ℤ) ^ j ∣ a * x) ↔ ((p : ℤ) ^ j ∣ x) := by
  constructor
  · intro h
    have h1 : ((p ^ j : ℕ) : ℤ) ∣ a * x := by
      rw [Int.natCast_pow]
      exact h
    have h2 : p ^ j ∣ (a * x).natAbs := (Int.natCast_dvd).mp h1
    rw [Int.natAbs_mul] at h2
    have hna : ¬ p ∣ a.natAbs := fun h3 => ha ((Int.natCast_dvd).mpr h3)
    rw [mul_comm] at h2
    have h3 : p ^ j ∣ x.natAbs := pow_dvd_of_dvd_mul_of_not_dvd hp h2 hna
    have h4 : ((p ^ j : ℕ) : ℤ) ∣ x := (Int.natCast_dvd).mpr h3
    rwa [Int.natCast_pow] at h4
  · intro h
    exact dvd_mul_of_dvd_right h a

/-- An odd prime does not divide `2` in the integers. -/
theorem not_int_dvd_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ (2 : ℤ) := by
  intro h
  have h3 : p ∣ (2 : ℤ).natAbs := (Int.natCast_dvd).mp h
  have h4 : (2 : ℤ).natAbs = 2 := by decide
  rw [h4] at h3
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
  have hge : 2 ≤ p := hp.two_le
  exact hp2 (by omega)

/-- With `1 ≤ P.gcdWQ.factorization p` the prime `p` divides both `P.w` and `P.modulusOne`. -/
theorem p_dvd_w_and_modulusOne_of_factorization_pos (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hj : 1 ≤ P.gcdWQ.factorization p) : p ∣ P.w ∧ p ∣ P.modulusOne := by
  have hpos : P.gcdWQ ≠ 0 := ne_of_gt P.gcdWQ_pos
  have hd : p ^ 1 ∣ P.gcdWQ :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp hpos).mpr hj
  rw [pow_one] at hd
  have hw : p ∣ P.w := hd.trans (Nat.gcd_dvd_left P.w P.qOverW)
  have hq : p ∣ P.qOverW := hd.trans (Nat.gcd_dvd_right P.w P.qOverW)
  exact ⟨hw, dvd_mul_of_dvd_right hq P.γ⟩

/-- With `1 ≤ P.gcdWQ.factorization p` and `p ≠ 2`, the integer `2 * P.u` is not divisible
by `p`. -/
theorem not_int_dvd_two_u_of_factorization_pos (P : CuspParameters) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hj : 1 ≤ P.gcdWQ.factorization p) : ¬ (p : ℤ) ∣ 2 * P.u := by
  intro h
  have hw : p ∣ P.w := (p_dvd_w_and_modulusOne_of_factorization_pos P p hp hj).1
  have hu : ¬ (p : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P p hp hw
  have h1 : (p : ℤ) ^ 1 ∣ P.u * 2 := by
    rw [pow_one, mul_comm]
    exact h
  have h2 : (p : ℤ) ^ 1 ∣ (2 : ℤ) := (int_pow_dvd_mul_iff_of_not_dvd hp hu).mp h1
  rw [pow_one] at h2
  exact not_int_dvd_two_of_ne_two hp hp2 h2

/-- A congruence modulo a multiple descends to the divisor, over the integers. -/
theorem int_modEq_of_dvd {n m a b : ℤ} (h : m ∣ n) (h' : a ≡ b [ZMOD n]) : a ≡ b [ZMOD m] := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).mp h'
  obtain ⟨l, hl⟩ := h
  refine (Int.modEq_iff_dvd).mpr ⟨k * l, ?_⟩
  rw [hk, hl]
  ring

/-- The residue of `2 * P.u` modulo `p ^ j` lies below `p ^ j`. -/
theorem oddMul_lt (P : CuspParameters) (p j : ℕ) (hn : 0 < p ^ j) :
    oddMul P p j < p ^ j := by
  unfold oddMul
  have hnZ : (0 : ℤ) < ((p ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  have h0 : (0 : ℤ) ≤ 2 * P.u % ((p ^ j : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hnZ)
  have h1 : 2 * P.u % ((p ^ j : ℕ) : ℤ) < ((p ^ j : ℕ) : ℤ) := Int.emod_lt_of_pos _ hnZ
  have h2 : ((2 * P.u % ((p ^ j : ℕ) : ℤ)).toNat : ℤ) = 2 * P.u % ((p ^ j : ℕ) : ℤ) :=
    Int.toNat_of_nonneg h0
  have h3 : ((2 * P.u % ((p ^ j : ℕ) : ℤ)).toNat : ℤ) < ((p ^ j : ℕ) : ℤ) := by
    rw [h2]
    exact h1
  exact (Int.ofNat_lt).mp h3

/-- The residue of `2 * P.u` modulo `p ^ j`, read back in the integers. -/
theorem oddMul_int_eq (P : CuspParameters) (p j : ℕ) (hn : 0 < p ^ j) :
    ((oddMul P p j : ℕ) : ℤ) = 2 * P.u % ((p ^ j : ℕ) : ℤ) := by
  unfold oddMul
  have hnZ : (0 : ℤ) < ((p ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))

/-- The residue of `2 * P.u` modulo `p ^ j` is congruent to `2 * P.u`. -/
theorem oddMul_int_modEq (P : CuspParameters) (p j : ℕ) (hn : 0 < p ^ j) :
    ((oddMul P p j : ℕ) : ℤ) ≡ 2 * P.u [ZMOD ((p ^ j : ℕ) : ℤ)] := by
  rw [oddMul_int_eq P p j hn]
  exact Int.mod_modEq (2 * P.u) ((p ^ j : ℕ) : ℤ)

/-- The substitution value lies below `p ^ j`. -/
theorem oddSub_lt (P : CuspParameters) (p j δ : ℕ) (hn : 0 < p ^ j) :
    oddSub P p j δ < p ^ j := by
  unfold oddSub
  exact Nat.mod_lt _ hn

/-- The substitution congruence: `oddSub P p j δ` is the residue of `2 * u * δ + γ`. -/
theorem oddSub_int_modEq (P : CuspParameters) (p j δ : ℕ) (hn : 0 < p ^ j) :
    ((oddSub P p j δ : ℕ) : ℤ) ≡ 2 * P.u * (δ : ℤ) + (P.γ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
  unfold oddSub
  have h1 : ((oddMul P p j * δ + P.γ) % (p ^ j) : ℕ) ≡ oddMul P p j * δ + P.γ [MOD p ^ j] :=
    Nat.mod_modEq _ _
  have h1Z : (((oddMul P p j * δ + P.γ) % (p ^ j) : ℕ) : ℤ)
      ≡ ((oddMul P p j * δ + P.γ : ℕ) : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    (Int.natCast_modEq_iff).mpr h1
  have h2 : ((oddMul P p j * δ + P.γ : ℕ) : ℤ)
      = ((oddMul P p j : ℕ) : ℤ) * (δ : ℤ) + (P.γ : ℤ) := by
    push_cast
    ring
  have h3 : ((oddMul P p j : ℕ) : ℤ) * (δ : ℤ) ≡ 2 * P.u * (δ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    (oddMul_int_modEq P p j hn).mul (Int.ModEq.refl (δ : ℤ))
  have h4 : ((oddMul P p j : ℕ) : ℤ) * (δ : ℤ) + (P.γ : ℤ)
      ≡ 2 * P.u * (δ : ℤ) + (P.γ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    h3.add (Int.ModEq.refl (P.γ : ℤ))
  rw [h2] at h1Z
  exact h1Z.trans h4

/-- The substitution is injective on `range (p ^ j)` when `2 * P.u` is not divisible by `p`. -/
theorem oddSub_injOn (P : CuspParameters) (p j : ℕ) (hp : p.Prime)
    (hju : ¬ (p : ℤ) ∣ 2 * P.u) (hn : 0 < p ^ j) :
    Set.InjOn (oddSub P p j) (Finset.range (p ^ j)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h
  have h1 : ((oddSub P p j δ₁ : ℕ) : ℤ) ≡ ((oddSub P p j δ₂ : ℕ) : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
    rw [h]
  have ha := oddSub_int_modEq P p j δ₁ hn
  have hb := oddSub_int_modEq P p j δ₂ hn
  have h2 : 2 * P.u * (δ₁ : ℤ) + (P.γ : ℤ)
      ≡ 2 * P.u * (δ₂ : ℤ) + (P.γ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    (ha.symm.trans h1).trans hb
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp h2
  have h3 : ((p ^ j : ℕ) : ℤ) ∣ 2 * P.u * ((δ₂ : ℤ) - (δ₁ : ℤ)) := by
    refine ⟨c, ?_⟩
    have hc' : (2 * P.u * (δ₂ : ℤ) + (P.γ : ℤ)) - (2 * P.u * (δ₁ : ℤ) + (P.γ : ℤ))
        = ((p ^ j : ℕ) : ℤ) * c := hc
    calc 2 * P.u * ((δ₂ : ℤ) - (δ₁ : ℤ))
        = (2 * P.u * (δ₂ : ℤ) + (P.γ : ℤ)) - (2 * P.u * (δ₁ : ℤ) + (P.γ : ℤ)) := by ring
      _ = ((p ^ j : ℕ) : ℤ) * c := hc'
  have h4 : (p : ℤ) ^ j ∣ 2 * P.u * ((δ₂ : ℤ) - (δ₁ : ℤ)) := by
    rwa [Int.natCast_pow] at h3
  have h5 : (p : ℤ) ^ j ∣ (δ₂ : ℤ) - (δ₁ : ℤ) :=
    (int_pow_dvd_mul_iff_of_not_dvd hp hju).mp h4
  have h6 : ((p ^ j : ℕ) : ℤ) ∣ (δ₂ : ℤ) - (δ₁ : ℤ) := by
    rwa [Int.natCast_pow]
  have h7 : δ₁ ≡ δ₂ [MOD p ^ j] := (Nat.modEq_iff_dvd).mpr h6
  exact Nat.ModEq.eq_of_lt_of_lt h7 (Finset.mem_range.mp hδ₁) (Finset.mem_range.mp hδ₂)

/-- The substitution is injective on the p-local admissible set. -/
theorem oddSub_injOn_pAdmSetJ (P : CuspParameters) (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    Set.InjOn (oddSub P p j) (pAdmSetJ P p j) := by
  have hj' : 1 ≤ P.gcdWQ.factorization p := by omega
  have hju : ¬ (p : ℤ) ∣ 2 * P.u := not_int_dvd_two_u_of_factorization_pos P p hp hp2 hj'
  have hn : 0 < p ^ j := Nat.pow_pos hp.pos
  intro δ₁ h₁ δ₂ h₂ h
  have h1 : δ₁ < p ^ j := ((mem_pAdmSetJ P p j δ₁).mp h₁).1
  have h2 : δ₂ < p ^ j := ((mem_pAdmSetJ P p j δ₂).mp h₂).1
  exact oddSub_injOn P p j hp hju hn (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr h2)) h

/-- The discriminant, read back in the integers. -/
theorem discOdd_int (P : CuspParameters) :
    ((discOdd P : ℕ) : ℤ) = (P.γ : ℤ) ^ 2 + 4 * P.u ^ 2 := by
  unfold discOdd
  push_cast
  rw [sq_abs]

/-- The completing-the-square identity in the shape produced by the third clause of `pAdm`. -/
theorem odd_completing_square_pAdm (u g d : ℤ) :
    (2 * u * d + g) ^ 2 - (g ^ 2 + 4 * u ^ 2) = -4 * u * (u - d * (g + u * d)) := by
  ring

/-- Membership in `sqSolCond`, spelled out. -/
theorem sqSolCond_mem_iff (p J D γ z : ℕ) :
    z ∈ sqSolCond p J D γ ↔
      z < p ^ J ∧ (z * z) % p ^ J = D % p ^ J ∧
        ¬ (p : ℤ) ∣ (z : ℤ) - (γ : ℤ) ∧ ¬ (p : ℤ) ∣ (z : ℤ) + (γ : ℤ) := by
  unfold sqSolCond
  rw [Finset.mem_filter, Finset.mem_range]

/-- From the square congruence to divisibility in the integers. -/
theorem int_dvd_of_sq_mod_eq {n z D : ℕ} (h : (z * z) % n = D % n) :
    ((n : ℕ) : ℤ) ∣ (D : ℤ) - (z : ℤ) ^ 2 := by
  have h' : ((n : ℕ) : ℤ) ∣ (D : ℤ) - ((z * z : ℕ) : ℤ) := (Nat.modEq_iff_dvd).mp h
  have heq : ((z * z : ℕ) : ℤ) = (z : ℤ) ^ 2 := by
    push_cast
    ring
  rwa [heq] at h'

/-- From divisibility in the integers to the square congruence. -/
theorem sq_mod_eq_of_int_dvd {n z D : ℕ} (h : ((n : ℕ) : ℤ) ∣ (D : ℤ) - (z : ℤ) ^ 2) :
    (z * z) % n = D % n := by
  have heq : ((z * z : ℕ) : ℤ) = (z : ℤ) ^ 2 := by
    push_cast
    ring
  have h' : ((n : ℕ) : ℤ) ∣ (D : ℤ) - ((z * z : ℕ) : ℤ) := by
    rwa [heq]
  exact (Nat.modEq_iff_dvd).mpr h'

/-- The bridge: with `p` an odd prime and `j = P.gcdWQ.factorization p ≥ 1`, the predicate
`pAdm P p` holds exactly when the substituted class `oddSub P p j δ` lies in
`sqSolCond p j (discOdd P) P.γ`.  No bound on `δ` is needed. -/
theorem pAdm_iff_mem_sqSolCond (P : CuspParameters) (p j δ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    pAdm P p δ ↔ oddSub P p j δ ∈ sqSolCond p j (discOdd P) P.γ := by
  have hn : 0 < p ^ j := Nat.pow_pos hp.pos
  have hj' : 1 ≤ P.gcdWQ.factorization p := by omega
  have hstruc := p_dvd_w_and_modulusOne_of_factorization_pos P p hp hj'
  have hw : p ∣ P.w := hstruc.1
  have hm1 : p ∣ P.modulusOne := hstruc.2
  have hju : ¬ (p : ℤ) ∣ 2 * P.u := not_int_dvd_two_u_of_factorization_pos P p hp hp2 hj'
  have hpn : p ∣ p ^ j := by
    have h1 : p ^ 1 ∣ p ^ j := Nat.pow_dvd_pow p hj
    rwa [pow_one] at h1
  have hpnZ : ((p : ℕ) : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hpn
  have hz : ((oddSub P p j δ : ℕ) : ℤ) ≡ 2 * P.u * (δ : ℤ) + (P.γ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    oddSub_int_modEq P p j δ hn
  have hzp : ((oddSub P p j δ : ℕ) : ℤ) ≡ 2 * P.u * (δ : ℤ) + (P.γ : ℤ) [ZMOD (p : ℤ)] :=
    int_modEq_of_dvd hpnZ hz
  have hzn : oddSub P p j δ < p ^ j := oddSub_lt P p j δ hn
  constructor
  · intro h
    unfold pAdm at h
    obtain ⟨hA, hB, hC⟩ := h
    have hC' : (p : ℤ) ^ j ∣ P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
      rw [hjp]
      exact hC
    rw [sqSolCond_mem_iff]
    refine ⟨hzn, ?_, ?_, ?_⟩
    · have hsq : ((oddSub P p j δ : ℕ) : ℤ) ^ 2
          ≡ (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 [ZMOD ((p ^ j : ℕ) : ℤ)] := hz.pow 2
      have hid : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ)
          = -4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        rw [discOdd_int]
        exact odd_completing_square_pAdm P.u (P.γ : ℤ) (δ : ℤ)
      have hdvd1 : ((p ^ j : ℕ) : ℤ) ∣
          (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ) := by
        rw [hid, Int.natCast_pow]
        exact dvd_mul_of_dvd_right hC' (-4 * P.u)
      obtain ⟨k, hk⟩ := hdvd1
      obtain ⟨l, hl⟩ := (Int.modEq_iff_dvd).mp hsq
      have hdvd2 : ((p ^ j : ℕ) : ℤ) ∣ ((discOdd P : ℕ) : ℤ) - ((oddSub P p j δ : ℕ) : ℤ) ^ 2 := by
        refine ⟨l - k, ?_⟩
        calc ((discOdd P : ℕ) : ℤ) - ((oddSub P p j δ : ℕ) : ℤ) ^ 2
            = -((2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ))
              + ((2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((oddSub P p j δ : ℕ) : ℤ) ^ 2) := by ring
          _ = -(((p ^ j : ℕ) : ℤ) * k) + ((p ^ j : ℕ) : ℤ) * l := by rw [hk, hl]
          _ = ((p ^ j : ℕ) : ℤ) * (l - k) := by ring
      exact sq_mod_eq_of_int_dvd hdvd2
    · intro hbad
      have h1 : ((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ) ≡ 2 * P.u * (δ : ℤ) [ZMOD (p : ℤ)] := by
        have hsub := hzp.sub (Int.ModEq.refl (P.γ : ℤ))
        have heq : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) - (P.γ : ℤ) = 2 * P.u * (δ : ℤ) := by ring
        rwa [heq] at hsub
      obtain ⟨a, ha⟩ := hbad
      obtain ⟨b, hb⟩ := (Int.modEq_iff_dvd).mp h1
      have h2 : (p : ℤ) ∣ 2 * P.u * (δ : ℤ) := by
        refine ⟨a + b, ?_⟩
        calc 2 * P.u * (δ : ℤ)
            = ((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ)
              + (2 * P.u * (δ : ℤ) - (((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ))) := by ring
          _ = (p : ℤ) * a + (p : ℤ) * b := by rw [hb, ha]
          _ = (p : ℤ) * (a + b) := by ring
      have h3 : (p : ℤ) ∣ (δ : ℤ) := by
        have h4 : (p : ℤ) ^ 1 ∣ 2 * P.u * (δ : ℤ) := by rwa [pow_one]
        have h5 := (int_pow_dvd_mul_iff_of_not_dvd hp hju).mp h4
        rwa [pow_one] at h5
      have h6 : p ∣ δ := by
        have h7 : p ∣ (δ : ℤ).natAbs := (Int.natCast_dvd).mp h3
        rwa [Int.natAbs_natCast] at h7
      exact hA hm1 h6
    · intro hbad
      have h1 : ((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ)
          ≡ 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) [ZMOD (p : ℤ)] := by
        have hadd := hzp.add (Int.ModEq.refl (P.γ : ℤ))
        have heq : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) + (P.γ : ℤ)
            = 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by ring
        rwa [heq] at hadd
      obtain ⟨a, ha⟩ := hbad
      obtain ⟨b, hb⟩ := (Int.modEq_iff_dvd).mp h1
      have h2 : (p : ℤ) ∣ 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
        refine ⟨a + b, ?_⟩
        calc 2 * ((P.γ : ℤ) + P.u * (δ : ℤ))
            = ((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ)
              + (2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) - (((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ))) := by ring
          _ = (p : ℤ) * a + (p : ℤ) * b := by rw [hb, ha]
          _ = (p : ℤ) * (a + b) := by ring
      have h3 : (p : ℤ) ∣ (P.γ : ℤ) + P.u * (δ : ℤ) := by
        have h4 : (p : ℤ) ^ 1 ∣ (2 : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by rwa [pow_one]
        have h5 := (int_pow_dvd_mul_iff_of_not_dvd hp (not_int_dvd_two_of_ne_two hp hp2)).mp h4
        rwa [pow_one] at h5
      exact hB hw h3
  · intro hz_mem
    rw [sqSolCond_mem_iff] at hz_mem
    obtain ⟨_, hmod, hcond1, hcond2⟩ := hz_mem
    have hC' : (p : ℤ) ^ j ∣ P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
      have hdvd2 : ((p ^ j : ℕ) : ℤ) ∣ ((discOdd P : ℕ) : ℤ) - ((oddSub P p j δ : ℕ) : ℤ) ^ 2 :=
        int_dvd_of_sq_mod_eq hmod
      have hsq : ((oddSub P p j δ : ℕ) : ℤ) ^ 2
          ≡ (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 [ZMOD ((p ^ j : ℕ) : ℤ)] := hz.pow 2
      obtain ⟨k, hk⟩ := hdvd2
      obtain ⟨l, hl⟩ := (Int.modEq_iff_dvd).mp hsq
      have hdvd1 : ((p ^ j : ℕ) : ℤ) ∣
          (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ) := by
        refine ⟨l - k, ?_⟩
        calc (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ)
            = ((2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((oddSub P p j δ : ℕ) : ℤ) ^ 2)
              - (((discOdd P : ℕ) : ℤ) - ((oddSub P p j δ : ℕ) : ℤ) ^ 2) := by ring
          _ = ((p ^ j : ℕ) : ℤ) * l - ((p ^ j : ℕ) : ℤ) * k := by rw [hl, hk]
          _ = ((p ^ j : ℕ) : ℤ) * (l - k) := by ring
      have hid : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) ^ 2 - ((discOdd P : ℕ) : ℤ)
          = -4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        rw [discOdd_int]
        exact odd_completing_square_pAdm P.u (P.γ : ℤ) (δ : ℤ)
      rw [hid] at hdvd1
      have hdvd3 : ((p ^ j : ℕ) : ℤ) ∣
          4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        obtain ⟨c, hc⟩ := hdvd1
        refine ⟨-c, ?_⟩
        calc 4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)))
            = -(-4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)))) := by ring
          _ = -(((p ^ j : ℕ) : ℤ) * c) := by rw [hc]
          _ = ((p ^ j : ℕ) : ℤ) * (-c) := by ring
      have hju4 : ¬ (p : ℤ) ∣ 4 * P.u := by
        intro hbad
        have h7 : (p : ℤ) ^ 1 ∣ (2 : ℤ) * (2 * P.u) := by
          have heq : (2 : ℤ) * (2 * P.u) = 4 * P.u := by ring
          rw [heq]
          rwa [pow_one]
        have h8 := (int_pow_dvd_mul_iff_of_not_dvd hp (not_int_dvd_two_of_ne_two hp hp2)).mp h7
        rw [pow_one] at h8
        exact hju h8
      have hdvd4 : (p : ℤ) ^ j ∣ 4 * P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        rwa [Int.natCast_pow] at hdvd3
      exact (int_pow_dvd_mul_iff_of_not_dvd hp hju4).mp hdvd4
    have hA : p ∣ P.modulusOne → ¬ p ∣ δ := by
      intro _ hbad
      have h1 : (p : ℤ) ∣ 2 * P.u * (δ : ℤ) := by
        have h2 : (p : ℤ) ∣ (δ : ℤ) := (Int.natCast_dvd).mpr hbad
        exact dvd_mul_of_dvd_right h2 (2 * P.u)
      have h3 : ((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ) ≡ 2 * P.u * (δ : ℤ) [ZMOD (p : ℤ)] := by
        have hsub := hzp.sub (Int.ModEq.refl (P.γ : ℤ))
        have heq : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) - (P.γ : ℤ) = 2 * P.u * (δ : ℤ) := by ring
        rwa [heq] at hsub
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := (Int.modEq_iff_dvd).mp h3
      have h4 : (p : ℤ) ∣ ((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ) := by
        refine ⟨a - b, ?_⟩
        calc ((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ)
            = 2 * P.u * (δ : ℤ)
              - (2 * P.u * (δ : ℤ) - (((oddSub P p j δ : ℕ) : ℤ) - (P.γ : ℤ))) := by ring
          _ = (p : ℤ) * a - (p : ℤ) * b := by rw [hb, ha]
          _ = (p : ℤ) * (a - b) := by ring
      exact hcond1 h4
    have hB : p ∣ P.w → ¬ (p : ℤ) ∣ (P.γ : ℤ) + P.u * (δ : ℤ) := by
      intro _ hbad
      have h1 : (p : ℤ) ∣ 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) := dvd_mul_of_dvd_right hbad (2 : ℤ)
      have h3 : ((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ)
          ≡ 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) [ZMOD (p : ℤ)] := by
        have hadd := hzp.add (Int.ModEq.refl (P.γ : ℤ))
        have heq : (2 * P.u * (δ : ℤ) + (P.γ : ℤ)) + (P.γ : ℤ)
            = 2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by ring
        rwa [heq] at hadd
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := (Int.modEq_iff_dvd).mp h3
      have h4 : (p : ℤ) ∣ ((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ) := by
        refine ⟨a - b, ?_⟩
        calc ((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ)
            = 2 * ((P.γ : ℤ) + P.u * (δ : ℤ))
              - (2 * ((P.γ : ℤ) + P.u * (δ : ℤ)) - (((oddSub P p j δ : ℕ) : ℤ) + (P.γ : ℤ))) := by ring
          _ = (p : ℤ) * a - (p : ℤ) * b := by rw [hb, ha]
          _ = (p : ℤ) * (a - b) := by ring
      exact hcond2 h4
    unfold pAdm
    refine ⟨hA, hB, ?_⟩
    rw [← hjp]
    exact hC'

/-- The gcd of `n` and `a` is `1` when the natural-number gcd of `n` and `a.natAbs` is `1`. -/
theorem int_gcd_eq_one_of_natAbs {n : ℕ} {a : ℤ} (h : n.Coprime a.natAbs) :
    ((n : ℤ)).gcd a = 1 := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  exact Nat.coprime_iff_gcd_eq_one.mp h

/-- With `p` an odd prime and `j = P.gcdWQ.factorization p ≥ 1`, the integer `2 * P.u` is
coprime to `p ^ j`. -/
theorem int_gcd_two_u_eq_one (P : CuspParameters) (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    ((p ^ j : ℕ) : ℤ).gcd (2 * P.u) = 1 := by
  have hj' : 1 ≤ P.gcdWQ.factorization p := by omega
  have hju : ¬ (p : ℤ) ∣ 2 * P.u := not_int_dvd_two_u_of_factorization_pos P p hp hp2 hj'
  refine int_gcd_eq_one_of_natAbs ?_
  have hna : (2 * P.u).natAbs = 2 * P.u.natAbs := by
    rw [Int.natAbs_mul]
    have h2 : (2 : ℤ).natAbs = 2 := by decide
    rw [h2]
  rw [hna]
  have hnd : ¬ p ∣ 2 * P.u.natAbs := by
    intro h
    have h2 : p ∣ (2 * P.u).natAbs := by rw [hna]; exact h
    exact hju ((Int.natCast_dvd).mpr h2)
  have hcop : p.Coprime (2 * P.u.natAbs) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
  exact hcop.pow_left j

/-- Bézout coefficients over the integers for a pair with gcd `1`. -/
theorem exists_bezout_int {n : ℕ} {a : ℤ} (h : ((n : ℤ)).gcd a = 1) :
    ∃ A B : ℤ, (n : ℤ) * A + a * B = 1 := by
  refine ⟨((n : ℤ).gcdA a), ((n : ℤ).gcdB a), ?_⟩
  have hab := Int.gcd_eq_gcd_ab (n : ℤ) a
  rw [h] at hab
  rw [Nat.cast_one] at hab
  exact hab.symm

/-- With `p` an odd prime and `j = P.gcdWQ.factorization p ≥ 1`, the residue of `2 * P.u`
modulo `p ^ j` is coprime to `p ^ j`. -/
theorem oddMul_coprime (P : CuspParameters) (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) (hn : 0 < p ^ j) :
    (oddMul P p j).Coprime (p ^ j) := by
  have hj' : 1 ≤ P.gcdWQ.factorization p := by omega
  have hju : ¬ (p : ℤ) ∣ 2 * P.u := not_int_dvd_two_u_of_factorization_pos P p hp hp2 hj'
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqa : q ∣ oddMul P p j := hqd.trans (Nat.gcd_dvd_left _ _)
  have hqn : q ∣ p ^ j := hqd.trans (Nat.gcd_dvd_right _ _)
  have hqp : q ∣ p := Nat.Prime.dvd_of_dvd_pow hq hqn
  have hqeq : q = p := by
    rcases Nat.Prime.eq_one_or_self_of_dvd hp q hqp with h1 | h1
    · exact absurd h1 hq.ne_one
    · exact h1
  have hpa : p ∣ oddMul P p j := by rwa [hqeq] at hqa
  have hpaZ : (p : ℤ) ∣ ((oddMul P p j : ℕ) : ℤ) := (Int.natCast_dvd).mpr hpa
  have hpn : p ∣ p ^ j := by
    have h7 : p ^ 1 ∣ p ^ j := Nat.pow_dvd_pow p hj
    rwa [pow_one] at h7
  have hpnZ : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := (Int.natCast_dvd).mpr hpn
  have hmodEq := oddMul_int_modEq P p j hn
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp hmodEq
  have h1 : (p : ℤ) ∣ 2 * P.u - ((oddMul P p j : ℕ) : ℤ) := hpnZ.trans ⟨c, hc⟩
  obtain ⟨d, hd⟩ := h1
  obtain ⟨e, he⟩ := hpaZ
  have h2 : (p : ℤ) ∣ 2 * P.u := by
    refine ⟨d + e, ?_⟩
    calc 2 * P.u = (2 * P.u - ((oddMul P p j : ℕ) : ℤ)) + ((oddMul P p j : ℕ) : ℤ) := by ring
      _ = (p : ℤ) * d + (p : ℤ) * e := by rw [hd, he]
      _ = (p : ℤ) * (d + e) := by ring
  exact hju h2

/-- The image of the p-local admissible set under the substitution is `sqSolCond`. -/
theorem image_oddSub_pAdmSetJ_eq_sqSolCond (P : CuspParameters) (p j : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    (pAdmSetJ P p j).image (oddSub P p j) = sqSolCond p j (discOdd P) P.γ := by
  have hn : 0 < p ^ j := Nat.pow_pos hp.pos
  have hnZ : (0 : ℤ) < ((p ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have h1 := (mem_pAdmSetJ P p j δ).mp hδ
    exact (pAdm_iff_mem_sqSolCond P p j δ hp hp2 hj hjp).mp h1.2
  · intro hz
    have hz' := (sqSolCond_mem_iff p j (discOdd P) P.γ z).mp hz
    have hgcd : ((p ^ j : ℕ) : ℤ).gcd (2 * P.u) = 1 := int_gcd_two_u_eq_one P p j hp hp2 hj hjp
    obtain ⟨A, B, hAB⟩ := exists_bezout_int hgcd
    let δ : ℕ := ((B * ((z : ℤ) - (P.γ : ℤ))) % ((p ^ j : ℕ) : ℤ)).toNat
    have hδmodEq : ((δ : ℕ) : ℤ) ≡ B * ((z : ℤ) - (P.γ : ℤ)) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
      show (((B * ((z : ℤ) - (P.γ : ℤ))) % ((p ^ j : ℕ) : ℤ)).toNat : ℤ)
        ≡ B * ((z : ℤ) - (P.γ : ℤ)) [ZMOD ((p ^ j : ℕ) : ℤ)]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))]
      exact Int.mod_modEq _ _
    have h1 : (2 * P.u) * (δ : ℤ) ≡ (z : ℤ) - (P.γ : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
      have h2 : (2 * P.u) * (δ : ℤ) ≡ (2 * P.u) * (B * ((z : ℤ) - (P.γ : ℤ)))
          [ZMOD ((p ^ j : ℕ) : ℤ)] := (Int.ModEq.refl (2 * P.u)).mul hδmodEq
      have h3 : (2 * P.u) * (B * ((z : ℤ) - (P.γ : ℤ))) ≡ (z : ℤ) - (P.γ : ℤ)
          [ZMOD ((p ^ j : ℕ) : ℤ)] := by
        refine (Int.modEq_iff_dvd).mpr ⟨A * ((z : ℤ) - (P.γ : ℤ)), ?_⟩
        have h4 : ((p ^ j : ℕ) : ℤ) * (A * ((z : ℤ) - (P.γ : ℤ)))
            + (2 * P.u) * (B * ((z : ℤ) - (P.γ : ℤ))) = (z : ℤ) - (P.γ : ℤ) := by
          calc ((p ^ j : ℕ) : ℤ) * (A * ((z : ℤ) - (P.γ : ℤ)))
              + (2 * P.u) * (B * ((z : ℤ) - (P.γ : ℤ)))
              = (((p ^ j : ℕ) : ℤ) * A + (2 * P.u) * B) * ((z : ℤ) - (P.γ : ℤ)) := by ring
            _ = 1 * ((z : ℤ) - (P.γ : ℤ)) := by rw [hAB]
            _ = (z : ℤ) - (P.γ : ℤ) := one_mul _
        linarith [h4]
      exact h2.trans h3
    have h5 : ((oddSub P p j δ : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
      have h6 := oddSub_int_modEq P p j δ hn
      have h7 : 2 * P.u * (δ : ℤ) + (P.γ : ℤ) ≡ (z : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
        have h8 := h1.add (Int.ModEq.refl (P.γ : ℤ))
        have heq : ((z : ℤ) - (P.γ : ℤ)) + (P.γ : ℤ) = (z : ℤ) := by ring
        rwa [heq] at h8
      exact h6.trans h7
    have h9 : oddSub P p j δ ≡ z [MOD p ^ j] := (Int.natCast_modEq_iff).mp h5
    have h10 : oddSub P p j δ = z :=
      Nat.ModEq.eq_of_lt_of_lt h9 (oddSub_lt P p j δ hn) hz'.1
    refine ⟨δ, ?_, h10⟩
    rw [mem_pAdmSetJ]
    refine ⟨?_, ?_⟩
    · have h11 : δ < p ^ j := by
        have h12 : (0 : ℤ) ≤ (B * ((z : ℤ) - (P.γ : ℤ))) % ((p ^ j : ℕ) : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hnZ)
        have h13 : (B * ((z : ℤ) - (P.γ : ℤ))) % ((p ^ j : ℕ) : ℤ) < ((p ^ j : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ hnZ
        have h14 : ((δ : ℕ) : ℤ) = (B * ((z : ℤ) - (P.γ : ℤ))) % ((p ^ j : ℕ) : ℤ) :=
          Int.toNat_of_nonneg h12
        have h15 : ((δ : ℕ) : ℤ) < ((p ^ j : ℕ) : ℤ) := by
          rw [h14]
          exact h13
        exact (Int.ofNat_lt).mp h15
      exact h11
    · exact (pAdm_iff_mem_sqSolCond P p j δ hp hp2 hj hjp).mpr (h10.symm ▸ hz)

/-- For every frequency `m` there is a frequency `m'` with `p ^ j ∣ m - 2 * u * m'`. -/
theorem exists_freq (P : CuspParameters) (p j m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    ∃ m' : ℕ, ((p ^ j : ℕ) : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ) := by
  have hn : 0 < p ^ j := Nat.pow_pos hp.pos
  have hnZ : (0 : ℤ) < ((p ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  have hgcd : ((p ^ j : ℕ) : ℤ).gcd (2 * P.u) = 1 := int_gcd_two_u_eq_one P p j hp hp2 hj hjp
  obtain ⟨A, B, hAB⟩ := exists_bezout_int hgcd
  refine ⟨((B * (m : ℤ)) % ((p ^ j : ℕ) : ℤ)).toNat, ?_⟩
  have hmodEq : (((B * (m : ℤ)) % ((p ^ j : ℕ) : ℤ)).toNat : ℤ)
      ≡ B * (m : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))]
    exact Int.mod_modEq _ _
  have h1 : (2 * P.u) * (((B * (m : ℤ)) % ((p ^ j : ℕ) : ℤ)).toNat : ℤ)
      ≡ (2 * P.u) * (B * (m : ℤ)) [ZMOD ((p ^ j : ℕ) : ℤ)] :=
    (Int.ModEq.refl (2 * P.u)).mul hmodEq
  have h2 : (2 * P.u) * (B * (m : ℤ)) ≡ (m : ℤ) [ZMOD ((p ^ j : ℕ) : ℤ)] := by
    refine (Int.modEq_iff_dvd).mpr ⟨A * (m : ℤ), ?_⟩
    have h3 : ((p ^ j : ℕ) : ℤ) * (A * (m : ℤ)) + (2 * P.u) * (B * (m : ℤ)) = (m : ℤ) := by
      calc ((p ^ j : ℕ) : ℤ) * (A * (m : ℤ)) + (2 * P.u) * (B * (m : ℤ))
          = (((p ^ j : ℕ) : ℤ) * A + (2 * P.u) * B) * (m : ℤ) := by ring
        _ = 1 * (m : ℤ) := by rw [hAB]
        _ = (m : ℤ) := one_mul _
    linarith [h3]
  exact (Int.modEq_iff_dvd).mp (h1.trans h2)

/-- The frequency transport does not change the gcd with `p ^ j`. -/
theorem gcd_eq_of_int_dvd (P : CuspParameters) (p j m m' : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p)
    (hm : ((p ^ j : ℕ) : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ)) :
    m.gcd (p ^ j) = m'.gcd (p ^ j) := by
  have hj' : 1 ≤ P.gcdWQ.factorization p := by omega
  have hju : ¬ (p : ℤ) ∣ 2 * P.u := not_int_dvd_two_u_of_factorization_pos P p hp hp2 hj'
  refine Nat.dvd_antisymm ?_ ?_
  · set g := m.gcd (p ^ j)
    have hgm : g ∣ m := Nat.gcd_dvd_left m (p ^ j)
    have hgn : g ∣ p ^ j := Nat.gcd_dvd_right m (p ^ j)
    obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp).mp hgn
    have hgmZ : (g : ℤ) ∣ (m : ℤ) := (Int.ofNat_dvd).mpr hgm
    have hgnZ : (g : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hgn
    have h1 : (g : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ) := hgnZ.trans hm
    have h2 : (g : ℤ) ∣ 2 * P.u * (m' : ℤ) := by
      have h3 := dvd_sub hgmZ h1
      have h4 : (m : ℤ) - ((m : ℤ) - 2 * P.u * (m' : ℤ)) = 2 * P.u * (m' : ℤ) := by ring
      rwa [h4] at h3
    have h5 : (p : ℤ) ^ i ∣ 2 * P.u * (m' : ℤ) := by
      rw [← Int.natCast_pow, ← hgi]
      exact h2
    have h6 : (p : ℤ) ^ i ∣ (m' : ℤ) := (int_pow_dvd_mul_iff_of_not_dvd hp hju).mp h5
    have h7 : p ^ i ∣ (m' : ℤ).natAbs := (Int.natCast_dvd).mp h6
    rw [Int.natAbs_natCast] at h7
    have h8 : g ∣ m' := by
      rw [hgi]
      exact h7
    exact Nat.dvd_gcd h8 hgn
  · set h := m'.gcd (p ^ j)
    have hhm : h ∣ m' := Nat.gcd_dvd_left m' (p ^ j)
    have hhn : h ∣ p ^ j := Nat.gcd_dvd_right m' (p ^ j)
    have hhmZ : (h : ℤ) ∣ (m' : ℤ) := (Int.ofNat_dvd).mpr hhm
    have hhnZ : (h : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hhn
    have h1 : (h : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ) := hhnZ.trans hm
    have h2 : (h : ℤ) ∣ 2 * P.u * (m' : ℤ) := dvd_mul_of_dvd_right hhmZ (2 * P.u)
    have h3 : (h : ℤ) ∣ (m : ℤ) := by
      have h4 := dvd_add h1 h2
      have h5 : ((m : ℤ) - 2 * P.u * (m' : ℤ)) + 2 * P.u * (m' : ℤ) = (m : ℤ) := by ring
      rwa [h5] at h4
    have h6 : h ∣ m := (Int.ofNat_dvd).mp h3
    exact Nat.dvd_gcd h6 hhn

/-- The phase of one substituted term. -/
theorem phase_oddSub_term (P : CuspParameters) (p j δ m m' : ℕ) (hn : 0 < p ^ j)
    (hm : ((p ^ j : ℕ) : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ)) :
    phase ((m : ℝ) * (δ : ℝ) / ((p ^ j : ℕ) : ℝ))
      = phase (-((m' : ℝ) * (P.γ : ℝ) / ((p ^ j : ℕ) : ℝ)))
        * phase ((m' : ℝ) * ((oddSub P p j δ : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) := by
  obtain ⟨t, ht⟩ := hm
  have hz := oddSub_int_modEq P p j δ hn
  obtain ⟨s, hs⟩ := (Int.modEq_iff_dvd).mp hz
  have hnR : ((p ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hmR : (m : ℝ) = 2 * (P.u : ℝ) * (m' : ℝ) + ((p ^ j : ℕ) : ℝ) * (t : ℝ) := by
    have h1 : (m : ℤ) = 2 * P.u * (m' : ℤ) + ((p ^ j : ℕ) : ℤ) * t := by linarith [ht]
    exact_mod_cast h1
  have hzR : 2 * (P.u : ℝ) * (δ : ℝ)
      = ((oddSub P p j δ : ℕ) : ℝ) + ((p ^ j : ℕ) : ℝ) * (s : ℝ) - (P.γ : ℝ) := by
    have h1 : 2 * P.u * (δ : ℤ) + (P.γ : ℤ)
        = ((oddSub P p j δ : ℕ) : ℤ) + ((p ^ j : ℕ) : ℤ) * s := by linarith [hs]
    have h2 : (2 * (P.u : ℝ) * (δ : ℝ) + (P.γ : ℝ))
        = (((oddSub P p j δ : ℕ) : ℝ) + ((p ^ j : ℕ) : ℝ) * (s : ℝ)) := by
      exact_mod_cast h1
    linarith
  have hprod : (m : ℝ) * (δ : ℝ)
      = (m' : ℝ) * (((oddSub P p j δ : ℕ) : ℝ) - (P.γ : ℝ))
        + ((p ^ j : ℕ) : ℝ) * ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by
    rw [hmR]
    calc (2 * (P.u : ℝ) * (m' : ℝ) + ((p ^ j : ℕ) : ℝ) * (t : ℝ)) * (δ : ℝ)
        = (m' : ℝ) * (2 * (P.u : ℝ) * (δ : ℝ)) + ((p ^ j : ℕ) : ℝ) * (t : ℝ) * (δ : ℝ) := by ring
      _ = (m' : ℝ) * (((oddSub P p j δ : ℕ) : ℝ) + ((p ^ j : ℕ) : ℝ) * (s : ℝ) - (P.γ : ℝ))
            + ((p ^ j : ℕ) : ℝ) * (t : ℝ) * (δ : ℝ) := by rw [hzR]
      _ = (m' : ℝ) * (((oddSub P p j δ : ℕ) : ℝ) - (P.γ : ℝ))
            + ((p ^ j : ℕ) : ℝ) * ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by ring
  have hdiv : (m : ℝ) * (δ : ℝ) / ((p ^ j : ℕ) : ℝ)
      = ((m' : ℝ) * ((oddSub P p j δ : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ))
        - ((m' : ℝ) * (P.γ : ℝ) / ((p ^ j : ℕ) : ℝ))
        + ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by
    have hcancel : ∀ x : ℝ, ((p ^ j : ℕ) : ℝ) * x / ((p ^ j : ℕ) : ℝ) = x := by
      intro x
      rw [div_eq_iff hnR]
      ring
    rw [hprod, add_div, hcancel, mul_sub, sub_div]
  have hint : ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ))
      = (((m' : ℤ) * s + t * (δ : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  have hsub : ((m' : ℝ) * ((oddSub P p j δ : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ))
      - ((m' : ℝ) * (P.γ : ℝ) / ((p ^ j : ℕ) : ℝ))
      = ((m' : ℝ) * ((oddSub P p j δ : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ))
        + (-((m' : ℝ) * (P.γ : ℝ) / ((p ^ j : ℕ) : ℝ))) := by ring
  rw [hdiv, hint]
  rw [phase_add, hsub, phase_add, phase_int, mul_one, mul_comm]

/-- The transported exponential sum over the p-local admissible set. -/
theorem sum_pAdmSetJ_eq (P : CuspParameters) (p j m m' : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p)
    (hm : ((p ^ j : ℕ) : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ)) :
    (∑ δ ∈ pAdmSetJ P p j, phase ((m : ℝ) * (δ : ℝ) / ((p ^ j : ℕ) : ℝ)))
      = phase (-((m' : ℝ) * (P.γ : ℝ) / ((p ^ j : ℕ) : ℝ)))
        * ∑ z ∈ sqSolCond p j (discOdd P) P.γ,
            phase ((m' : ℝ) * (z : ℝ) / ((p ^ j : ℕ) : ℝ)) := by
  have hn : 0 < p ^ j := Nat.pow_pos hp.pos
  have himg : (pAdmSetJ P p j).image (oddSub P p j) = sqSolCond p j (discOdd P) P.γ :=
    image_oddSub_pAdmSetJ_eq_sqSolCond P p j hp hp2 hj hjp
  have hinj : Set.InjOn (oddSub P p j) (pAdmSetJ P p j) :=
    oddSub_injOn_pAdmSetJ P p j hp hp2 hj hjp
  rw [← himg, Finset.sum_image hinj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  exact phase_oddSub_term P p j δ m m' hn hm

/-- The transported sum has the same norm. -/
theorem norm_sum_pAdmSetJ_eq (P : CuspParameters) (p j m m' : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p)
    (hm : ((p ^ j : ℕ) : ℤ) ∣ (m : ℤ) - 2 * P.u * (m' : ℤ)) :
    ‖∑ δ ∈ pAdmSetJ P p j, phase ((m : ℝ) * (δ : ℝ) / ((p ^ j : ℕ) : ℝ))‖
      = ‖∑ z ∈ sqSolCond p j (discOdd P) P.γ,
          phase ((m' : ℝ) * (z : ℝ) / ((p ^ j : ℕ) : ℝ))‖ := by
  rw [sum_pAdmSetJ_eq P p j m m' hp hp2 hj hjp hm, norm_mul, norm_phase, one_mul]

/-- The `j_p ≥ 1` local bound at modulus `p ^ j` for the actual p-local admissible set, with
factor 2. -/
theorem norm_sum_pAdmSetJ_le (P : CuspParameters) (p j m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) :
    ‖∑ δ ∈ pAdmSetJ P p j, phase ((m : ℝ) * (δ : ℝ) / ((p ^ j : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (p ^ j) : ℕ) : ℝ) := by
  obtain ⟨m', hm'⟩ := exists_freq P p j m hp hp2 hj hjp
  rw [norm_sum_pAdmSetJ_eq P p j m m' hp hp2 hj hjp hm']
  have h1 := norm_sum_sqSolCond_le (p := p) (J := j) (D := discOdd P) (γ := P.γ) (m := m') hp hp2
  have h2 := gcd_eq_of_int_dvd P p j m m' hp hp2 hj hjp hm'
  rw [h2]
  exact h1

/-- The `j_p ≥ 1` local bound at modulus `p ^ k` for the lifts of the p-local admissible set,
with factor 2.  The double sum is the one produced by `norm_sum_lift_le`; `sum_pAdmSetJ_lift_eq`
identifies it with the single sum over `pAdmSetJ P p k`. -/
theorem norm_sum_pAdmSetJ_lift_le (P : CuspParameters) (p j k m : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) (hjk : j ≤ k) :
    ‖∑ δ ∈ pAdmSetJ P p j, ∑ t ∈ Finset.range (p ^ (k - j)),
        phase ((m : ℝ) * ((δ + p ^ j * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (p ^ k) : ℕ) : ℝ) := by
  have h := norm_sum_lift_le hjk (Nat.Prime.pos hp) (pAdmSetJ P p j) m 2 (by norm_num)
    (fun q => norm_sum_pAdmSetJ_le P p j q hp hp2 hj hjp)
  exact h

/-!
## Blueprint step 9: the `p = 2` bridge

This chunk carries out the `p = 2` branch that blueprint step 8 left open.  Throughout
`j = P.gcdWQ.factorization 2` is at least `1`, so that `2` divides both `P.w` and
`P.modulusOne` and does not divide `P.u`.

The substitution is `z = u * δ + γ₁` modulo `2 ^ j`, with `γ₁ = P.γ / 2`; it is only
meaningful when `2 ∣ P.γ`.  The identity

  (u * δ + γ₁) ^ 2 - (γ₁ ^ 2 + u ^ 2) = -u * (u - δ * (γ + u * δ))

turns the third clause of `pAdm` into `z ^ 2 ≡ D` modulo `2 ^ j` with
`D = γ₁ ^ 2 + u ^ 2`, and the identity is reversible because `u` is a unit modulo
`2 ^ j`.  The first two clauses are then equivalent to `δ` being odd, and every solution
of `z ^ 2 ≡ D` modulo `2 ^ j` forces the corresponding `δ` to be odd, so the image of the
admissible set is the whole solution set and not a subset of it.

When `2` does not divide `P.γ` the first two clauses of `pAdm` are incompatible below
`2 ^ j`: the first clause makes `δ` odd, so `u * δ` is odd and `γ + u * δ` is even,
contradicting the second clause.  In that case `pAdmSetJ P 2 j` is empty
(`pAdmSetJ_two_eq_empty_of_not_dvd_two`), so the local sum over it vanishes.

The multiplier `u` is a unit modulo `2 ^ j`, so the substitution is injective on
`range (2 ^ j)` with image inside `range (2 ^ j)` (`twoSub_injOn`, `twoSub_lt`); the
frequency `m` is transported to `m'` with `2 ^ j ∣ m - u * m'`, preserving the gcd with `2 ^ j`.

What is proved here: the biconditional
`pAdm P 2 δ ↔ 2 ∣ P.γ ∧ twoSub P j δ ∈ sqSol 2 j (discTwo P)`, the emptiness in the case
`¬ 2 ∣ P.γ`, the image statement, the fact `¬ 4 ∣ discTwo P` that feeds the existing
`p = 2` local bound, the transport of the exponential sum, the local bound
`2 * gcd m (2 ^ j)` for the actual 2-local admissible set, and its lift to modulus
`2 ^ k` for `k ≥ j`.

What is not proved here: the assembly over the primes of `c`.  That double sum is identified
with the classes below `2 ^ k` satisfying `pAdm P 2` by `sum_pAdmSetJ_lift_eq`.
-/

/-- An integer not divisible by `2` is congruent to `1` modulo `2`. -/
theorem int_modEq_one_of_not_two_dvd {x : ℤ} (h : ¬ (2 : ℤ) ∣ x) : x ≡ 1 [ZMOD 2] := by
  rcases Int.emod_two_eq_zero_or_one x with h0 | h1
  · exact absurd (Int.dvd_iff_emod_eq_zero.mpr h0) h
  · have hm := Int.mod_modEq x 2
    rw [h1] at hm
    exact hm.symm

/-- A natural number not divisible by `2` is not divisible by `2` in the integers. -/
theorem not_int_two_dvd_of_not_two_dvd {x : ℕ} (h : ¬ 2 ∣ x) : ¬ (2 : ℤ) ∣ (x : ℤ) := by
  intro hbad
  have h1 : 2 ∣ (x : ℤ).natAbs := (Int.natCast_dvd).mp hbad
  rw [Int.natAbs_natCast] at h1
  exact h h1

/-- A natural number divisible by `2` is divisible by `2` in the integers. -/
theorem int_two_dvd_of_two_dvd {x : ℕ} (h : 2 ∣ x) : (2 : ℤ) ∣ (x : ℤ) := by
  have h1 : 2 ∣ (x : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact h
  exact (Int.natCast_dvd).mpr h1

/-- An integer congruent to `1` modulo `2` is not divisible by `2`. -/
theorem not_int_dvd_of_int_modEq_one {a : ℤ} (h : a ≡ 1 [ZMOD 2]) : ¬ (2 : ℤ) ∣ a := by
  intro hdvd
  have h0 : a ≡ 0 [ZMOD 2] := (Int.modEq_zero_iff_dvd).mpr hdvd
  have h1 : (1 : ℤ) ≡ 0 [ZMOD 2] := h.symm.trans h0
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).mp h1
  omega

/-- Congruence modulo `2` preserves divisibility by `2`. -/
theorem int_dvd_iff_of_int_modEq_two {a b : ℤ} (h : a ≡ b [ZMOD 2]) :
    (2 : ℤ) ∣ a ↔ (2 : ℤ) ∣ b := by
  constructor
  · intro ha
    have hd : (2 : ℤ) ∣ b - a := Int.ModEq.dvd h
    have hsum := dvd_add ha hd
    have heq : a + (b - a) = b := by ring
    rwa [heq] at hsum
  · intro hb
    have hd : (2 : ℤ) ∣ b - a := Int.ModEq.dvd h
    have hsub := dvd_sub hb hd
    have heq : b - (b - a) = a := by ring
    rwa [heq] at hsub

/-- The residue of `P.u` modulo `2 ^ j`, the multiplier of the `p = 2` substitution. -/
def twoMul (P : CuspParameters) (j : ℕ) : ℕ :=
  (P.u % ((2 ^ j : ℕ) : ℤ)).toNat

/-- The `p = 2` substitution `z = u * δ + γ₁` modulo `2 ^ j`, with `γ₁ = P.γ / 2`. -/
def twoSub (P : CuspParameters) (j δ : ℕ) : ℕ :=
  (twoMul P j * δ + P.γ / 2) % 2 ^ j

/-- The discriminant `γ₁ ^ 2 + u ^ 2` of the `p = 2` substitution. -/
def discTwo (P : CuspParameters) : ℕ :=
  (P.γ / 2) ^ 2 + P.u.natAbs ^ 2

/-- With `1 ≤ P.gcdWQ.factorization 2`, the integer `P.u` is not divisible by `2`. -/
theorem not_int_two_dvd_u_of_factorization_pos (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) : ¬ (2 : ℤ) ∣ P.u := by
  have hj' : 1 ≤ P.gcdWQ.factorization 2 := by omega
  have hw : 2 ∣ P.w := (p_dvd_w_and_modulusOne_of_factorization_pos P 2 Nat.prime_two hj').1
  exact not_int_dvd_u_of_dvd_w P 2 Nat.prime_two hw

/-- The residue of `P.u` modulo `2 ^ j` lies below `2 ^ j`. -/
theorem twoMul_lt (P : CuspParameters) (j : ℕ) (hn : 0 < 2 ^ j) :
    twoMul P j < 2 ^ j := by
  unfold twoMul
  have hnZ : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  have h0 : (0 : ℤ) ≤ P.u % ((2 ^ j : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hnZ)
  have h1 : P.u % ((2 ^ j : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := Int.emod_lt_of_pos _ hnZ
  have h2 : ((P.u % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ) = P.u % ((2 ^ j : ℕ) : ℤ) :=
    Int.toNat_of_nonneg h0
  have h3 : ((P.u % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ) < ((2 ^ j : ℕ) : ℤ) := by
    rw [h2]
    exact h1
  exact (Int.ofNat_lt).mp h3

/-- The residue of `P.u` modulo `2 ^ j`, read back in the integers. -/
theorem twoMul_int_eq (P : CuspParameters) (j : ℕ) (hn : 0 < 2 ^ j) :
    ((twoMul P j : ℕ) : ℤ) = P.u % ((2 ^ j : ℕ) : ℤ) := by
  unfold twoMul
  have hnZ : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))

/-- The residue of `P.u` modulo `2 ^ j` is congruent to `P.u`. -/
theorem twoMul_int_modEq (P : CuspParameters) (j : ℕ) (hn : 0 < 2 ^ j) :
    ((twoMul P j : ℕ) : ℤ) ≡ P.u [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
  rw [twoMul_int_eq P j hn]
  exact Int.mod_modEq P.u ((2 ^ j : ℕ) : ℤ)

/-- The substitution value lies below `2 ^ j`. -/
theorem twoSub_lt (P : CuspParameters) (j δ : ℕ) (hn : 0 < 2 ^ j) :
    twoSub P j δ < 2 ^ j := by
  unfold twoSub
  exact Nat.mod_lt _ hn

/-- The substitution congruence: `twoSub P j δ` is the residue of `u * δ + γ₁`. -/
theorem twoSub_int_modEq (P : CuspParameters) (j δ : ℕ) (hn : 0 < 2 ^ j) :
    ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)
      [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
  unfold twoSub
  have h1 : ((twoMul P j * δ + P.γ / 2) % (2 ^ j) : ℕ)
      ≡ twoMul P j * δ + P.γ / 2 [MOD 2 ^ j] := Nat.mod_modEq _ _
  have h1Z : (((twoMul P j * δ + P.γ / 2) % (2 ^ j) : ℕ) : ℤ)
      ≡ ((twoMul P j * δ + P.γ / 2 : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    (Int.natCast_modEq_iff).mpr h1
  have h2 : ((twoMul P j * δ + P.γ / 2 : ℕ) : ℤ)
      = ((twoMul P j : ℕ) : ℤ) * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have h3 : ((twoMul P j : ℕ) : ℤ) * (δ : ℤ) ≡ P.u * (δ : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    (twoMul_int_modEq P j hn).mul (Int.ModEq.refl (δ : ℤ))
  have h4 : ((twoMul P j : ℕ) : ℤ) * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)
      ≡ P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    h3.add (Int.ModEq.refl ((P.γ / 2 : ℕ) : ℤ))
  rw [h2] at h1Z
  exact h1Z.trans h4

/-- The substitution is injective on `range (2 ^ j)` when `P.u` is not divisible by `2`. -/
theorem twoSub_injOn (P : CuspParameters) (j : ℕ) (hju : ¬ (2 : ℤ) ∣ P.u)
    (hn : 0 < 2 ^ j) : Set.InjOn (twoSub P j) (Finset.range (2 ^ j)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h
  have h1 : ((twoSub P j δ₁ : ℕ) : ℤ) ≡ ((twoSub P j δ₂ : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
    rw [h]
  have ha := twoSub_int_modEq P j δ₁ hn
  have hb := twoSub_int_modEq P j δ₂ hn
  have h2 : P.u * (δ₁ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)
      ≡ P.u * (δ₂ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    (ha.symm.trans h1).trans hb
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp h2
  have h3 : ((2 ^ j : ℕ) : ℤ) ∣ P.u * ((δ₂ : ℤ) - (δ₁ : ℤ)) := by
    refine ⟨c, ?_⟩
    have hc' : (P.u * (δ₂ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)) - (P.u * (δ₁ : ℤ) + ((P.γ / 2 : ℕ) : ℤ))
        = ((2 ^ j : ℕ) : ℤ) * c := hc
    calc P.u * ((δ₂ : ℤ) - (δ₁ : ℤ))
        = (P.u * (δ₂ : ℤ) + ((P.γ / 2 : ℕ) : ℤ))
          - (P.u * (δ₁ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)) := by ring
      _ = ((2 ^ j : ℕ) : ℤ) * c := hc'
  have h4 : (2 : ℤ) ^ j ∣ P.u * ((δ₂ : ℤ) - (δ₁ : ℤ)) := by
    rwa [Int.natCast_pow] at h3
  have h5 : (2 : ℤ) ^ j ∣ (δ₂ : ℤ) - (δ₁ : ℤ) :=
    (int_pow_dvd_mul_iff_of_not_dvd Nat.prime_two hju).mp h4
  have h6 : ((2 ^ j : ℕ) : ℤ) ∣ (δ₂ : ℤ) - (δ₁ : ℤ) := by
    rwa [Int.natCast_pow]
  have h7 : δ₁ ≡ δ₂ [MOD 2 ^ j] := (Nat.modEq_iff_dvd).mpr h6
  exact Nat.ModEq.eq_of_lt_of_lt h7 (Finset.mem_range.mp hδ₁) (Finset.mem_range.mp hδ₂)

/-- The substitution is injective on the 2-local admissible set. -/
theorem twoSub_injOn_pAdmSetJ (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) :
    Set.InjOn (twoSub P j) (pAdmSetJ P 2 j) := by
  have hn : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  intro δ₁ h₁ δ₂ h₂ h
  have h1 : δ₁ < 2 ^ j := ((mem_pAdmSetJ P 2 j δ₁).mp h₁).1
  have h2 : δ₂ < 2 ^ j := ((mem_pAdmSetJ P 2 j δ₂).mp h₂).1
  exact twoSub_injOn P j (not_int_two_dvd_u_of_factorization_pos P j hj hjp) hn
    (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr h2)) h

/-- The discriminant, read back in the integers. -/
theorem discTwo_int (P : CuspParameters) :
    ((discTwo P : ℕ) : ℤ) = ((P.γ / 2 : ℕ) : ℤ) ^ 2 + P.u ^ 2 := by
  unfold discTwo
  push_cast
  rw [sq_abs]

/-- The completing-the-square identity in the shape produced by the third clause of `pAdm`. -/
theorem two_completing_square_pAdm (u g d γ₁ : ℤ) (hg : g = 2 * γ₁) :
    (u * d + γ₁) ^ 2 - (γ₁ ^ 2 + u ^ 2) = -u * (u - d * (g + u * d)) := by
  have h := two_completing_square u g d γ₁ hg
  have h2 : u * (u * d ^ 2 + g * d - u) = -u * (u - d * (g + u * d)) := by ring
  rw [h2] at h
  exact h

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_mod_four_eq_zero_or_one (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · left
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have heq : x ^ 2 = 4 * (k * k) := by rw [hk]; ring
    have hz : (4 * (k * k)) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨k * k, by ring⟩
    rw [heq, hz]
  · right
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := by
      have hd := Nat.div_add_mod x 2
      exact ⟨x / 2, by omega⟩
    have heq : x ^ 2 = 4 * (k * k + k) + 1 := by
      rw [hk]
      ring
    have hz : (4 * (k * k + k)) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨k * k + k, by ring⟩
    rw [heq, Nat.add_mod, hz, Nat.zero_add]

/-- An odd square is `1` modulo `4`. -/
theorem sq_mod_four_of_odd {x : ℕ} (h : ¬ 2 ∣ x) : x ^ 2 % 4 = 1 := by
  rcases sq_mod_four_eq_zero_or_one x with h0 | h1
  · exfalso
    have h4 : 4 ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero h0
    have h2 : 2 ∣ x ^ 2 := dvd_trans (⟨2, by ring⟩ : 2 ∣ 4) h4
    have hx2 : 2 ∣ x * x := by
      have heq : x ^ 2 = x * x := by ring
      rwa [heq] at h2
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hx2 with hx | hx
    · exact h hx
    · exact h hx
  · exact h1

/-- With `1 ≤ P.gcdWQ.factorization 2` the discriminant of the `p = 2` substitution is not
divisible by `4`, which is the hypothesis of `norm_sum_sqSol_le_two`. -/
theorem not_four_dvd_discTwo (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) : ¬ 4 ∣ discTwo P := by
  have hu : ¬ (2 : ℤ) ∣ P.u := not_int_two_dvd_u_of_factorization_pos P j hj hjp
  have hn : ¬ 2 ∣ P.u.natAbs := fun h => hu ((Int.natCast_dvd).mpr h)
  have hsq : P.u.natAbs ^ 2 % 4 = 1 := sq_mod_four_of_odd hn
  intro h4
  have hd : discTwo P % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  unfold discTwo at hd
  rw [Nat.add_mod, hsq] at hd
  rcases sq_mod_four_eq_zero_or_one (P.γ / 2) with h0 | h1
  · rw [h0] at hd
    omega
  · rw [h1] at hd
    omega

/-- With `1 ≤ P.gcdWQ.factorization 2` and `¬ 2 ∣ P.γ`, the 2-local admissible set at
modulus `2 ^ j` is empty. -/
theorem pAdmSetJ_two_eq_empty_of_not_dvd_two (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hγ : ¬ 2 ∣ P.γ) :
    pAdmSetJ P 2 j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro δ hδ
  have h := ((mem_pAdmSetJ P 2 j δ).mp hδ).2
  unfold pAdm at h
  obtain ⟨hA, hB, hC⟩ := h
  have hj' : 1 ≤ P.gcdWQ.factorization 2 := by omega
  have hstruc := p_dvd_w_and_modulusOne_of_factorization_pos P 2 Nat.prime_two hj'
  have hm1 : 2 ∣ P.modulusOne := hstruc.2
  have hw : 2 ∣ P.w := hstruc.1
  have hu : ¬ (2 : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P 2 Nat.prime_two hw
  have hδodd : ¬ 2 ∣ δ := hA hm1
  have hγZ : ¬ (2 : ℤ) ∣ (P.γ : ℤ) := fun hbad => hγ ((Int.natCast_dvd).mp hbad)
  have hu1 : P.u ≡ 1 [ZMOD 2] := int_modEq_one_of_not_two_dvd hu
  have hδ1 : (δ : ℤ) ≡ 1 [ZMOD 2] :=
    int_modEq_one_of_not_two_dvd (not_int_two_dvd_of_not_two_dvd hδodd)
  have hγ1 : (P.γ : ℤ) ≡ 1 [ZMOD 2] := int_modEq_one_of_not_two_dvd hγZ
  have huδ0 : P.u * (δ : ℤ) ≡ 1 * 1 [ZMOD 2] := hu1.mul hδ1
  rw [mul_one] at huδ0
  have hsum : (P.γ : ℤ) + P.u * (δ : ℤ) ≡ 1 + 1 [ZMOD 2] := hγ1.add huδ0
  have htwo : (1 : ℤ) + 1 ≡ 0 [ZMOD 2] := (Int.modEq_zero_iff_dvd).mpr ⟨1, by ring⟩
  have hzero : (P.γ : ℤ) + P.u * (δ : ℤ) ≡ 0 [ZMOD 2] := hsum.trans htwo
  exact hB hw ((Int.modEq_zero_iff_dvd).mp hzero)

/-- The `p = 2` bridge: with `j = P.gcdWQ.factorization 2` at least `1`, the predicate
`pAdm P 2` holds exactly when `2 ∣ P.γ` and the substituted class `twoSub P j δ` lies in
`sqSol 2 j (discTwo P)`.  No bound on `δ` is needed. -/
theorem pAdm_iff_mem_sqSolTwo (P : CuspParameters) (j δ : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) :
    pAdm P 2 δ ↔ 2 ∣ P.γ ∧ twoSub P j δ ∈ sqSol 2 j (discTwo P) := by
  have hn : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hj' : 1 ≤ P.gcdWQ.factorization 2 := by omega
  have hstruc := p_dvd_w_and_modulusOne_of_factorization_pos P 2 Nat.prime_two hj'
  have hw : 2 ∣ P.w := hstruc.1
  have hm1 : 2 ∣ P.modulusOne := hstruc.2
  have hu : ¬ (2 : ℤ) ∣ P.u := not_int_dvd_u_of_dvd_w P 2 Nat.prime_two hw
  have h2j : (2 : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) := by
    have h1 : 2 ∣ 2 ^ j := by
      have h2 : 2 ^ 1 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj
      rwa [pow_one] at h2
    exact (Int.ofNat_dvd).mpr h1
  have hz : ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)
      [ZMOD ((2 ^ j : ℕ) : ℤ)] := twoSub_int_modEq P j δ hn
  have hzn : twoSub P j δ < 2 ^ j := twoSub_lt P j δ hn
  constructor
  · intro h
    unfold pAdm at h
    obtain ⟨hA, hB, hC⟩ := h
    have hδodd : ¬ 2 ∣ δ := hA hm1
    have hγ2 : 2 ∣ P.γ := by
      by_contra hγn
      have hγZ : ¬ (2 : ℤ) ∣ (P.γ : ℤ) := fun hbad => hγn ((Int.natCast_dvd).mp hbad)
      have hu1 : P.u ≡ 1 [ZMOD 2] := int_modEq_one_of_not_two_dvd hu
      have hδ1 : (δ : ℤ) ≡ 1 [ZMOD 2] :=
        int_modEq_one_of_not_two_dvd (not_int_two_dvd_of_not_two_dvd hδodd)
      have hγ1 : (P.γ : ℤ) ≡ 1 [ZMOD 2] := int_modEq_one_of_not_two_dvd hγZ
      have huδ0 : P.u * (δ : ℤ) ≡ 1 * 1 [ZMOD 2] := hu1.mul hδ1
      rw [mul_one] at huδ0
      have hsum : (P.γ : ℤ) + P.u * (δ : ℤ) ≡ 1 + 1 [ZMOD 2] := hγ1.add huδ0
      have htwo : (1 : ℤ) + 1 ≡ 0 [ZMOD 2] := (Int.modEq_zero_iff_dvd).mpr ⟨1, by ring⟩
      have hzero : (P.γ : ℤ) + P.u * (δ : ℤ) ≡ 0 [ZMOD 2] := hsum.trans htwo
      exact hB hw ((Int.modEq_zero_iff_dvd).mp hzero)
    refine ⟨hγ2, ?_⟩
    obtain ⟨c, hc⟩ := hγ2
    have hγdiv : P.γ / 2 = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (n := 2) (by norm_num)
    have hcZ : (P.γ : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
    have hγ₁ : ((P.γ / 2 : ℕ) : ℤ) = (c : ℤ) := by rw [hγdiv]
    have hC' : (2 : ℤ) ^ j ∣ P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
      rw [hjp]
      exact hC
    have hid : (P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ)
        = -P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
      rw [discTwo_int, hγ₁]
      exact two_completing_square_pAdm P.u (P.γ : ℤ) (δ : ℤ) (c : ℤ) hcZ
    have hdvd1 : ((2 ^ j : ℕ) : ℤ) ∣ (P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ) := by
      rw [hid, Int.natCast_pow]
      exact dvd_mul_of_dvd_right hC' (-P.u)
    have hz' : ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + (c : ℤ)
        [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      rw [hγ₁] at hz
      exact hz
    have hsq : ((twoSub P j δ : ℕ) : ℤ) ^ 2 ≡ (P.u * (δ : ℤ) + (c : ℤ)) ^ 2
        [ZMOD ((2 ^ j : ℕ) : ℤ)] := hz'.pow 2
    obtain ⟨k, hk⟩ := hdvd1
    obtain ⟨l, hl⟩ := (Int.modEq_iff_dvd).mp hsq
    have hdvd2 : ((2 ^ j : ℕ) : ℤ) ∣ ((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2 := by
      refine ⟨l - k, ?_⟩
      calc ((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2
          = -((P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ))
            + ((P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((twoSub P j δ : ℕ) : ℤ) ^ 2) := by ring
        _ = -(((2 ^ j : ℕ) : ℤ) * k) + ((2 ^ j : ℕ) : ℤ) * l := by rw [hk, hl]
        _ = ((2 ^ j : ℕ) : ℤ) * (l - k) := by ring
    have hmem : (twoSub P j δ * twoSub P j δ) % 2 ^ j = discTwo P % 2 ^ j :=
      sq_mod_eq_of_int_dvd hdvd2
    unfold sqSol
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hzn, hmem⟩
  · rintro ⟨hγ2, hmem⟩
    obtain ⟨c, hc⟩ := hγ2
    have hγ2' : 2 ∣ P.γ := ⟨c, hc⟩
    have hγdiv : P.γ / 2 = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (n := 2) (by norm_num)
    have hcZ : (P.γ : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
    have hγ₁ : ((P.γ / 2 : ℕ) : ℤ) = (c : ℤ) := by rw [hγdiv]
    have hmod : (twoSub P j δ * twoSub P j δ) % 2 ^ j = discTwo P % 2 ^ j :=
      (Finset.mem_filter.mp hmem).2
    have hδodd : ¬ 2 ∣ δ := by
      intro hδ2
      have hz2 : ((twoSub P j δ : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD 2] := by
        have hzp : ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) [ZMOD 2] :=
          int_modEq_of_dvd h2j hz
        have hzp' : ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + (c : ℤ) [ZMOD 2] := by
          rw [hγ₁] at hzp
          exact hzp
        have huδ0 : P.u * (δ : ℤ) ≡ 0 [ZMOD 2] :=
          (Int.modEq_zero_iff_dvd).mpr
            (dvd_mul_of_dvd_right (int_two_dvd_of_two_dvd hδ2) P.u)
        have hsum := hzp'.trans (huδ0.add (Int.ModEq.refl (c : ℤ)))
        have heq : (0 : ℤ) + (c : ℤ) = (c : ℤ) := by ring
        rwa [heq] at hsum
      have hsq2 : ((twoSub P j δ : ℕ) : ℤ) ^ 2 ≡ (c : ℤ) ^ 2 [ZMOD 2] := hz2.pow 2
      have hdvd2 : ((2 ^ j : ℕ) : ℤ) ∣ ((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2 :=
        int_dvd_of_sq_mod_eq hmod
      have hd2 : (2 : ℤ) ∣ ((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2 :=
        dvd_trans h2j hdvd2
      obtain ⟨a, ha⟩ := (Int.modEq_iff_dvd).mp hsq2
      obtain ⟨b, hb⟩ := hd2
      have hd3 : (2 : ℤ) ∣ ((discTwo P : ℕ) : ℤ) - (c : ℤ) ^ 2 := by
        refine ⟨b - a, ?_⟩
        calc ((discTwo P : ℕ) : ℤ) - (c : ℤ) ^ 2
            = (((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2)
              - ((c : ℤ) ^ 2 - ((twoSub P j δ : ℕ) : ℤ) ^ 2) := by ring
          _ = (2 : ℤ) * b - (2 : ℤ) * a := by rw [hb, ha]
          _ = (2 : ℤ) * (b - a) := by ring
      have hdiscd : ((discTwo P : ℕ) : ℤ) = (c : ℤ) ^ 2 + P.u ^ 2 := by
        rw [discTwo_int, hγ₁]
      rw [hdiscd] at hd3
      obtain ⟨a, ha⟩ := hd3
      have hd4 : (2 : ℤ) ∣ P.u ^ 2 := by
        refine ⟨a, ?_⟩
        calc P.u ^ 2 = ((c : ℤ) ^ 2 + P.u ^ 2) - (c : ℤ) ^ 2 := by ring
          _ = (2 : ℤ) * a := ha
      have hd5 : (2 : ℤ) ^ 1 ∣ P.u * P.u := by
        have heq : P.u * P.u = P.u ^ 2 := by ring
        rw [heq, pow_one]
        exact hd4
      have hd6 : (2 : ℤ) ^ 1 ∣ P.u := (int_pow_dvd_mul_iff_of_not_dvd Nat.prime_two hu).mp hd5
      rw [pow_one] at hd6
      exact hu hd6
    have hC' : (2 : ℤ) ^ (P.gcdWQ.factorization 2) ∣
        P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) := by
      have hdvd2 : ((2 ^ j : ℕ) : ℤ) ∣ ((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2 :=
        int_dvd_of_sq_mod_eq hmod
      have hz' : ((twoSub P j δ : ℕ) : ℤ) ≡ P.u * (δ : ℤ) + (c : ℤ)
          [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
        rw [hγ₁] at hz
        exact hz
      have hsq : ((twoSub P j δ : ℕ) : ℤ) ^ 2 ≡ (P.u * (δ : ℤ) + (c : ℤ)) ^ 2
          [ZMOD ((2 ^ j : ℕ) : ℤ)] := hz'.pow 2
      obtain ⟨k, hk⟩ := hdvd2
      obtain ⟨l, hl⟩ := (Int.modEq_iff_dvd).mp hsq
      have hdvd1 : ((2 ^ j : ℕ) : ℤ) ∣ (P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ) := by
        refine ⟨l - k, ?_⟩
        calc (P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ)
            = ((P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((twoSub P j δ : ℕ) : ℤ) ^ 2)
              - (((discTwo P : ℕ) : ℤ) - ((twoSub P j δ : ℕ) : ℤ) ^ 2) := by ring
          _ = ((2 ^ j : ℕ) : ℤ) * l - ((2 ^ j : ℕ) : ℤ) * k := by rw [hl, hk]
          _ = ((2 ^ j : ℕ) : ℤ) * (l - k) := by ring
      have hid : (P.u * (δ : ℤ) + (c : ℤ)) ^ 2 - ((discTwo P : ℕ) : ℤ)
          = -P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        rw [discTwo_int, hγ₁]
        exact two_completing_square_pAdm P.u (P.γ : ℤ) (δ : ℤ) (c : ℤ) hcZ
      rw [hid] at hdvd1
      obtain ⟨e, he⟩ := hdvd1
      have hdvd3 : ((2 ^ j : ℕ) : ℤ) ∣
          P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        refine ⟨-e, ?_⟩
        calc P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)))
            = -(-P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)))) := by ring
          _ = -(((2 ^ j : ℕ) : ℤ) * e) := by rw [he]
          _ = ((2 ^ j : ℕ) : ℤ) * (-e) := by ring
      have hdvd4 : (2 : ℤ) ^ j ∣ P.u * (P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ))) := by
        rwa [Int.natCast_pow] at hdvd3
      have hdvd5 : (2 : ℤ) ^ j ∣ P.u - (δ : ℤ) * ((P.γ : ℤ) + P.u * (δ : ℤ)) :=
        (int_pow_dvd_mul_iff_of_not_dvd Nat.prime_two hu).mp hdvd4
      rw [← hjp]
      exact hdvd5
    have hA : 2 ∣ P.modulusOne → ¬ 2 ∣ δ := fun _ hbad => hδodd hbad
    have hB : 2 ∣ P.w → ¬ (2 : ℤ) ∣ (P.γ : ℤ) + P.u * (δ : ℤ) := by
      intro _ hbad
      have hγ0 : (P.γ : ℤ) ≡ 0 [ZMOD 2] :=
        (Int.modEq_zero_iff_dvd).mpr (int_two_dvd_of_two_dvd hγ2')
      have hu1 : P.u ≡ 1 [ZMOD 2] := int_modEq_one_of_not_two_dvd hu
      have hδ1 : (δ : ℤ) ≡ 1 [ZMOD 2] :=
        int_modEq_one_of_not_two_dvd (not_int_two_dvd_of_not_two_dvd hδodd)
      have huδ0 : P.u * (δ : ℤ) ≡ 1 * 1 [ZMOD 2] := hu1.mul hδ1
      rw [mul_one] at huδ0
      have hsum : (P.γ : ℤ) + P.u * (δ : ℤ) ≡ 0 + 1 [ZMOD 2] := hγ0.add huδ0
      have heq : (0 : ℤ) + 1 = 1 := by ring
      rw [heq] at hsum
      exact not_int_dvd_of_int_modEq_one hsum hbad
    unfold pAdm
    exact ⟨hA, hB, hC'⟩

/-- With `1 ≤ P.gcdWQ.factorization 2`, the integer `P.u` is coprime to `2 ^ j`. -/
theorem int_gcd_u_eq_one (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) : ((2 ^ j : ℕ) : ℤ).gcd P.u = 1 := by
  have hu : ¬ (2 : ℤ) ∣ P.u := not_int_two_dvd_u_of_factorization_pos P j hj hjp
  refine int_gcd_eq_one_of_natAbs ?_
  have hnd : ¬ 2 ∣ P.u.natAbs := fun h => hu ((Int.natCast_dvd).mpr h)
  have hcop : Nat.Coprime 2 P.u.natAbs := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd
  exact hcop.pow_left j

/-- With `2 ∣ P.γ`, the image of the 2-local admissible set under the substitution is the
solution set `sqSol 2 j (discTwo P)`. -/
theorem image_twoSub_pAdmSetJ_eq_sqSol (P : CuspParameters) (j : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hγ : 2 ∣ P.γ) :
    (pAdmSetJ P 2 j).image (twoSub P j) = sqSol 2 j (discTwo P) := by
  have hn : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hnZ : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have h1 := (mem_pAdmSetJ P 2 j δ).mp hδ
    exact ((pAdm_iff_mem_sqSolTwo P j δ hj hjp).mp h1.2).2
  · intro hz
    have hz' : z ∈ Finset.range (2 ^ j) ∧ (z * z) % 2 ^ j = discTwo P % 2 ^ j :=
      Finset.mem_filter.mp hz
    have hgcd : ((2 ^ j : ℕ) : ℤ).gcd P.u = 1 := int_gcd_u_eq_one P j hj hjp
    obtain ⟨A, B, hAB⟩ := exists_bezout_int hgcd
    let δ : ℕ := ((B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))) % ((2 ^ j : ℕ) : ℤ)).toNat
    have hδmodEq : ((δ : ℕ) : ℤ) ≡ B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))
        [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      show (((B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))) % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ)
        ≡ B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)) [ZMOD ((2 ^ j : ℕ) : ℤ)]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))]
      exact Int.mod_modEq _ _
    have h1 : P.u * (δ : ℤ) ≡ (z : ℤ) - ((P.γ / 2 : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      have h2 : P.u * (δ : ℤ) ≡ P.u * (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
          [ZMOD ((2 ^ j : ℕ) : ℤ)] := (Int.ModEq.refl P.u).mul hδmodEq
      have h3 : P.u * (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
          ≡ (z : ℤ) - ((P.γ / 2 : ℕ) : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
        refine (Int.modEq_iff_dvd).mpr ⟨A * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)), ?_⟩
        have h4 : ((2 ^ j : ℕ) : ℤ) * (A * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
            + P.u * (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
            = (z : ℤ) - ((P.γ / 2 : ℕ) : ℤ) := by
          calc ((2 ^ j : ℕ) : ℤ) * (A * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
              + P.u * (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)))
              = (((2 ^ j : ℕ) : ℤ) * A + P.u * B) * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)) := by ring
            _ = 1 * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)) := by rw [hAB]
            _ = (z : ℤ) - ((P.γ / 2 : ℕ) : ℤ) := one_mul _
        linarith [h4]
      exact h2.trans h3
    have h5 : ((twoSub P j δ : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      have h6 := twoSub_int_modEq P j δ hn
      have h7 : P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
        have h8 := h1.add (Int.ModEq.refl ((P.γ / 2 : ℕ) : ℤ))
        have heq : ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ)) + ((P.γ / 2 : ℕ) : ℤ) = (z : ℤ) := by ring
        rwa [heq] at h8
      exact h6.trans h7
    have h9 : twoSub P j δ ≡ z [MOD 2 ^ j] := (Int.natCast_modEq_iff).mp h5
    have h10 : twoSub P j δ = z :=
      Nat.ModEq.eq_of_lt_of_lt h9 (twoSub_lt P j δ hn) (Finset.mem_range.mp hz'.1)
    refine ⟨δ, ?_, h10⟩
    rw [mem_pAdmSetJ]
    refine ⟨?_, ?_⟩
    · have h11 : δ < 2 ^ j := by
        have h12 : (0 : ℤ) ≤ (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))) % ((2 ^ j : ℕ) : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hnZ)
        have h13 : (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))) % ((2 ^ j : ℕ) : ℤ)
            < ((2 ^ j : ℕ) : ℤ) := Int.emod_lt_of_pos _ hnZ
        have h14 : ((δ : ℕ) : ℤ) = (B * ((z : ℤ) - ((P.γ / 2 : ℕ) : ℤ))) % ((2 ^ j : ℕ) : ℤ) :=
          Int.toNat_of_nonneg h12
        have h15 : ((δ : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by
          rw [h14]
          exact h13
        exact (Int.ofNat_lt).mp h15
      exact h11
    · exact (pAdm_iff_mem_sqSolTwo P j δ hj hjp).mpr ⟨hγ, h10.symm ▸ hz⟩

/-- For every frequency `m` there is a frequency `m'` with `2 ^ j ∣ m - u * m'`. -/
theorem exists_freq_two (P : CuspParameters) (j m : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) :
    ∃ m' : ℕ, ((2 ^ j : ℕ) : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ) := by
  have hn : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hnZ : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hn
  have hgcd : ((2 ^ j : ℕ) : ℤ).gcd P.u = 1 := int_gcd_u_eq_one P j hj hjp
  obtain ⟨A, B, hAB⟩ := exists_bezout_int hgcd
  refine ⟨((B * (m : ℤ)) % ((2 ^ j : ℕ) : ℤ)).toNat, ?_⟩
  have hmodEq : (((B * (m : ℤ)) % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ)
      ≡ B * (m : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))]
    exact Int.mod_modEq _ _
  have h1 : P.u * (((B * (m : ℤ)) % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ)
      ≡ P.u * (B * (m : ℤ)) [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    (Int.ModEq.refl P.u).mul hmodEq
  have h2 : P.u * (B * (m : ℤ)) ≡ (m : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
    refine (Int.modEq_iff_dvd).mpr ⟨A * (m : ℤ), ?_⟩
    have h3 : ((2 ^ j : ℕ) : ℤ) * (A * (m : ℤ)) + P.u * (B * (m : ℤ)) = (m : ℤ) := by
      calc ((2 ^ j : ℕ) : ℤ) * (A * (m : ℤ)) + P.u * (B * (m : ℤ))
          = (((2 ^ j : ℕ) : ℤ) * A + P.u * B) * (m : ℤ) := by ring
        _ = 1 * (m : ℤ) := by rw [hAB]
        _ = (m : ℤ) := one_mul _
    linarith [h3]
  exact (Int.modEq_iff_dvd).mp (h1.trans h2)

/-- The frequency transport does not change the gcd with `2 ^ j`. -/
theorem gcd_eq_of_int_dvd_two (P : CuspParameters) (j m m' : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2)
    (hm : ((2 ^ j : ℕ) : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ)) :
    m.gcd (2 ^ j) = m'.gcd (2 ^ j) := by
  have hu : ¬ (2 : ℤ) ∣ P.u := not_int_two_dvd_u_of_factorization_pos P j hj hjp
  refine Nat.dvd_antisymm ?_ ?_
  · set g := m.gcd (2 ^ j)
    have hgm : g ∣ m := Nat.gcd_dvd_left m (2 ^ j)
    have hgn : g ∣ 2 ^ j := Nat.gcd_dvd_right m (2 ^ j)
    obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgn
    have hgmZ : (g : ℤ) ∣ (m : ℤ) := (Int.ofNat_dvd).mpr hgm
    have hgnZ : (g : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hgn
    have h1 : (g : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ) := dvd_trans hgnZ hm
    have h2 : (g : ℤ) ∣ P.u * (m' : ℤ) := by
      have h3 := dvd_sub hgmZ h1
      have h4 : (m : ℤ) - ((m : ℤ) - P.u * (m' : ℤ)) = P.u * (m' : ℤ) := by ring
      rwa [h4] at h3
    have h5 : ((2 : ℕ) : ℤ) ^ i ∣ P.u * (m' : ℤ) := by
      rw [← Int.natCast_pow, ← hgi]
      exact h2
    have h6 : ((2 : ℕ) : ℤ) ^ i ∣ (m' : ℤ) :=
      (int_pow_dvd_mul_iff_of_not_dvd Nat.prime_two hu).mp h5
    have h6' : ((2 ^ i : ℕ) : ℤ) ∣ (m' : ℤ) := by
      rwa [← Int.natCast_pow] at h6
    have h7 : 2 ^ i ∣ (m' : ℤ).natAbs := (Int.natCast_dvd).mp h6'
    rw [Int.natAbs_natCast] at h7
    have h8 : g ∣ m' := by
      rw [hgi]
      exact h7
    exact Nat.dvd_gcd h8 hgn
  · set g' := m'.gcd (2 ^ j)
    have hgm : g' ∣ m' := Nat.gcd_dvd_left m' (2 ^ j)
    have hgn : g' ∣ 2 ^ j := Nat.gcd_dvd_right m' (2 ^ j)
    have hgmZ : (g' : ℤ) ∣ (m' : ℤ) := (Int.ofNat_dvd).mpr hgm
    have hgnZ : (g' : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) := (Int.ofNat_dvd).mpr hgn
    have h1 : (g' : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ) := dvd_trans hgnZ hm
    have h2 : (g' : ℤ) ∣ P.u * (m' : ℤ) := dvd_mul_of_dvd_right hgmZ P.u
    have h3 : (g' : ℤ) ∣ (m : ℤ) := by
      have h4 := dvd_add h1 h2
      have h5 : ((m : ℤ) - P.u * (m' : ℤ)) + P.u * (m' : ℤ) = (m : ℤ) := by ring
      rwa [h5] at h4
    have h6 : g' ∣ m := (Int.ofNat_dvd).mp h3
    exact Nat.dvd_gcd h6 hgn

/-- The phase of one substituted term. -/
theorem phase_twoSub_term (P : CuspParameters) (j δ m m' : ℕ) (hn : 0 < 2 ^ j)
    (hm : ((2 ^ j : ℕ) : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ)) :
    phase ((m : ℝ) * (δ : ℝ) / ((2 ^ j : ℕ) : ℝ))
      = phase (-((m' : ℝ) * ((P.γ / 2 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)))
        * phase ((m' : ℝ) * ((twoSub P j δ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
  obtain ⟨t, ht⟩ := hm
  have hz := twoSub_int_modEq P j δ hn
  obtain ⟨s, hs⟩ := (Int.modEq_iff_dvd).mp hz
  have hnR : ((2 ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hmR : (m : ℝ) = (P.u : ℝ) * (m' : ℝ) + ((2 ^ j : ℕ) : ℝ) * (t : ℝ) := by
    have h1 : (m : ℤ) = P.u * (m' : ℤ) + ((2 ^ j : ℕ) : ℤ) * t := by linarith [ht]
    exact_mod_cast h1
  have hzR : (P.u : ℝ) * (δ : ℝ)
      = ((twoSub P j δ : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) * (s : ℝ) - ((P.γ / 2 : ℕ) : ℝ) := by
    have h1 : P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ)
        = ((twoSub P j δ : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ) * s := by linarith [hs]
    have h2 : ((P.u : ℝ) * (δ : ℝ) + ((P.γ / 2 : ℕ) : ℝ))
        = (((twoSub P j δ : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) * (s : ℝ)) := by
      have hc1 : ((P.u : ℝ) * (δ : ℝ) + ((P.γ / 2 : ℕ) : ℝ))
          = ((P.u * (δ : ℤ) + ((P.γ / 2 : ℕ) : ℤ) : ℤ) : ℝ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have hc2 : (((twoSub P j δ : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) * (s : ℝ))
          = ((((twoSub P j δ : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ) * s : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hc1, hc2, h1]
    linarith
  have hprod : (m : ℝ) * (δ : ℝ)
      = (m' : ℝ) * (((twoSub P j δ : ℕ) : ℝ) - ((P.γ / 2 : ℕ) : ℝ))
        + ((2 ^ j : ℕ) : ℝ) * ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by
    rw [hmR]
    calc ((P.u : ℝ) * (m' : ℝ) + ((2 ^ j : ℕ) : ℝ) * (t : ℝ)) * (δ : ℝ)
        = (m' : ℝ) * ((P.u : ℝ) * (δ : ℝ)) + ((2 ^ j : ℕ) : ℝ) * (t : ℝ) * (δ : ℝ) := by ring
      _ = (m' : ℝ) * (((twoSub P j δ : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) * (s : ℝ)
            - ((P.γ / 2 : ℕ) : ℝ))
            + ((2 ^ j : ℕ) : ℝ) * (t : ℝ) * (δ : ℝ) := by rw [hzR]
      _ = (m' : ℝ) * (((twoSub P j δ : ℕ) : ℝ) - ((P.γ / 2 : ℕ) : ℝ))
            + ((2 ^ j : ℕ) : ℝ) * ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by ring
  have hdiv : (m : ℝ) * (δ : ℝ) / ((2 ^ j : ℕ) : ℝ)
      = ((m' : ℝ) * ((twoSub P j δ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
        - ((m' : ℝ) * ((P.γ / 2 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
        + ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ)) := by
    have hcancel : ∀ x : ℝ, ((2 ^ j : ℕ) : ℝ) * x / ((2 ^ j : ℕ) : ℝ) = x := by
      intro x
      rw [div_eq_iff hnR]
      ring
    rw [hprod, add_div, hcancel, mul_sub, sub_div]
  have hint : ((m' : ℝ) * (s : ℝ) + (t : ℝ) * (δ : ℝ))
      = (((m' : ℤ) * s + t * (δ : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  have hsub : ((m' : ℝ) * ((twoSub P j δ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
      - ((m' : ℝ) * ((P.γ / 2 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
      = ((m' : ℝ) * ((twoSub P j δ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
        + (-((m' : ℝ) * ((P.γ / 2 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by ring
  rw [hdiv, hint]
  rw [phase_add, hsub, phase_add, phase_int, mul_one, mul_comm]

/-- The transported exponential sum over the 2-local admissible set, in the case
`2 ∣ P.γ`. -/
theorem sum_pAdmSetJ_two_eq (P : CuspParameters) (j m m' : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hγ : 2 ∣ P.γ)
    (hm : ((2 ^ j : ℕ) : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ)) :
    (∑ δ ∈ pAdmSetJ P 2 j, phase ((m : ℝ) * (δ : ℝ) / ((2 ^ j : ℕ) : ℝ)))
      = phase (-((m' : ℝ) * ((P.γ / 2 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)))
        * ∑ z ∈ sqSol 2 j (discTwo P),
            phase ((m' : ℝ) * (z : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
  have hn : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have himg : (pAdmSetJ P 2 j).image (twoSub P j) = sqSol 2 j (discTwo P) :=
    image_twoSub_pAdmSetJ_eq_sqSol P j hj hjp hγ
  have hinj : Set.InjOn (twoSub P j) (pAdmSetJ P 2 j) :=
    twoSub_injOn_pAdmSetJ P j hj hjp
  rw [← himg, Finset.sum_image hinj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  exact phase_twoSub_term P j δ m m' hn hm

/-- The transported sum has the same norm. -/
theorem norm_sum_pAdmSetJ_two_eq (P : CuspParameters) (j m m' : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hγ : 2 ∣ P.γ)
    (hm : ((2 ^ j : ℕ) : ℤ) ∣ (m : ℤ) - P.u * (m' : ℤ)) :
    ‖∑ δ ∈ pAdmSetJ P 2 j, phase ((m : ℝ) * (δ : ℝ) / ((2 ^ j : ℕ) : ℝ))‖
      = ‖∑ z ∈ sqSol 2 j (discTwo P),
          phase ((m' : ℝ) * (z : ℝ) / ((2 ^ j : ℕ) : ℝ))‖ := by
  rw [sum_pAdmSetJ_two_eq P j m m' hj hjp hγ hm, norm_mul, norm_phase, one_mul]

/-- The `p = 2` local bound at modulus `2 ^ j` for the actual 2-local admissible set, with
factor 2.  When `¬ 2 ∣ P.γ` the admissible set is empty and the sum vanishes; otherwise the
transported sum is bounded by `norm_sum_sqSol_le_two` with `¬ 4 ∣ discTwo P`. -/
theorem norm_sum_pAdmSetJ_two_le (P : CuspParameters) (j m : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) :
    ‖∑ δ ∈ pAdmSetJ P 2 j, phase ((m : ℝ) * (δ : ℝ) / ((2 ^ j : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (2 ^ j) : ℕ) : ℝ) := by
  by_cases hγ : 2 ∣ P.γ
  · obtain ⟨m', hm'⟩ := exists_freq_two P j m hj hjp
    rw [norm_sum_pAdmSetJ_two_eq P j m m' hj hjp hγ hm']
    have h1 := norm_sum_sqSol_le_two (D := discTwo P) (J := j) (m := m')
      (not_four_dvd_discTwo P j hj hjp)
    have h2 := gcd_eq_of_int_dvd_two P j m m' hj hjp hm'
    rw [h2]
    exact h1
  · have hempty : pAdmSetJ P 2 j = ∅ := pAdmSetJ_two_eq_empty_of_not_dvd_two P j hj hjp hγ
    rw [hempty, Finset.sum_empty, norm_zero]
    have h1 := one_le_two_mul_gcd (m := m) (n := 2 ^ j) (Nat.pow_pos (by norm_num))
    linarith

/-- The `p = 2` local bound at modulus `2 ^ k` for the lifts of the 2-local admissible set,
with factor 2.  The double sum is the one produced by `norm_sum_lift_le`; `sum_pAdmSetJ_lift_eq`
identifies it with the single sum over `pAdmSetJ P 2 k`. -/
theorem norm_sum_pAdmSetJ_two_lift_le (P : CuspParameters) (j k m : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hjk : j ≤ k) :
    ‖∑ δ ∈ pAdmSetJ P 2 j, ∑ t ∈ Finset.range (2 ^ (k - j)),
        phase ((m : ℝ) * ((δ + 2 ^ j * t : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (2 ^ k) : ℕ) : ℝ) := by
  have h := norm_sum_lift_le hjk (by norm_num : 0 < 2) (pAdmSetJ P 2 j) m 2 (by norm_num)
    (fun q => norm_sum_pAdmSetJ_two_le P j q hj hjp)
  exact h

/-!
## Blueprint step 10: identification of the lifted sums

`norm_sum_pAdmSetJ_lift_le`, `norm_sum_pAdmSetJ_two_lift_le` and `norm_sum_pAdmSet_lift_le`
bound the double sum over the lifts of the p-local admissible set at modulus `p ^ j` to
modulus `p ^ k`.  This chunk identifies that double sum with the single sum over the classes
below `p ^ k` satisfying `pAdm P p`.  That is the shape `norm_sum_addChar_crt_range`
consumes, with `pAdmSetJ_subset_range` supplying the containment in `Finset.range (p ^ k)`.
The assembly over the primes of `c` is not carried out here.
-/

/-- The prime-local part at `p` depends on `δ` only through `δ % p ^ j`, for every `j` with
`1 ≤ j` and `P.gcdWQ.factorization p ≤ j`. -/
theorem pAdm_iff_pAdm_mod_pow (P : CuspParameters) (p δ j : ℕ) (h1 : 1 ≤ j)
    (hj : P.gcdWQ.factorization p ≤ j) :
    pAdm P p δ ↔ pAdm P p (δ % p ^ j) :=
  pAdm_congr_mod P p δ (δ % p ^ j) j h1 hj (Nat.mod_modEq δ (p ^ j)).symm

/-- A lift `δ + p ^ j * t` with `δ < p ^ j` and `t < p ^ (k - j)` lies below `p ^ k`. -/
theorem lift_add_lt_pow {p j k δ t : ℕ} (hjk : j ≤ k) (hδ : δ < p ^ j)
    (ht : t < p ^ (k - j)) : δ + p ^ j * t < p ^ k := by
  have h1 : δ + p ^ j * t < p ^ j * (t + 1) := by
    calc δ + p ^ j * t < p ^ j + p ^ j * t := Nat.add_lt_add_right hδ (p ^ j * t)
      _ = p ^ j * (t + 1) := by ring
  have h2 : p ^ j * (t + 1) ≤ p ^ j * p ^ (k - j) :=
    Nat.mul_le_mul_left (p ^ j) (by omega)
  have h3 : p ^ j * p ^ (k - j) = p ^ k := by
    rw [← pow_add]; congr 1; omega
  have h4 : δ + p ^ j * t < p ^ j * p ^ (k - j) := Nat.lt_of_lt_of_le h1 h2
  rw [h3] at h4
  exact h4

/-- The quotient of `z < p ^ k` by `p ^ j` lies below `p ^ (k - j)` when `j ≤ k`. -/
theorem div_lt_pow_sub {p j k z : ℕ} (hjk : j ≤ k) (hz : z < p ^ k) :
    z / p ^ j < p ^ (k - j) := by
  have h3 : p ^ j * p ^ (k - j) = p ^ k := by
    rw [← pow_add]; congr 1; omega
  have h : z < p ^ j * p ^ (k - j) := by rw [h3]; exact hz
  exact Nat.div_lt_of_lt_mul h

/-- The lifts of the p-local admissible set at modulus `p ^ j` to modulus `p ^ k` are exactly
the classes below `p ^ k` satisfying `pAdm P p`. -/
theorem image_lift_eq_pAdmSetJ (P : CuspParameters) (p j k : ℕ) (hp : 0 < p) (h1 : 1 ≤ j)
    (hj : P.gcdWQ.factorization p ≤ j) (hjk : j ≤ k) :
    (pAdmSetJ P p j ×ˢ Finset.range (p ^ (k - j))).image (fun x => x.1 + p ^ j * x.2)
      = pAdmSetJ P p k := by
  apply Finset.ext
  intro z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, mem_pAdmSetJ]
  constructor
  · rintro ⟨x, ⟨⟨hδ, hδadm⟩, ht⟩, heq⟩
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact lift_add_lt_pow hjk hδ ht
    · rw [← heq]
      have hmod : x.1 + p ^ j * x.2 ≡ x.1 [MOD p ^ j] := by
        rw [Nat.ModEq, mul_comm (p ^ j) x.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hδ]
      exact (pAdm_congr_mod P p (x.1 + p ^ j * x.2) x.1 j h1 hj hmod).mpr hδadm
  · rintro ⟨hz, hzadm⟩
    refine ⟨(z % p ^ j, z / p ^ j), ⟨⟨Nat.mod_lt z (Nat.pow_pos hp), ?_⟩,
      div_lt_pow_sub hjk hz⟩, ?_⟩
    · exact (pAdm_iff_pAdm_mod_pow P p z j h1 hj).mp hzadm
    · rw [add_comm (z % p ^ j), Nat.div_add_mod]

/-- The lift map `x ↦ x.1 + p ^ j * x.2` is injective on the rectangle
`pAdmSetJ P p j ×ˢ range (p ^ (k - j))`. -/
theorem injOn_lift_finset (P : CuspParameters) (p j k : ℕ) (hp : 0 < p) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 + p ^ j * x.2)
      ((pAdmSetJ P p j ×ˢ Finset.range (p ^ (k - j)) : Finset (ℕ × ℕ))) := by
  intro x₁ h₁ x₂ h₂ h
  dsimp only at h
  simp only [Finset.mem_coe, Finset.mem_product, mem_pAdmSetJ, Finset.mem_range] at h₁ h₂
  have e₁ : (x₁.1 + p ^ j * x₁.2) % p ^ j = x₁.1 := by
    rw [mul_comm (p ^ j) x₁.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1.1]
  have e₂ : (x₂.1 + p ^ j * x₂.2) % p ^ j = x₂.1 := by
    rw [mul_comm (p ^ j) x₂.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1.1]
  have hδ : x₁.1 = x₂.1 := by
    calc x₁.1 = (x₁.1 + p ^ j * x₁.2) % p ^ j := e₁.symm
      _ = (x₂.1 + p ^ j * x₂.2) % p ^ j := by rw [h]
      _ = x₂.1 := e₂
  have ht : p ^ j * x₁.2 = p ^ j * x₂.2 := by
    rw [hδ] at h
    exact Nat.add_left_cancel h
  exact Prod.ext hδ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) ht)

/-- The double sum over the lifts of the p-local admissible set at modulus `p ^ j` to modulus
`p ^ k` is the single sum over `pAdmSetJ P p k`. -/
theorem sum_pAdmSetJ_lift_eq (P : CuspParameters) (p j k m : ℕ) (hp : 0 < p) (h1 : 1 ≤ j)
    (hj : P.gcdWQ.factorization p ≤ j) (hjk : j ≤ k) :
    ∑ δ ∈ pAdmSetJ P p j, ∑ t ∈ Finset.range (p ^ (k - j)),
        phase ((m : ℝ) * ((δ + p ^ j * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))
      = ∑ z ∈ pAdmSetJ P p k, phase ((m : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
  calc ∑ δ ∈ pAdmSetJ P p j, ∑ t ∈ Finset.range (p ^ (k - j)),
          phase ((m : ℝ) * ((δ + p ^ j * t : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))
      = ∑ x ∈ pAdmSetJ P p j ×ˢ Finset.range (p ^ (k - j)),
          phase ((m : ℝ) * ((x.1 + p ^ j * x.2 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) :=
        (Finset.sum_product (pAdmSetJ P p j) (Finset.range (p ^ (k - j)))
          (fun x : ℕ × ℕ =>
            phase ((m : ℝ) * ((x.1 + p ^ j * x.2 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)))).symm
    _ = ∑ z ∈ (pAdmSetJ P p j ×ˢ Finset.range (p ^ (k - j))).image
          (fun x : ℕ × ℕ => x.1 + p ^ j * x.2),
          phase ((m : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ)) :=
        (Finset.sum_image
          (f := fun z : ℕ => phase ((m : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ)))
          (g := fun x : ℕ × ℕ => x.1 + p ^ j * x.2)
          (injOn_lift_finset P p j k hp)).symm
    _ = ∑ z ∈ pAdmSetJ P p k, phase ((m : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
        rw [image_lift_eq_pAdmSetJ P p j k hp h1 hj hjk]

/-- The `j_p ≥ 1` local bound at modulus `p ^ k` for the actual p-local admissible set, with
factor 2. -/
theorem norm_sum_pAdmSetJ_k_le (P : CuspParameters) (p j k m : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hj : 1 ≤ j) (hjp : j = P.gcdWQ.factorization p) (hjk : j ≤ k) :
    ‖∑ z ∈ pAdmSetJ P p k, phase ((m : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (p ^ k) : ℕ) : ℝ) := by
  rw [← sum_pAdmSetJ_lift_eq P p j k m (Nat.Prime.pos hp) hj (le_of_eq hjp.symm) hjk]
  exact norm_sum_pAdmSetJ_lift_le P p j k m hp hp2 hj hjp hjk

/-- The `p = 2` local bound at modulus `2 ^ k` for the actual 2-local admissible set, with
factor 2. -/
theorem norm_sum_pAdmSetJ_two_k_le (P : CuspParameters) (j k m : ℕ) (hj : 1 ≤ j)
    (hjp : j = P.gcdWQ.factorization 2) (hjk : j ≤ k) :
    ‖∑ z ∈ pAdmSetJ P 2 k, phase ((m : ℝ) * (z : ℝ) / ((2 ^ k : ℕ) : ℝ))‖
      ≤ 2 * ((m.gcd (2 ^ k) : ℕ) : ℝ) := by
  rw [← sum_pAdmSetJ_lift_eq P 2 j k m (by norm_num) hj (le_of_eq hjp.symm) hjk]
  exact norm_sum_pAdmSetJ_two_lift_le P j k m hj hjp hjk

/-- `pAdmSet P p` is the `j = 1` case of `pAdmSetJ`. -/
theorem pAdmSetJ_one_eq_pAdmSet (P : CuspParameters) (p : ℕ) :
    pAdmSetJ P p 1 = pAdmSet P p := by
  apply Finset.ext
  intro y
  rw [mem_pAdmSetJ, mem_pAdmSet, pow_one]

/-- The `j_p = 0` local bound at modulus `p ^ k` for the actual p-local admissible set, with
factor 1. -/
theorem norm_sum_pAdmSet_k_le (P : CuspParameters) (p k n : ℕ) (hp : p.Prime)
    (hnp : ¬ p ∣ P.gcdWQ) (hk : 1 ≤ k) :
    ‖∑ z ∈ pAdmSetJ P p k, phase ((n : ℝ) * (z : ℝ) / ((p ^ k : ℕ) : ℝ))‖
      ≤ ((n.gcd (p ^ k) : ℕ) : ℝ) := by
  have h0 : P.gcdWQ.factorization p = 0 :=
    factorization_gcdWQ_eq_zero_of_not_dvd P p hp hnp
  have hj : P.gcdWQ.factorization p ≤ 1 := by omega
  rw [← sum_pAdmSetJ_lift_eq P p 1 k n (Nat.Prime.pos hp) le_rfl hj hk]
  rw [pAdmSetJ_one_eq_pAdmSet P p]
  simpa only [pow_one] using norm_sum_pAdmSet_lift_le P p k hp hnp hk n

/-!
## Blueprint step 11: assembly over the primes of `c`

`norm_sum_addChar_crt_range` splits the character sum over a rectangle of two coprime
moduli, and the local bounds of blueprint steps 7--10 bound the p-local sums at every
prime power `p ^ (P.modulusC.factorization p)`.  This chunk assembles the two.  For a set
`S` of primes dividing `P.modulusC` it collects the classes below `locMod P S` whose
prime-local parts all hold, and bounds the exponential sum over them by
`(∏ p ∈ S, localFactor P p) * gcd n (locMod P S)`, where `localFactor P p` is `1` when
`p ∤ P.gcdWQ` and `2` otherwise.  Taking `S = P.modulusC.primeFactors` gives the corrected
zero-frequency bound for `cuspKloostermanSum P A 0 n`.

The bound proved here is the corrected one, carrying the factor
`2 ^ P.gcdWQ.primeFactors.card`.  It is not the printed line of Deshouillers--Iwaniec
p.257.
-/

/-- The product of the prime powers of `P.modulusC` over a set of primes. -/
def locMod (P : CuspParameters) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (P.modulusC.factorization p)

/-- The local factor at `p`: `1` when `P.gcdWQ.factorization p = 0` and `2` otherwise. -/
def localFactor (P : CuspParameters) (p : ℕ) : ℝ :=
  if P.gcdWQ.factorization p = 0 then 1 else 2

/-- The classes below `locMod P S` whose prime-local parts all hold. -/
noncomputable def admRange (P : CuspParameters) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (locMod P S)).filter
    (fun y => ∀ p ∈ S,
      y % p ^ (P.modulusC.factorization p) ∈ pAdmSetJ P p (P.modulusC.factorization p))

/-- Membership in `admRange`, in the form given by the definition. -/
theorem mem_admRange (P : CuspParameters) (S : Finset ℕ) (y : ℕ) :
    y ∈ admRange P S ↔
      y < locMod P S ∧
        ∀ p ∈ S, y % p ^ (P.modulusC.factorization p) ∈
          pAdmSetJ P p (P.modulusC.factorization p) := by
  classical
  unfold admRange
  rw [Finset.mem_filter, Finset.mem_range]

/-- `admRange P S` is contained in `range (locMod P S)`. -/
theorem admRange_subset_range (P : CuspParameters) (S : Finset ℕ) :
    admRange P S ⊆ Finset.range (locMod P S) := by
  classical
  unfold admRange
  exact Finset.filter_subset _ _

/-- A residue modulo `p ^ k` lies in `pAdmSetJ P p k` exactly when the original class
satisfies `pAdm P p`, for `k` at least `1` and at least `P.gcdWQ.factorization p`. -/
theorem mem_pAdmSetJ_of_mod {P : CuspParameters} {p k y : ℕ} (hp : 0 < p) (hk : 1 ≤ k)
    (hj : P.gcdWQ.factorization p ≤ k) :
    y % p ^ k ∈ pAdmSetJ P p k ↔ pAdm P p y := by
  rw [mem_pAdmSetJ]
  refine ⟨fun h => (pAdm_iff_pAdm_mod_pow P p y k hk hj).mpr h.2, fun h => ?_⟩
  exact ⟨Nat.mod_lt y (Nat.pow_pos hp), (pAdm_iff_pAdm_mod_pow P p y k hk hj).mp h⟩

/-- Membership in `admRange`, in the form used by the assembly: the prime-local predicates
are evaluated on the class itself. -/
theorem mem_admRange_iff (P : CuspParameters) (S : Finset ℕ)
    (hS : S ⊆ P.modulusC.primeFactors) (y : ℕ) :
    y ∈ admRange P S ↔ y < locMod P S ∧ ∀ p ∈ S, pAdm P p y := by
  rw [mem_admRange]
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun p hp => ?_⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hk : 1 ≤ P.modulusC.factorization p :=
      one_le_factorization_of_mem_primeFactors P (hS hp)
    exact (mem_pAdmSetJ_of_mod (Nat.Prime.pos hprime) hk
      (factorization_gcdWQ_le P p hprime)).mp (h p hp)
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun p hp => ?_⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hk : 1 ≤ P.modulusC.factorization p :=
      one_le_factorization_of_mem_primeFactors P (hS hp)
    exact (mem_pAdmSetJ_of_mod (Nat.Prime.pos hprime) hk
      (factorization_gcdWQ_le P p hprime)).mpr (h p hp)

/-- The local bound at the exponent of `P.modulusC`: with `p` a prime dividing
`P.modulusC`, the sum over `pAdmSetJ P p (P.modulusC.factorization p)` is bounded by
`localFactor P p * gcd m (p ^ P.modulusC.factorization p)`. -/
theorem norm_sum_pAdmSetJ_modulusC_le (P : CuspParameters) (p : ℕ)
    (hp : p ∈ P.modulusC.primeFactors) (m : ℕ) :
    ‖∑ z ∈ pAdmSetJ P p (P.modulusC.factorization p),
        phase ((m : ℝ) * (z : ℝ) / ((p ^ P.modulusC.factorization p : ℕ) : ℝ))‖
      ≤ localFactor P p * ((m.gcd (p ^ P.modulusC.factorization p) : ℕ) : ℝ) := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ P.modulusC.factorization p := one_le_factorization_of_mem_primeFactors P hp
  by_cases hdvd : p ∣ P.gcdWQ
  · have hjp : 1 ≤ P.gcdWQ.factorization p := by
      have h1 : p ^ 1 ∣ P.gcdWQ := by rwa [pow_one]
      exact (Nat.Prime.pow_dvd_iff_le_factorization hprime (ne_of_gt P.gcdWQ_pos)).mp h1
    have hjk : P.gcdWQ.factorization p ≤ P.modulusC.factorization p :=
      factorization_gcdWQ_le P p hprime
    have hne : P.gcdWQ.factorization p ≠ 0 := by omega
    have hfac : localFactor P p = 2 := by
      unfold localFactor
      simp [hne]
    rw [hfac]
    by_cases hp2 : p = 2
    · subst hp2
      exact norm_sum_pAdmSetJ_two_k_le P (P.gcdWQ.factorization 2)
        (P.modulusC.factorization 2) m hjp rfl hjk
    · exact norm_sum_pAdmSetJ_k_le P p (P.gcdWQ.factorization p)
        (P.modulusC.factorization p) m hprime hp2 hjp rfl hjk
  · have h0 : P.gcdWQ.factorization p = 0 :=
      factorization_gcdWQ_eq_zero_of_not_dvd P p hprime hdvd
    have hfac : localFactor P p = 1 := by
      unfold localFactor
      simp [h0]
    rw [hfac, one_mul]
    exact norm_sum_pAdmSet_k_le P p (P.modulusC.factorization p) m hprime hdvd hk

/-- The assembly over a set of primes dividing `P.modulusC`. -/
theorem norm_sum_admRange_le (P : CuspParameters) :
    ∀ (S : Finset ℕ), S ⊆ P.modulusC.primeFactors → ∀ n : ℕ,
      ‖∑ y ∈ admRange P S,
          phase ((n : ℝ) * (y : ℝ) / ((locMod P S : ℕ) : ℝ))‖
        ≤ (∏ p ∈ S, localFactor P p) * ((n.gcd (locMod P S) : ℕ) : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ n
    have hmod : locMod P ∅ = 1 := by simp [locMod]
    have hadm : admRange P ∅ = Finset.range 1 := by
      classical
      unfold admRange
      rw [hmod]
      ext y
      simp
    rw [hadm, hmod, Finset.sum_range_one]
    have harg : (n : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by simp
    have hph : phase ((n : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
      rw [harg, phase_zero]
    rw [hph]
    simp
  | insert a s ha ih =>
    intro hs n
    have haP : a ∈ P.modulusC.primeFactors := hs (Finset.mem_insert_self a s)
    have hsP : s ⊆ P.modulusC.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
    have hprime : a.Prime := Nat.prime_of_mem_primeFactors haP
    have hk1 : 1 ≤ P.modulusC.factorization a := one_le_factorization_of_mem_primeFactors P haP
    have hmod : locMod P (insert a s)
        = a ^ P.modulusC.factorization a * locMod P s := by
      unfold locMod
      exact Finset.prod_insert ha
    have hpos1 : 0 < a ^ P.modulusC.factorization a := Nat.pow_pos (Nat.Prime.pos hprime)
    have hpos2 : 0 < locMod P s := by
      unfold locMod
      refine Finset.prod_pos (fun p hp => ?_)
      exact Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (hsP hp)))
    have : NeZero (a ^ P.modulusC.factorization a) := ⟨ne_of_gt hpos1⟩
    have : NeZero (locMod P s) := ⟨ne_of_gt hpos2⟩
    have : NeZero (a ^ P.modulusC.factorization a * locMod P s) :=
      ⟨ne_of_gt (Nat.mul_pos hpos1 hpos2)⟩
    have hcop : (a ^ P.modulusC.factorization a).Coprime (locMod P s) := by
      unfold locMod
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hsP hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      have hcop' : a.Coprime p := by
        rw [Nat.Prime.coprime_iff_not_dvd hprime]
        intro hdvd
        have heq : p = a := (Nat.Prime.dvd_iff_eq hpp (Nat.Prime.ne_one hprime)).mp hdvd
        exact hne heq.symm
      exact (hcop'.pow_right (P.modulusC.factorization p)).pow_left
        (P.modulusC.factorization a)
    have hrect : ∀ δ : ZMod (a ^ P.modulusC.factorization a * locMod P s),
        (δ.val % (a ^ P.modulusC.factorization a) ∈
            pAdmSetJ P a (P.modulusC.factorization a) ∧
          δ.val % locMod P s ∈ admRange P s)
          ↔ δ.val ∈ admRange P (insert a s) := by
      intro δ
      have hval : δ.val < locMod P (insert a s) := by
        rw [hmod]
        exact ZMod.val_lt δ
      have hmodlt : δ.val % locMod P s < locMod P s := Nat.mod_lt _ hpos2
      have haadm : δ.val % (a ^ P.modulusC.factorization a) ∈
          pAdmSetJ P a (P.modulusC.factorization a) ↔ pAdm P a δ.val :=
        mem_pAdmSetJ_of_mod (Nat.Prime.pos hprime) hk1 (factorization_gcdWQ_le P a hprime)
      have hpadm : ∀ p ∈ s, pAdm P p (δ.val % locMod P s) ↔ pAdm P p δ.val := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hsP hp)
        have hkp : 1 ≤ P.modulusC.factorization p :=
          one_le_factorization_of_mem_primeFactors P (hsP hp)
        have hjp : P.gcdWQ.factorization p ≤ P.modulusC.factorization p :=
          factorization_gcdWQ_le P p hpp
        have hdvd : p ^ (P.modulusC.factorization p) ∣ locMod P s :=
          Finset.dvd_prod_of_mem (fun q => q ^ (P.modulusC.factorization q)) hp
        have hmod' : (δ.val % locMod P s) % p ^ (P.modulusC.factorization p)
            = δ.val % p ^ (P.modulusC.factorization p) :=
          Nat.mod_mod_of_dvd δ.val hdvd
        have h1 := pAdm_iff_pAdm_mod_pow P p δ.val (P.modulusC.factorization p) hkp hjp
        have h2 := pAdm_iff_pAdm_mod_pow P p (δ.val % locMod P s)
          (P.modulusC.factorization p) hkp hjp
        rw [h2, hmod', ← h1]
      constructor
      · rintro ⟨ha', hb'⟩
        rw [mem_admRange_iff P (insert a s) hs]
        refine ⟨hval, ?_⟩
        rw [Finset.forall_mem_insert a s (fun p => pAdm P p δ.val)]
        refine ⟨haadm.mp ha', fun p hp => ?_⟩
        have hb'' := (mem_admRange_iff P s hsP (δ.val % locMod P s)).mp hb'
        exact (hpadm p hp).mp (hb''.2 p hp)
      · intro h
        rw [mem_admRange_iff P (insert a s) hs] at h
        rw [Finset.forall_mem_insert a s (fun p => pAdm P p δ.val)] at h
        refine ⟨haadm.mpr h.2.1, ?_⟩
        rw [mem_admRange_iff P s hsP (δ.val % locMod P s)]
        refine ⟨hmodlt, fun p hp => ?_⟩
        exact (hpadm p hp).mpr (h.2.2 p hp)
    have hB : admRange P (insert a s) ⊆
        Finset.range (a ^ P.modulusC.factorization a * locMod P s) := by
      rw [← hmod]
      exact admRange_subset_range P (insert a s)
    have hsum : (∑ y ∈ admRange P (insert a s),
        phase ((n : ℝ) * (y : ℝ) / ((locMod P (insert a s) : ℕ) : ℝ)))
      = ∑ δ : ZMod (a ^ P.modulusC.factorization a * locMod P s),
          if δ.val % (a ^ P.modulusC.factorization a) ∈
              pAdmSetJ P a (P.modulusC.factorization a) ∧
            δ.val % locMod P s ∈ admRange P s
            then addChar (a ^ P.modulusC.factorization a * locMod P s) n δ else 0 := by
      rw [hmod]
      rw [← sum_addChar_of_mem_val (admRange P (insert a s)) hB n]
      refine Finset.sum_congr rfl (fun δ _ => ?_)
      by_cases h : δ.val ∈ admRange P (insert a s)
      · have h' : δ.val % (a ^ P.modulusC.factorization a) ∈
            pAdmSetJ P a (P.modulusC.factorization a) ∧
          δ.val % locMod P s ∈ admRange P s := (hrect δ).mpr h
        simp only [h, h', and_true, ↓reduceIte]
      · have h' : ¬ (δ.val % (a ^ P.modulusC.factorization a) ∈
            pAdmSetJ P a (P.modulusC.factorization a) ∧
          δ.val % locMod P s ∈ admRange P s) := fun hc => h ((hrect δ).mp hc)
        simp only [h, h', ↓reduceIte]
    have hbound := norm_sum_addChar_crt_range (n := n) hcop
      (pAdmSetJ P a (P.modulusC.factorization a)) (admRange P s)
      (pAdmSetJ_subset_range P a (P.modulusC.factorization a))
      (admRange_subset_range P s)
      (localFactor P a) (∏ p ∈ s, localFactor P p)
      (fun m => norm_sum_pAdmSetJ_modulusC_le P a haP m)
      (fun m => ih hsP m)
    rw [← hsum] at hbound
    rw [← hmod] at hbound
    have hprod : (∏ p ∈ insert a s, localFactor P p)
        = localFactor P a * ∏ p ∈ s, localFactor P p := Finset.prod_insert ha
    rw [hprod]
    exact hbound

/-- The product of the local factors over a set of primes is `2 ^ card` of the primes at
which `P.gcdWQ` has positive valuation. -/
theorem prod_localFactor (P : CuspParameters) (S : Finset ℕ) :
    (∏ p ∈ S, localFactor P p)
      = 2 ^ (S.filter (fun p => P.gcdWQ.factorization p ≠ 0)).card := by
  have h1 : ∀ p : ℕ, localFactor P p
      = 2 ^ (if P.gcdWQ.factorization p ≠ 0 then (1 : ℕ) else 0) := by
    intro p
    unfold localFactor
    by_cases hp : P.gcdWQ.factorization p = 0
    · simp [hp]
    · simp [hp]
  rw [Finset.prod_congr rfl (fun p _ => h1 p)]
  rw [Finset.prod_pow_eq_pow_sum S (fun p => if P.gcdWQ.factorization p ≠ 0 then 1 else 0) 2]
  rw [← Finset.card_filter (fun p => P.gcdWQ.factorization p ≠ 0) S]

/-- The primes of `P.modulusC` at which `P.gcdWQ` has positive valuation are exactly the
primes of `P.gcdWQ`. -/
theorem filter_primeFactors_eq (P : CuspParameters) :
    P.modulusC.primeFactors.filter (fun p => P.gcdWQ.factorization p ≠ 0)
      = P.gcdWQ.primeFactors := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hprime, _, _⟩, hfac⟩
    refine ⟨hprime, ?_, ne_of_gt P.gcdWQ_pos⟩
    have hge : 1 ≤ P.gcdWQ.factorization p := by omega
    have hfpow : p ^ (P.gcdWQ.factorization p) ∣ P.gcdWQ :=
      (Nat.Prime.pow_dvd_iff_le_factorization hprime (ne_of_gt P.gcdWQ_pos)).mpr le_rfl
    have hstep : p ^ 1 ∣ p ^ (P.gcdWQ.factorization p) := Nat.pow_dvd_pow p hge
    rw [pow_one] at hstep
    exact hstep.trans hfpow
  · rintro ⟨hprime, hdg, _⟩
    refine ⟨⟨hprime, hdg.trans (gcdWQ_dvd_modulusC P), ne_of_gt P.modulusC_pos⟩, ?_⟩
    have h1 : p ^ 1 ∣ P.gcdWQ := by rwa [pow_one]
    have hge : 1 ≤ P.gcdWQ.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hprime (ne_of_gt P.gcdWQ_pos)).mp h1
    have hpos : 0 < P.gcdWQ.factorization p := by omega
    exact Nat.ne_of_gt hpos

/-- The product of the prime powers of `P.modulusC` over all its primes is `P.modulusC`. -/
theorem locMod_primeFactors_eq (P : CuspParameters) :
    locMod P P.modulusC.primeFactors = P.modulusC := by
  unfold locMod
  exact (Nat.prod_primeFactors_pow_factorization (ne_of_gt P.modulusC_pos)).symm

/-- The admissible delta classes are the classes of `admRange` over all the primes of
`P.modulusC`. -/
theorem deltaSet_eq_admRange (P : CuspParameters) :
    P.deltaSet = admRange P P.modulusC.primeFactors := by
  classical
  ext y
  rw [mem_admRange_iff P _ (Finset.Subset.refl _) y]
  simp only [CuspParameters.deltaSet, Finset.mem_filter, Finset.mem_range]
  rw [deltaAdmissible_iff_forall_pAdm, locMod_primeFactors_eq]

/-- The corrected zero-frequency bound for the cusp Kloosterman kernel. -/
theorem norm_cuspKloostermanSum_zero_le (P : CuspParameters) (A : AlphaSelector P) (n : ℕ) :
    ‖cuspKloostermanSum P A 0 n‖
      ≤ 2 ^ P.gcdWQ.primeFactors.card * ((n.gcd P.modulusC : ℕ) : ℝ) := by
  rw [norm_cuspKloostermanSum_zero, deltaSet_eq_admRange P]
  have hbound := norm_sum_admRange_le P P.modulusC.primeFactors (Finset.Subset.refl _) n
  rw [locMod_primeFactors_eq P] at hbound
  rw [prod_localFactor P P.modulusC.primeFactors, filter_primeFactors_eq P] at hbound
  exact hbound

end DIZeroFrequency
end GoldbachCircleToolkit
