import Mathlib

/-
Task L-goldbach-red2-semiprime-tail-budget-two-thirds.

Target: among the central fifth-root-rough candidates C N, the primes p whose complement
N - p = q * r is a semiprime with smaller prime factor q > N^(201/1000) number at most
(2/3 - 39/1000) * |C N| for all large even N.

Work plan and status (local notes, kept in sync with the proof below).

Step 1 (done below, pure combinatorics): fiber decomposition.
  semi N ⊆ ⋃_{q ∈ Q N} fiber N q, where Q N collects the admissible small factors
  (prime, q^1000 > N^201, q*q ≤ N), and every fiber injects via p ↦ (N - p) / q into
  cof N q := { r ≤ 2N/(3q) : r prime ∧ N - q*r prime }.
  Hence |semi N| ≤ ∑_{q ∈ Q N} |cof N q|.

Step 2 (analytic input, not yet done): bound each |cof N q|.
  The verified module Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep002 gives, for
  X ≥ X0, b = N, e = q, σ = -1 and Coprime q N:
    |cof N q| ≤ (4 + ε) * Sstar N * rho q * X / (log X)^2 with X = 2N/(3q).
  Dep001 gives |C N| ≥ ((4/3) log(3/2) - ε) * H N with H N = 2 C₂ D N N / (log N)^2.
  Summing Dep002 over q = N^θ, 0.201 < θ ≤ 1/2, with ∑ 1/q over a band ≈ dθ/θ, yields
    |semi N| / |C N| ≲ (4 * (2/3) / ((4/3) log (3/2))) * ∫_{0.201}^{1/2} dθ / (θ (1-θ)^2)
                     ≈ 4.93 * 2.13 ≈ 10.5,
  which is consistent with the verified single-band results (0.039 per band of width
  0.001 near θ = 0.2) but far above the required 2/3 - 0.039 ≈ 0.628.
  So Dep002 alone cannot close the task. What is missing is a sieve upper bound that
  (a) counts r in the window (N/(3q), 2N/(3q)] rather than r ≤ 2N/(3q) (factor 2),
  (b) has constant close to the true 2 C₂ rather than 8 C₂ (factor 4), i.e. a linear-sieve
      upper bound F(s) at level (N/q)^(1/2) or Chen's switching with Richert weights, and
  (c) a sharper lower bound for |C N| than (4/3) log(3/2) ≈ 0.54 (true value ≈ 0.94).
  Any two of the three would still leave the ratio above 1; all three are needed.

Step 3 (2026-12-10, quantitative obstruction). Heuristic densities of N^(1/5)-rough n ~ N by
  number of prime factors, in units of the prime density, from the exponent integrals
  (sum of exponents 1, each exponent ≥ 1/5):
    P = 1, T2 = log 4 = 1.386 (T2' with q > N^0.201: 1.380), T3 = 0.406, T4 = 0.015,
    M = 2.807 = 5 ω(5)  (Buchstab check passes).
  So the target ratio T2'/M ≈ 0.492 against the required 0.628: the statement is expected
  to be true with slack factor 1.28 only.
  Consequences for any sieve route (upper bound for T2' times lower bound for M):
    lower-bound sieve for M at level N^θ, z = N^(1/5), s = 5θ, f(s) = 2 e^γ log(s-1)/s:
      θ = 1/2 : f = 0.578 (Dep001 matches this),  θ = 4/7 : 0.772,  θ = 5/8 : 0.859,  θ = 0.7 : 0.933.
    the upper bound for T2' must then be within factor 0.628 f(s)/0.492, i.e. within
      1.10 (θ = 5/8) to 1.19 (θ = 0.7) of its true value.
  T2' counts p prime with N - p = q r, q, r prime: a prime-pair count. Every known upper
  bound for such counts loses at least the parity factor 2 (Selberg 4, Chen 3.92, Wu 3.40
  relative to the expected value), and no asymptotic is known even under GRH. Dropping one
  primality condition (Brun–Titchmarsh in the progression N mod q) loses a factor log N.
  Writing T2' ≤ M - P - T3 - T4 instead needs lower bounds for P (Goldbach itself) or for
  T3 + T4 (again prime-pair lower bounds through the last prime factor).
  Conclusion: the frozen statement is as hard as the parity barrier for binary problems;
  no sieve-theoretic route with current inputs can close it. The combinatorial reduction
  below stays valid for whoever supplies an asymptotic for the fibers.

Step 4 (2026-12-10, Liouville reformulation, proved below). Since every complement on C N has
  at most four prime factors, 1 + λ(N - p) = 2 exactly on the even-Ω part, so
    2 |semi N| ≤ |C N| + ∑_{p ∈ C N} λ(N - p),
  and the frozen target follows from the single premise LiouvillePremise:
    ∑_{p ∈ C N} λ(N - p) ≤ (2 (2/3 - 39/1000) - 1) |C N| = 0.2554 |C N|  (N large, even).
  Numerically (N ≤ 3·10^6) the ratio T2'/|C| is 0.484–0.489 and P/|C| ≈ 0.39–0.41, i.e.
  ∑ λ / |C| ≈ -0.03, so the premise holds with large margin, but it is stronger than the open
  flagship L-goldbach-rough-fifth-liouville (which asks (2/5 - η) |C N|).

  What the verified library offers (checked 2026-12-10) and why it does not reach the premise:
  - Binary Liouville over all p < N: KcTargetThm14Liouville (|∑_{p<N} λ(N-p)| ≤ δ π(N)),
    KcOmegaTargetMobiusRate (rate (log N)^(-(1/2-ε)) under a zero-free strip, available from
    New.grh), LiouvilleReflectedMoments (subintervals, moduli q, d ≤ log N, saving 1/log log N).
    These are sums of size π(N) ~ N/log N, while |C N| ~ N/log² N, and none carries the
    N^(1/5)-rough restriction; sieving it in needs λ-twisted equidistribution in progressions
    with moduli up to N^(1/5) and a log-power saving, which no module provides.
  - Rough-restricted Liouville: BlueLiouvilleLoglogRoughV2 sieves only to z = κ log log N.
  - Fixed-shift results (LiouvilleShiftedPrimes, ShiftedPrimeSquareLayers, Lü–Wang–Wu method)
    hard-code the shift 2 in the diagonal equation det = 2(a-b) and in the delta-method window
    |2(a-b)| ≤ 8Y; they are not uniform in a shift of size x.
  - RedTeamALiouvilleFamilyShadow is a formal countermodel: Pass-family information alone
    cannot detect pairs, so the route needs genuinely new bilinear input on N - p.
  - Chen switching (ChenG3SwitchedUpper) covers only q ≥ N^τ with τ > 1/3, with constant
    8 log((1-τ)/τ), too weak for the whole range q > N^0.201.
  Step 5 (2026-12-10, what LiouvillePremise needs). Split the rough indicator with a
  Rosser lower-bound weight w⁻ ≤ 1_rough at level D = N^θ, z = N^(1/5), s = 5θ:
    ∑_{p∈win} λ(N-p) 1_rough(N-p) = ∑ λ w⁻ + ∑ λ (1_rough - w⁻) ≤ ∑ λ w⁻ + (|C N| - ∑ w⁻).
  The first term needs λ-twisted equidistribution of N - p in progressions to moduli N^θ
  with a log-power saving (not in the library, not in the literature). The second is at most
  (F(s) - f(s)) times the expected mass, and |C N| ≤ F(s) times it, so the premise closes
  only if f(s)/F(s) ≥ 1 - 0.2554 = 0.7446, i.e. θ ≥ 5/8 (f/F = 0.405 at θ = 1/2, 0.619 at
  4/7, 0.693 at 3/5, 0.751 at 5/8). Using the upper weight instead needs θ ≥ 0.66. So
  both a level of distribution 5/8 for N - p with well-factorable weights (the open tasks
  pascadi-2025-triply-well-factorable-5over8 and maynard-2025-uniform-ap-and-pascadi-smooth-
  5over8; the library has level 1/2 only) and the twisted estimate are required.
  Status: Steps 1 and 4 are verified reductions; the main theorem is sorry only through
  LiouvillePremise, and no route with the available or published inputs closes it.

Static guard reminders for this file: no double quotes, no a%b, no native_decide,
no non-simp attributes, no set_option other than limits.
-/

namespace Red2TailTwoThirds

open Finset
open scoped Classical

/-- Central fifth-root-rough candidates, exactly as in the frozen statement. -/
def C (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)

/-- Candidates whose complement is a semiprime with smaller factor beyond the first band. -/
noncomputable def semi (N : ℕ) : Finset ℕ :=
  (C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
    N-p = q*r ∧ N^201 < q^1000)

/-- Admissible small factors. -/
def Q (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun q => q.Prime ∧ N^201 < q^1000 ∧ q*q ≤ N)

/-- The fiber of `semi` over a fixed small factor `q`. -/
noncomputable def fiber (N q : ℕ) : Finset ℕ :=
  (C N).filter (fun p => ∃ r : ℕ, r.Prime ∧ q ≤ r ∧ N - p = q*r)

/-- Cofactors `r ≤ 2N/(3q)` with `r` and `N - q r` prime; this is the set bounded by the
verified sieve input Dep002 (with `b = N`, `e = q`, `σ = -1`). -/
def cof (N q : ℕ) : Finset ℕ :=
  (Finset.range (2*N/(3*q) + 1)).filter
    (fun r => r.Prime ∧ Nat.Prime (Int.toNat ((N:ℤ) + (-1) * (q:ℤ) * (r:ℤ))))

lemma semi_subset_biUnion (N : ℕ) : semi N ⊆ (Q N).biUnion (fun q => fiber N q) := by
  classical
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨hpC, q, r, hq, hr, hqr, hNp, hband⟩ := hp'
  have hpN : p < N := by
    have := hpC
    simp only [C, Finset.mem_filter, Finset.mem_range] at this
    exact this.1
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · simp only [Q, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hq, hband, ?_⟩
    · have h1 : q ≤ q * r := Nat.le_mul_of_pos_right q hr.pos
      omega
    · have h1 : q * q ≤ q * r := Nat.mul_le_mul_left q hqr
      omega
  · simp only [fiber, Finset.mem_filter]
    exact ⟨hpC, r, hr, hqr, hNp⟩

lemma fiber_card_le_cof (N q : ℕ) (hq : 0 < q) : (fiber N q).card ≤ (cof N q).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p => (N - p) / q)
  · intro p hp
    have hp : p ∈ fiber N q := hp
    obtain ⟨hpC, r, hr, -, hNp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpN, hprime, h3, -, -, -⟩ := Finset.mem_filter.mp hpC
    have hpN : p < N := Finset.mem_range.mp hpN
    have hdiv : (N - p) / q = r := by
      rw [hNp]; exact Nat.mul_div_cancel_left r hq
    show (N - p) / q ∈ cof N q
    rw [hdiv]
    unfold cof
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hr, ?_⟩
    · apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have e : r * (3 * q) = 3 * (q * r) := by ring
      omega
    · have hcast : ((N - p : ℕ) : ℤ) = (q : ℤ) * (r : ℤ) := by exact_mod_cast hNp
      rw [Nat.cast_sub hpN.le] at hcast
      have e : (N:ℤ) + (-1) * (q:ℤ) * (r:ℤ) = (p : ℤ) := by linarith
      rw [e]
      simpa using hprime
  · intro p hp p' hp' h
    have hp : p ∈ fiber N q := hp
    have hp' : p' ∈ fiber N q := hp'
    obtain ⟨hpC, r, -, -, hNp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpC', r', -, -, hNp'⟩ := Finset.mem_filter.mp hp'
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hpC).1
    have hpN' : p' < N := Finset.mem_range.mp (Finset.mem_filter.mp hpC').1
    have e1 : (N - p) / q = r := by rw [hNp]; exact Nat.mul_div_cancel_left r hq
    have e2 : (N - p') / q = r' := by rw [hNp']; exact Nat.mul_div_cancel_left r' hq
    have h' : (N - p) / q = (N - p') / q := h
    rw [e1, e2] at h'
    subst h'
    omega

/-- Step 1: the semiprime count is bounded by the sum of the sieve fibers. -/
theorem semi_card_le_sum (N : ℕ) :
    (semi N).card ≤ ∑ q ∈ Q N, (cof N q).card := by
  classical
  calc (semi N).card
      ≤ ((Q N).biUnion (fun q => fiber N q)).card :=
        Finset.card_le_card (semi_subset_biUnion N)
    _ ≤ ∑ q ∈ Q N, (fiber N q).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ Q N, (cof N q).card := by
        apply Finset.sum_le_sum
        intro q hq
        have hq0 : 0 < q := by
          simp only [Q, Finset.mem_filter] at hq
          exact hq.2.1.pos
        exact fiber_card_le_cof N q hq0

/-! ### Step 4: Liouville reformulation.

On `C N` every complement `N - p` is `N^(1/5)`-rough and below `N`, so it has at most four
prime factors, and `semi N` sits inside the part with exactly two. Since
`1 + λ(N - p) = 2` there and `1 + λ ≥ 0` everywhere, the semiprime count is controlled by
the Liouville sum over `C N`. The frozen target therefore follows from the single premise
`∑_{p ∈ C N} λ(N - p) ≤ (2 (2/3 - 39/1000) - 1) |C N| = 0.2554 |C N|`, which is the
missing analytic input (compare the open flagship `rough-fifth-liouville`, asking for
`(2/5 - η) |C N|`). -/

lemma liouville_eq_one_of_mem_semi {N p : ℕ} (hp : p ∈ semi N) :
    (ArithmeticFunction.liouville (N - p) : ℝ) = 1 := by
  obtain ⟨-, q, r, hq, hr, -, hNp, -⟩ := Finset.mem_filter.mp hp
  have h : ArithmeticFunction.liouville (q * r) = 1 := by
    rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hq.ne_zero,
      ArithmeticFunction.liouville_apply hr.ne_zero, ArithmeticFunction.cardFactors_apply_prime hq,
      ArithmeticFunction.cardFactors_apply_prime hr]
    norm_num
  rw [hNp, h]
  simp

lemma neg_one_le_liouville (n : ℕ) : (-1 : ℝ) ≤ (ArithmeticFunction.liouville n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast
    rcases neg_one_pow_eq_or ℝ (ArithmeticFunction.cardFactors n) with h | h <;> simp [h]

/-- Liouville reformulation: `2 |semi N| ≤ |C N| + ∑_{p ∈ C N} λ(N - p)`. -/
theorem two_mul_semi_card_le (N : ℕ) :
    2 * ((semi N).card : ℝ) ≤
      ((C N).card : ℝ) + ∑ p ∈ C N, (ArithmeticFunction.liouville (N - p) : ℝ) := by
  have hsub : semi N ⊆ C N := Finset.filter_subset _ _
  have h1 : ((C N).card : ℝ) + ∑ p ∈ C N, (ArithmeticFunction.liouville (N - p) : ℝ)
      = ∑ p ∈ C N, (1 + (ArithmeticFunction.liouville (N - p) : ℝ)) := by
    rw [Finset.sum_add_distrib]
    simp
  have h2 : ∑ p ∈ semi N, (1 + (ArithmeticFunction.liouville (N - p) : ℝ))
      ≤ ∑ p ∈ C N, (1 + (ArithmeticFunction.liouville (N - p) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => by linarith [neg_one_le_liouville (N - p)])
  have h3 : ∑ p ∈ semi N, (1 + (ArithmeticFunction.liouville (N - p) : ℝ))
      = 2 * ((semi N).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [liouville_eq_one_of_mem_semi hp])]
    simp [Finset.sum_const]
    ring
  linarith

/-- The one missing analytic premise: a Liouville bound over the central rough candidates. -/
def LiouvillePremise : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    ∑ p ∈ C N, (ArithmeticFunction.liouville (N - p) : ℝ) ≤
      (2 * (2/3 - 39/1000) - 1 : ℝ) * ((C N).card : ℝ)

/-- The frozen target follows from `LiouvillePremise`. -/
theorem main_of_liouville (h : LiouvillePremise) : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (((C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
        N-p = q*r ∧ N^201 < q^1000)).card : ℝ) ≤ (2/3-39/1000 : ℝ) * ((C N).card : ℝ)) := by
  obtain ⟨N₀, hN₀, hL⟩ := h
  refine ⟨N₀, hN₀, fun N hN hev => ?_⟩
  have h1 := two_mul_semi_card_le N
  have h2 := hL N hN hev
  change ((semi N).card : ℝ) ≤ (2/3-39/1000 : ℝ) * ((C N).card : ℝ)
  linarith

end Red2TailTwoThirds

-- The frozen target itself is intentionally not restated here: it follows from
-- `Red2TailTwoThirds.main_of_liouville` once `LiouvillePremise` is supplied.
