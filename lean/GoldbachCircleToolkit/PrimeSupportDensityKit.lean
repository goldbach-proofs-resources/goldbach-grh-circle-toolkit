import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Transferring a prime count to integers supported on those primes

Independent finite version of Kurlberg–Pomerance, *On the periods of the
linear congruential and power generators* (2005), Lemma 6, (3), pp. 5–6 of
arXiv:math/0405120v2. We bound the third moment of the logarithm using
exact prime powers and pairs of divisors. All constants are explicit.
-/

namespace GoldbachCircleToolkit.PrimeSupportDensity

open Finset Real

private theorem sq_succ_le (j : ℕ) : (j + 1) ^ 2 ≤ 3 * 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : j < 2
    · have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl <;> decide
    have hj : 2 ≤ j := by omega
    rw [pow_succ 2 j]
    nlinarith

private theorem card_sq_le {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.primeFactors.card : ℝ) ^ 2 ≤
      3 * ((n / p ^ n.factorization p).divisors.card : ℝ) := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  let m := n / p ^ n.factorization p
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have he : m.primeFactors = n.primeFactors.erase p := by
    unfold m
    rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
      Nat.support_factorization]
  have hj : m.primeFactors.card + 1 = n.primeFactors.card := by
    rw [he, card_erase_add_one hp]
  have hd : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
    rw [Nat.card_divisors hm, ← prod_const]
    refine prod_le_prod fun q hq => ?_
    have h := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hq)
    omega
  have h := (sq_succ_le m.primeFactors.card).trans (Nat.mul_le_mul_left 3 hd)
  rw [hj] at h
  exact_mod_cast h

-- Distinguish a full prime-power component of n, then mark a divisor of the cofactor.
private theorem pointwise_cube {n : ℕ} (hn : 0 < n) :
    log n ^ 3 ≤ 3 * ∑ p ∈ n.primeFactors,
      ∑ _d ∈ (n / p ^ n.factorization p).divisors, log ((p ^ n.factorization p : ℕ) : ℝ) ^ 3 := by
  let x (p : ℕ) : ℝ := log ((p ^ n.factorization p : ℕ) : ℝ)
  have hx (p) : 0 ≤ x p := Real.log_natCast_nonneg _
  have he : (∑ p ∈ n.primeFactors, x p) = log n := by
    unfold x
    rw [← Real.log_prod, ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hc := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg n.primeFactors
    (by norm_num : (1 : ℝ) ≤ 3) (fun p _ => hx p)
  rw [he] at hc
  norm_num at hc
  apply hc.trans
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_sq_le hp) (pow_nonneg (hx p) 3)

private theorem cubic_geometric_le (K : Finset ℕ) :
    ∑ j ∈ K, ((j : ℝ) + 1) ^ 3 / 2 ^ j ≤ 52 := by
  let F (j : ℕ) : ℝ :=
    (2 * (j : ℝ) ^ 3 + 12 * (j : ℝ) ^ 2 + 36 * j + 52) / 2 ^ j
  have hF (j) : 0 ≤ F j := by dsimp [F]; positivity
  have ht (j : ℕ) : ((j : ℝ) + 1) ^ 3 / 2 ^ j = F j - F (j + 1) := by
    dsimp [F]
    rw [pow_succ (2 : ℝ) j]
    push_cast
    field_simp
    ring
  let N := K.sup id + 1
  have hK : K ⊆ range N := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ range N, ((j : ℝ) + 1) ^ 3 / 2 ^ j :=
      sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => by positivity)
    _ = F 0 - F N := by simp_rw [ht]; exact sum_range_sub' F N
    _ ≤ 52 := by rw [show F 0 = 52 by norm_num [F]]; exact sub_le_self _ (hF N)

private theorem prime_cube_le {P : Set ℕ} {A : ℝ}
    (hP : ∀ (y : ℕ) (q : Finset ℕ), (∀ p ∈ q, p ∈ P ∧ p ≤ y) →
      (q.card : ℝ) * log y ^ 3 ≤ A * y)
    (y j : ℕ) (q : Finset ℕ) (hq : ∀ p ∈ q, p ∈ P ∧ p ≤ y) :
    ∑ p ∈ q, log ((p ^ (j+1) : ℕ) : ℝ) ^ 3 ≤ ((j : ℝ) + 1) ^ 3 * (A * y) := by
  have hsum : ∑ p ∈ q, log p ^ 3 ≤ A * y := by
    apply le_trans _ (hP y q hq)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    by_cases hz : p = 0
    · subst p
      simpa using pow_nonneg (log_natCast_nonneg y) 3
    exact pow_le_pow_left₀ (log_natCast_nonneg p)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (hq p hp).2)) 3
  simp_rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, mul_pow]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

-- Write n = p^(j+1) * d * e, where d is the marked divisor of the cofactor.
-- For each d, e, j use the larger prime range p ≤ X / (d * e * 2^j).
private theorem reindex_cube {X : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ X) :
    let D := s.biUnion Nat.divisors
    let Q := s.biUnion Nat.primeFactors
    (∑ n ∈ s, ∑ p ∈ n.primeFactors, ∑ _d ∈ (n / p ^ n.factorization p).divisors,
      log ((p ^ n.factorization p : ℕ) : ℝ) ^ 3) ≤
      ∑ d ∈ D, ∑ e ∈ D, ∑ j ∈ range X, ∑ p ∈ Q with p ≤ X / (d * e * 2 ^ j),
        log ((p ^ (j+1) : ℕ) : ℝ) ^ 3 := by
  intro D Q
  let U : Finset (Σ _ : (Σ _ : ℕ, ℕ), ℕ) :=
    (s.sigma Nat.primeFactors).sigma fun z => (z.1 / z.2 ^ z.1.factorization z.2).divisors
  let V : Finset (Σ _ : ((ℕ × ℕ) × ℕ), ℕ) :=
    ((D ×ˢ D) ×ˢ range X).sigma fun z =>
      Q.filter fun p => p ≤ X / (z.1.1 * z.1.2 * 2 ^ z.2)
  let send (x : Σ _ : (Σ _ : ℕ, ℕ), ℕ) : (Σ _ : ((ℕ × ℕ) × ℕ), ℕ) :=
    let k := x.1.1.factorization x.1.2
    ⟨((x.2, x.1.1 / x.1.2 ^ k / x.2), k - 1), x.1.2⟩
  let weight (y : Σ _ : ((ℕ × ℕ) × ℕ), ℕ) : ℝ :=
    log ((y.2 ^ (y.1.2 + 1) : ℕ) : ℝ) ^ 3
  have hparts (x) (hx : x ∈ U) :
      send x ∈ V ∧
      (send x).2 ^ ((send x).1.2 + 1) * ((send x).1.1.1 * (send x).1.1.2) = x.1.1 ∧
      (send x).1.2 + 1 = x.1.1.factorization x.1.2 := by
    rcases x with ⟨⟨n, p⟩, d⟩
    obtain ⟨hnp, hd⟩ := mem_sigma.mp hx
    obtain ⟨hn, hp⟩ := mem_sigma.mp hnp
    change n ∈ s at hn
    change p ∈ n.primeFactors at hp
    let k := n.factorization p
    let m := n / p ^ k
    change d ∈ m.divisors at hd
    obtain ⟨hprime, hdiv, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hk : 1 ≤ k := hprime.factorization_pos_of_dvd hn0 hdiv
    have hmn : m ∣ n := Nat.ordCompl_dvd n p
    have hdv := Nat.dvd_of_mem_divisors hd
    have hpow : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hprime.two_le k
    have hsmall : k < X := Nat.lt_two_pow_self.trans_le
      (hpow.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)).trans
        (hs n hn)))
    have hrec : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have he : d * (m / d) = m := Nat.mul_div_cancel' hdv
    have hle : p ≤ X / (d * (m / d) * 2 ^ (k-1)) := by
      rw [he]
      have hm : 0 < m := Nat.ordCompl_pos p hn0
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        _ ≤ p * (m * p ^ (k - 1)) := by gcongr; exact hprime.two_le
        _ = p ^ k * m := by
          rw [mul_comm m, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
        _ ≤ X := hrec ▸ hs n hn
    refine ⟨?_, ?_, Nat.sub_add_cancel hk⟩
    · exact mem_sigma.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem_biUnion.mpr ⟨n, hn, Nat.mem_divisors.mpr ⟨hdv.trans hmn, hn0⟩⟩,
         mem_biUnion.mpr ⟨n, hn, Nat.mem_divisors.mpr
           ⟨(Nat.div_dvd_of_dvd hdv).trans hmn, hn0⟩⟩⟩, mem_range.mpr (by
            change k - 1 < X
            omega)⟩, mem_filter.mpr ⟨mem_biUnion.mpr ⟨n, hn, hp⟩, hle⟩⟩
    · change p ^ (k - 1 + 1) * (d * (m / d)) = n
      rw [Nat.sub_add_cancel hk, he, hrec]
  -- Recover n by multiplication. Both p and d are retained by the map.
  have hi : Set.InjOn send ↑U := by
    intro x hx y hy he
    have hn : x.1.1 = y.1.1 := (hparts x hx).2.1.symm.trans (he ▸ (hparts y hy).2.1)
    have hp : x.1.2 = y.1.2 := congrArg (fun z => z.2) he
    have hd : x.2 = y.2 := congrArg (fun z => z.1.1.1) he
    exact Sigma.ext (Sigma.ext hn (heq_of_eq hp)) (heq_of_eq hd)
  calc
    _ = ∑ y ∈ U.image send, weight y := by
      rw [sum_image hi]
      have hw (x) (hx : x ∈ U) :
          weight (send x) = log ((x.1.2 ^ x.1.1.factorization x.1.2 : ℕ) : ℝ) ^ 3 := by
        unfold weight
        rw [(hparts x hx).2.2]
      rw [sum_congr rfl hw]
      unfold U
      rw [sum_sigma, sum_sigma]
    _ ≤ ∑ y ∈ V, weight y := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ =>
        pow_nonneg (log_natCast_nonneg _) 3)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hparts x hx).1
    _ = _ := by
      unfold V weight
      rw [sum_sigma, sum_product, sum_product]

private theorem inner_cube_le {P : Set ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hP : ∀ (y : ℕ) (q : Finset ℕ), (∀ p ∈ q, p ∈ P ∧ p ≤ y) →
      (q.card : ℝ) * log y ^ 3 ≤ A * y)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p ∈ P) (X d e : ℕ) :
    (∑ j ∈ range X, ∑ p ∈ Q with p ≤ X / (d * e * 2 ^ j),
      log ((p ^ (j+1) : ℕ) : ℝ) ^ 3) ≤
      52 * (A * X * (1 / (d : ℝ)) * (1 / (e : ℝ))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (cubic_geometric_le (range X))
    (by positivity : 0 ≤ A * X * (1 / (d : ℝ)) * (1 / (e : ℝ))))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  let y := X / (d * e * 2 ^ j)
  apply le_trans (prime_cube_le hP y j (Q.filter (· ≤ y)) (fun p h =>
    ⟨hQ p (mem_filter.mp h).1, (mem_filter.mp h).2⟩))
  have hy : (y : ℝ) ≤ X / ((d : ℝ) * e * 2 ^ j) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := X) (n := d * e * 2 ^ j))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy ha)
    (by positivity : 0 ≤ ((j : ℝ) + 1) ^ 3))
  simp only [div_eq_mul_inv, mul_inv_rev]
  exact le_of_eq (by ring)

/-- A cubic logarithmic moment for any finite set supported on a given set of
primes. Independent quantitative substitute for the induction used to prove
Kurlberg–Pomerance (2005), Lemma 6, (3), preprint pp. 5–6. The harmonic sum is
taken over the union of all positive divisor sets, counting each divisor once. -/
theorem sum_log_cube_le_of_prime_count {P : Set ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hP : ∀ (y : ℕ) (q : Finset ℕ), (∀ p ∈ q, p ∈ P ∧ p ≤ y) →
      (q.card : ℝ) * log y ^ 3 ≤ A * y)
    {X : ℕ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ ∀ p ∈ n.primeFactors, p ∈ P) :
    ∑ n ∈ s, log n ^ 3 ≤
      156 * A * X * (∑ d ∈ s.biUnion Nat.divisors, 1 / (d : ℝ)) ^ 2 := by
  let D := s.biUnion Nat.divisors
  let Q := s.biUnion Nat.primeFactors
  have hQ (p) (h : p ∈ Q) : p ∈ P := by
    obtain ⟨n, hn, hp⟩ := mem_biUnion.mp h
    exact (hs n hn).2.2 p hp
  apply le_trans (sum_le_sum (s := s) fun n h => pointwise_cube (hs n h).1)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (reindex_cube s (fun n h => (hs n h).2.1)) (by norm_num : (0 : ℝ) ≤ 3))
  calc
    _ ≤ 3 * ∑ d ∈ D, ∑ e ∈ D, 52 * (A * X * (1 / (d : ℝ)) * (1 / (e : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun d _ => sum_le_sum fun e _ => inner_cube_le ha hP Q hQ X d e)
        (by norm_num)
    _ = _ := by
      unfold D
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
      ring

/-- Absorb the small integers from a split at the square root. Explicit auxiliary
bound for the finite version of Kurlberg–Pomerance (2005), Lemma 6, (3), p. 5. -/
theorem sqrt_mul_log_cube_le {x : ℝ} (hx : 1 ≤ x) :
    √x * log x ^ 3 ≤ 11 * x := by
  have hx0 := zero_lt_one.trans_le hx
  have he : (27 : ℝ) / 10 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h := Real.add_one_le_exp (log x / 6 - 1)
  rw [Real.exp_sub] at h
  have ht := (le_div_iff₀ (Real.exp_pos 1)).mp h
  have hl : log x ≤ 20 / 9 * exp (log x / 6) := by
    nlinarith [mul_le_mul_of_nonneg_left he (log_nonneg hx)]
  have heq : exp (log x / 6) ^ 3 = √x := by
    rw [← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (log x / 6) = log x / 2 by
      push_cast; ring, Real.exp_half, Real.exp_log hx0]
  calc
    _ ≤ √x * (20 / 9 * exp (log x / 6)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hx) hl 3) (sqrt_nonneg x)
    _ = (20 / 9) ^ 3 * x := by
      rw [mul_pow, heq, mul_left_comm, Real.mul_self_sqrt hx0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hx0.le

private theorem split_log_cube {X : ℕ} (hx : 1 ≤ X) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n) :
    (s.card : ℝ) * log X ^ 3 ≤ 11 * X + 8 * ∑ n ∈ s, log n ^ 3 := by
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hsmall : (↑(s.filter (fun n : ℕ => (n : ℝ) ≤ √(X : ℝ))).card : ℝ) ≤ √(X : ℝ) := by
    have hsub : (s.filter fun n : ℕ => (n : ℝ) ≤ √(X : ℝ)) ⊆ Ioc 0 ⌊√(X : ℝ)⌋₊ := by
      intro n hn
      obtain ⟨hm, hl⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨hs n hm, Nat.le_floor hl⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  calc
    _ = ∑ _n ∈ s, log X ^ 3 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s, ((if (n : ℝ) ≤ √(X : ℝ) then log X ^ 3 else 0) +
        8 * log n ^ 3) := by
      refine sum_le_sum fun n _ => ?_
      have hl := log_natCast_nonneg n
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rename_i hn
        have hh := Real.log_le_log (by positivity) (le_of_not_ge hn)
        rw [Real.log_sqrt (by positivity)] at hh
        rw [zero_add, ← show (2 : ℝ) ^ 3 = 8 by norm_num, ← mul_pow]
        exact pow_le_pow_left₀ (log_nonneg hx') (by linarith) 3
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add ((mul_le_mul_of_nonneg_right hsmall
        (pow_nonneg (log_nonneg hx') 3)).trans (sqrt_mul_log_cube_le hx')) le_rfl

/-- A uniform prime count with a cubic logarithmic saving transfers to all
supported integers, with an explicit factor given by a finite reciprocal sum.
Independent reformulation of Kurlberg–Pomerance (2005), Lemma 6, equation (3),
preprint pp. 5–6. -/
theorem card_mul_log_cube_le_of_prime_count {P : Set ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hP : ∀ (y : ℕ) (q : Finset ℕ), (∀ p ∈ q, p ∈ P ∧ p ≤ y) →
      (q.card : ℝ) * log y ^ 3 ≤ A * y)
    {X : ℕ} (hx : 1 ≤ X) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ X ∧ ∀ p ∈ n.primeFactors, p ∈ P) :
    (s.card : ℝ) * log X ^ 3 ≤
      (11 + 1248 * A * (∑ d ∈ s.biUnion Nat.divisors, 1 / (d : ℝ)) ^ 2) * X := by
  apply (split_log_cube hx s (fun n hn => (hs n hn).1)).trans
  linarith only [sum_log_cube_le_of_prime_count ha hP s hs]

end GoldbachCircleToolkit.PrimeSupportDensity
