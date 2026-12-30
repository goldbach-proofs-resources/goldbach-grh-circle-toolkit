import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local factors and small multiplicative orders

Independent reformulations of P. Kurlberg and C. Pomerance, *On the periods
of the linear congruential and power generators* (2005), Section 2,
Lemmas 5 and 6. Page references use arXiv:math/0405120v2, pp. 4–5.

We work with a base coprime to the full modulus. For each prime power
dividing it exactly, one may use an order on any divisor of that prime
power. All divisibility statements are in the natural numbers.
-/

namespace GoldbachCircleToolkit.SmallOrderBounds

open ArithmeticFunction Finset

private theorem order_dvd_of_dvd {a m n : ℕ} (h : m ∣ n) :
    orderOf (a : ZMod m) ∣ orderOf (a : ZMod n) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod m)).toMonoidHom (a : ZMod n)

private theorem order_dvd_carmichael {a n : ℕ} (ha : a.Coprime n) :
    orderOf (a : ZMod n) ∣ carmichael n := by
  rw [← ZMod.coe_unitOfCoprime a ha, orderOf_units]
  exact orderOf_dvd_of_pow_eq_one (pow_carmichael _)

private theorem positive_order {a n : ℕ} (hn : n ≠ 0) (ha : a.Coprime n) :
    0 < orderOf (a : ZMod n) := by
  have : NeZero n := ⟨hn⟩
  rw [← ZMod.coe_unitOfCoprime a ha, orderOf_units]
  exact orderOf_pos _

private theorem local_dvd {a n : ℕ} (ha : a.Coprime n) {p m : ℕ}
    (hm : m ∣ p ^ n.factorization p) :
    orderOf (a : ZMod m) ∣ carmichael (p ^ n.factorization p) := by
  exact (order_dvd_of_dvd hm).trans
    (order_dvd_carmichael (ha.of_dvd_right (Nat.ordProj_dvd n p)))

/-- The loss from combining local orders divides the least common multiple
of the local losses. Independent sharpening of the divisibility step of
Kurlberg–Pomerance, Lemma 5, pp. 4–5. Choose `m p = p` for prime data or
`m p = p ^ n.factorization p` to use the full prime powers. -/
theorem order_index_dvd_lcm {a n : ℕ} (hn : n ≠ 0) (ha : a.Coprime n)
    (m : ℕ → ℕ) (hm : ∀ p ∈ n.primeFactors, m p ∣ p ^ n.factorization p) :
    carmichael n / orderOf (a : ZMod n) ∣
      n.primeFactors.lcm fun p =>
        carmichael (p ^ n.factorization p) / orderOf (a : ZMod (m p)) := by
  have hpos := positive_order hn ha
  have : NeZero n := ⟨hn⟩
  rw [Nat.div_dvd_iff_dvd_mul (order_dvd_carmichael ha) hpos, carmichael_factorization]
  refine lcm_dvd fun p hp => ?_
  have hd := hm p hp
  have hl := local_dvd ha hd
  have ho := order_dvd_of_dvd (a := a) (hd.trans (Nat.ordProj_dvd n p))
  exact (Nat.mul_div_cancel' hl) ▸ mul_dvd_mul ho (dvd_lcm hp)

/-- For each prime factor keep a local order at a chosen divisor of its
prime power. Independent integral version of Kurlberg–Pomerance, Lemma 5,
pp. 4–5, retaining the totient in place of its upper bound `n`. -/
theorem carmichael_mul_prod_order_dvd {a n : ℕ} (hn : n ≠ 0) (ha : a.Coprime n)
    (m : ℕ → ℕ) (hm : ∀ p ∈ n.primeFactors, m p ∣ p ^ n.factorization p) :
    carmichael n * (∏ p ∈ n.primeFactors, orderOf (a : ZMod (m p))) ∣
      orderOf (a : ZMod n) * n.totient := by
  let q (p : ℕ) := carmichael (p ^ n.factorization p) / orderOf (a : ZMod (m p))
  have hpos := positive_order hn ha
  have hq : carmichael n ∣ orderOf (a : ZMod n) * ∏ p ∈ n.primeFactors, q p :=
    (Nat.div_dvd_iff_dvd_mul (order_dvd_carmichael ha) hpos).mp
      ((order_index_dvd_lcm hn ha m hm).trans (lcm_dvd_prod _ q))
  refine (mul_dvd_mul hq (dvd_refl _)).trans ?_
  rw [mul_assoc, ← prod_mul_distrib, Nat.totient_eq_prod_factorization hn, Finsupp.prod,
    Nat.support_factorization]
  refine mul_dvd_mul (dvd_refl _) (prod_dvd_prod_of_dvd _ _ fun p hp => ?_)
  have pp := Nat.prime_of_mem_primeFactors hp
  have hk := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  dsimp only [q]
  rw [Nat.div_mul_cancel (local_dvd ha (hm p hp)), ← Nat.totient_prime_pow pp hk]
  exact carmichael_dvd_totient _

/-- The logarithm of the lcm of a collection of moduli is bounded using each
distinct order only once. Independent finite form of the covering argument in
Kurlberg–Pomerance, proof of Lemma 6, p. 5. The moduli need not be prime,
squarefree, or pairwise coprime. -/
theorem log_lcm_le_sum_orders {a : ℕ} (ha : 1 < a) (s : Finset ℕ)
    (hu : ∀ m ∈ s, a.Coprime m) :
    Real.log (↑(s.lcm id) : ℝ) ≤
      (↑(∑ k ∈ s.image (fun m => orderOf (a : ZMod m)), k) : ℝ) * Real.log a := by
  let T := s.image fun m => orderOf (a : ZMod m)
  have hpos (k) (hk : k ∈ T) : 0 < a ^ k - 1 := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact ha.ne' (by simpa using hu 0 hm)
    exact Nat.sub_pos_of_lt (one_lt_pow₀ ha (positive_order hm0 (hu m hm)).ne')
  have hd : s.lcm id ∣ ∏ k ∈ T, (a ^ k - 1) := by
    refine lcm_dvd fun m hm => ?_
    let k := orderOf (a : ZMod m)
    have hk : k ∈ T := mem_image_of_mem _ hm
    have hpow : 1 ≡ a ^ k [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow]
      exact (pow_orderOf_eq_one (a : ZMod m)).symm
    have hone : 1 ≤ a ^ k := (Nat.sub_pos_iff_lt.mp (hpos k hk)).le
    exact ((Nat.modEq_iff_dvd' hone).mp hpow).trans
        (dvd_prod_of_mem (fun j => a ^ j - 1) hk)
  have hprod : 0 < ∏ k ∈ T, (a ^ k - 1) := prod_pos hpos
  have hle : s.lcm id ≤ a ^ ∑ k ∈ T, k := by
    rw [← prod_pow_eq_pow_sum]
    exact (Nat.le_of_dvd hprod hd).trans (prod_le_prod fun k _ => Nat.sub_le _ _)
  have hne := Nat.pos_of_dvd_of_pos hd hprod
  have hl : Real.log (↑(s.lcm id) : ℝ) ≤ Real.log ((a : ℝ) ^ ∑ k ∈ T, k) :=
    Real.log_le_log (by exact_mod_cast hne) (by exact_mod_cast hle)
  rwa [Real.log_pow] at hl

end GoldbachCircleToolkit.SmallOrderBounds
