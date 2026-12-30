import GoldbachCircleToolkit.SmallOrderBoundsKit

/-!
# Two consequences for multiplicative orders

Independent examples after Kurlberg–Pomerance, arXiv:math/0405120v2,
Lemmas 5 and 6, pp. 4–5. Neither estimate needs an asymptotic input.
-/

namespace GoldbachCircleToolkit.SmallOrderBounds

open ArithmeticFunction Finset

/-- Use only the orders at primes dividing `n`. Retaining the totient
gives a sharper denominator than the one in Lemma 5. -/
theorem primeOrderProductDemo {a n : ℕ} (hn : n ≠ 0) (ha : a.Coprime n) :
    carmichael n * (∏ p ∈ n.primeFactors, orderOf (a : ZMod p)) ≤
      orderOf (a : ZMod n) * n.totient := by
  have : NeZero n := ⟨hn⟩
  have hpos : 0 < orderOf (a : ZMod n) := by
    rw [← ZMod.coe_unitOfCoprime a ha, orderOf_units]
    exact orderOf_pos _
  refine Nat.le_of_dvd (Nat.mul_pos hpos (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))) ?_
  exact carmichael_mul_prod_order_dvd hn ha id fun _ hp =>
    Nat.dvd_ordProj_of_dvd hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- An explicit small-order count for pairwise coprime moduli at least `L`.
In particular it applies to any set of distinct primes in a given interval. -/
theorem sparseOrdersDemo {a L T : ℕ} (ha : 1 < a) (hL : 1 < L) (s : Finset ℕ)
    (hpair : (s : Set ℕ).Pairwise Nat.Coprime)
    (hsize : ∀ m ∈ s, L ≤ m) (hu : ∀ m ∈ s, a.Coprime m)
    (hsmall : ∀ m ∈ s, orderOf (a : ZMod m) ≤ T) :
    (#s : ℝ) * Real.log L ≤ ((T : ℝ) * (T + 1) / 2) * Real.log a := by
  have hb := log_lcm_le_sum_orders ha s hu
  have hprod : s.lcm id = s.prod id := lcm_eq_prod hpair
  rw [hprod, Nat.cast_prod, Real.log_prod] at hb
  · let U := s.image fun m => orderOf (a : ZMod m)
    have hsub : U ⊆ range (T + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (hsmall m hm))
    have hsum : ∑ k ∈ U, k ≤ (T + 1) * T / 2 := by
      simpa only [id_eq, sum_range_id, Nat.add_sub_cancel] using
        (sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _))
    calc
      _ = ∑ _m ∈ s, Real.log L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ s, Real.log m :=
        sum_le_sum fun m hm => Real.log_le_log
          (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hL)) (Nat.cast_le.mpr (hsize m hm))
      _ ≤ _ := hb
      _ ≤ (↑((T + 1) * T / 2) : ℝ) * Real.log a :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum)
          (Real.log_nonneg (by exact_mod_cast ha.le))
      _ = _ := by
        rw [Nat.mul_comm (T + 1), Nat.cast_div_charZero (Nat.two_dvd_mul_add_one T),
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  · intro m hm
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_lt_of_lt hL).trans_le (hsize m hm)))

end GoldbachCircleToolkit.SmallOrderBounds
