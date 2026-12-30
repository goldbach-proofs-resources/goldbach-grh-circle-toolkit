import GoldbachCircleToolkit.MertensElementaryKit

/-!
# Reciprocal sums over moduli of bounded multiplicative order

Independent reformulation of the divisor argument in Kevin Ford, *Sieve Methods*,
Spring 2023, §2.2.4, proof of Theorem 2.8, pp. 23–25, (2.13)–(2.14).
We give explicit constants via a logarithmic moment and sum dyadic order ranges.
-/

open Real Finset
open ArithmeticFunction hiding log

namespace GoldbachCircleToolkit.RomanoffMass

private theorem divisor_mangoldt_le {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ n.divisors, Λ k / (k : ℝ) ≤ log (1 + log n) + 13 / 2 := by
  let x := 1 + log n
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hx' : 0 < x := by linarith
  have h4 : log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ ∑ k ∈ n.divisors, ((if k ≤ ⌊x⌋₊ then Λ k / (k : ℝ) else 0) + Λ k / x) := by
      refine sum_le_sum fun k _ => ?_
      split
      · exact le_add_of_nonneg_right (div_nonneg vonMangoldt_nonneg hx'.le)
      · rename_i hk
        rw [zero_add]
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg hx'
          ((Nat.floor_lt hx'.le).mp (lt_of_not_ge hk)).le
    _ ≤ (∑ k ∈ Ioc 0 ⌊x⌋₊, Λ k / (k : ℝ)) + log n / x := by
      rw [sum_add_distrib, ← sum_filter, ← sum_div, vonMangoldt_sum]
      gcongr
      intro k hk
      obtain ⟨hk, hkx⟩ := mem_filter.mp hk
      exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hk, hkx⟩
    _ ≤ _ := by
      have hdiv : log n / x ≤ 1 := (div_le_one hx').mpr (by dsimp [x]; linarith)
      change _ ≤ log x + 13 / 2
      linarith [MertensElementary.sum_mangoldt_div_le hx]

private theorem divisor_log_moment_le (n : ℕ) :
    ∑ d ∈ n.divisors, log d / (d : ℝ) ≤
      (∑ k ∈ n.divisors, Λ k / (k : ℝ)) * ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  let D : Finset (Σ _ : ℕ, ℕ) := n.divisors.sigma Nat.divisors
  let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have recover (p) (hp : p ∈ D) : (g p).1 * (g p).2 = p.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2)
  have hinj : Set.InjOn g ↑D := by
    intro p hp q hq he
    have h₁ : p.1 = q.1 := (recover p hp).symm.trans (he ▸ recover q hq)
    have h₂ : p.2 = q.2 := congrArg Prod.fst he
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hsub : D.image g ⊆ n.divisors ×ˢ n.divisors := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hd, hk⟩ := mem_sigma.mp hp
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
    have hkd := Nat.dvd_of_mem_divisors hk
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hkd.trans hdn, hn⟩,
      Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hkd).trans hdn, hn⟩⟩
  let f : ℕ × ℕ → ℝ := fun z => Λ z.1 / (z.1 : ℝ) * (1 / (z.2 : ℝ))
  calc
    _ = ∑ p ∈ D, Λ p.2 / (p.1 : ℝ) := by
      dsimp [D]
      rw [sum_sigma]
      simp_rw [← sum_div, vonMangoldt_sum]
    _ = ∑ z ∈ D.image g, f z := by
      rw [sum_image hinj]
      refine sum_congr rfl fun p hp => ?_
      dsimp only [f]
      rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, recover p hp]
    _ ≤ ∑ z ∈ n.divisors ×ˢ n.divisors, f z :=
      sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
        mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

-- Order the two variables in the square of the reciprocal sum.
private theorem reciprocal_square_le (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    (∑ d ∈ s, 1 / (d : ℝ)) ^ 2 ≤ 2 * ((∑ d ∈ s, 1 / (d : ℝ)) +
      ∑ d ∈ s, log d / (d : ℝ)) := by
  let f (d k : ℕ) : ℝ := if k ≤ d then 1 / (d : ℝ) * (1 / (k : ℝ)) else 0
  have upper : (∑ d ∈ s, ∑ k ∈ s, f d k) ≤
      (∑ d ∈ s, 1 / (d : ℝ)) + ∑ d ∈ s, log d / (d : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have hh : (∑ k ∈ s with k ≤ d, 1 / (k : ℝ)) ≤ 1 + log d := by
      apply le_trans _ (harmonic_le_one_add_log d)
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      obtain ⟨hks, hkd⟩ := mem_filter.mp hk
      exact mem_Icc.mpr ⟨hs k hks, hkd⟩
    dsimp only [f]
    rw [← sum_filter, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / (d : ℝ))).trans_eq
      (by ring)
  calc
    _ ≤ ∑ d ∈ s, ∑ k ∈ s, (f d k + f k d) := by
      rw [sq, sum_mul_sum]
      refine sum_le_sum fun d _ => sum_le_sum fun k _ => ?_
      by_cases h : k ≤ d
      · rw [show f d k = _ from ite_eq_left h]
        exact le_add_of_nonneg_right (by dsimp [f]; split <;> positivity)
      · simp [f, h, le_of_not_ge h, mul_comm]
    _ = 2 * ∑ d ∈ s, ∑ k ∈ s, f d k := by
      simp_rw [sum_add_distrib]
      rw [two_mul, sum_comm (s := s) (t := s) (f := fun d k => f k d)]
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by norm_num)

/-- Explicit reciprocal-divisor estimate, independently derived for the step after
Ford (2023), §2.2.4, (2.14), p. 25. The constants come from the logarithmic moment. -/
theorem sum_divisors_reciprocal_le {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, 1 / (d : ℝ) ≤ 15 + 2 * log (1 + log n) := by
  let S := ∑ d ∈ n.divisors, 1 / (d : ℝ)
  have hS : 0 < S := sum_pos (fun d hd => by
    have := Nat.pos_of_mem_divisors hd
    positivity) ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩
  have hm := (divisor_log_moment_le n).trans
    (mul_le_mul_of_nonneg_right (divisor_mangoldt_le hn) hS.le)
  apply le_of_mul_le_mul_right _ hS
  dsimp [S]
  nlinarith only [hm, reciprocal_square_le n.divisors (fun _ => Nat.pos_of_mem_divisors)]

private theorem order_pos {a m : ℕ} (ha : 1 < a) (hu : a.Coprime m) :
    0 < orderOf (a : ZMod m) := by
  have : NeZero m := ⟨by
    rintro rfl
    exact ha.ne' ((Nat.coprime_zero_right a).mp hu)⟩
  rw [← ZMod.coe_unitOfCoprime a hu, orderOf_units]
  exact orderOf_pos _

/-- Uniform reciprocal mass for a finite set of moduli with order at most `t`.
Independent explicit form of the bound for `t_k` in Ford (2023), §2.2.4,
proof of Theorem 2.8, pp. 24–25. No pairwise coprimality or squarefreeness is required. -/
theorem sum_reciprocal_of_order_le {a t : ℕ} (ha : 1 < a) (ht : 1 ≤ t)
    (s : Finset ℕ) (hu : ∀ m ∈ s, a.Coprime m)
    (ho : ∀ m ∈ s, orderOf (a : ZMod m) ≤ t) :
    ∑ m ∈ s, 1 / (m : ℝ) ≤ 15 + 2 * log (1 + log a) + 4 * log t := by
  let N := ∏ k ∈ Icc 1 t, (a ^ k - 1)
  have hN : 0 < N := prod_pos fun k hk =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.ne_of_gt (mem_Icc.mp hk).1) ha)
  have hsub : s ⊆ N.divisors := by
    intro m hm
    let r := orderOf (a : ZMod m)
    have hr : r ∈ Icc 1 t := mem_Icc.mpr ⟨order_pos ha (hu m hm), ho m hm⟩
    have hpow : 1 ≡ a ^ r [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow]
      exact (pow_orderOf_eq_one _).symm
    have hd := (Nat.modEq_iff_dvd' (one_le_pow₀ ha.le)).mp hpow
    exact Nat.mem_divisors.mpr ⟨hd.trans (dvd_prod_of_mem (fun k => a ^ k - 1) hr), hN.ne'⟩
  have hb : N ≤ (a ^ t) ^ t := by
    calc
      _ ≤ ∏ _k ∈ Icc 1 t, a ^ t := by
        exact prod_le_prod fun k hk =>
          (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (mem_Icc.mp hk).2)
      _ = _ := by simp [Nat.card_Icc]
  have hlog : log N ≤ (t : ℝ) * (t * log a) := by
    have := Real.log_le_log (show 0 < (N : ℝ) by positivity)
      (show (N : ℝ) ≤ ((a : ℝ) ^ t) ^ t by exact_mod_cast hb)
    rwa [Real.log_pow, Real.log_pow] at this
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ha' : 0 ≤ log a := log_nonneg (by exact_mod_cast ha.le)
  have hn' : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  have hx : 1 + log N ≤ (1 + log a) * (t : ℝ) ^ 2 := by nlinarith
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  norm_num at hl
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  exact (sum_divisors_reciprocal_le hN).trans (by linarith)

/-- Romanoff's reciprocal-order series with any fixed base greater than one and
any positive real exponent. Independent extension of the convergence step in Ford
(2023), §2.2.4, proof of Theorem 2.8, (2.13)–(2.14), pp. 24–25. -/
theorem summable_reciprocal_order_rpow {a : ℕ} (ha : 1 < a) {u : ℝ} (hu : 0 < u) :
    Summable (fun m : ℕ => if a.Coprime m then
      1 / (m : ℝ) / (orderOf (a : ZMod m) : ℝ) ^ u else 0) := by
  let r (m : ℕ) := orderOf (a : ZMod m)
  let j (m : ℕ) := Nat.log 2 (r m)
  let q := ((2 : ℝ) ^ u)⁻¹
  let b := 4 * log 2
  let c := 15 + 2 * log (1 + log a) + b
  let G (k : ℕ) := (c + b * k) * q ^ k
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hu)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have hc : 0 ≤ c := by
    have hl : 0 ≤ log a := log_nonneg (by exact_mod_cast ha.le)
    have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + log a)
    dsimp only [c]
    positivity
  have hG : Summable G := by
    have h₁ := (summable_geometric_of_lt_one hq.le hq1).mul_left c
    have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq.le])).mul_left b
    simpa only [G, pow_one, add_mul, mul_assoc] using h₁.add h₂
  refine summable_of_sum_le (c := ∑' k, G k) (fun m => ?_) (fun s => ?_)
  · dsimp only
    split <;> positivity
  let S := s.filter (fun m => a.Coprime m)
  have hmap (m) (hm : m ∈ S) : j m ∈ S.image j := mem_image_of_mem _ hm
  rw [← sum_filter, ← sum_fiberwise_of_maps_to hmap]
  apply le_trans _ (hG.sum_le_tsum (S.image j) (fun i _ => by dsimp [G]; positivity))
  refine sum_le_sum fun k _ => ?_
  let D := S.filter fun m => j m = k
  have hco (m) (hm : m ∈ D) : a.Coprime m :=
    (mem_filter.mp (mem_filter.mp hm).1).2
  have hhi (m) (hm : m ∈ D) : r m ≤ 2 ^ (k + 1) := by
    rw [← (mem_filter.mp hm).2]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r m)).le
  have hmass : ∑ m ∈ D, 1 / (m : ℝ) ≤ c + b * k := by
    have h := sum_reciprocal_of_order_le ha (by positivity : 0 < 2 ^ (k + 1)) D hco hhi
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    dsimp only [c, b]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass (pow_nonneg hq.le k))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  have hlo : (2 : ℝ) ^ k ≤ r m := by
    rw [← (mem_filter.mp hm).2]
    exact_mod_cast Nat.pow_log_le_self 2 (order_pos ha (hco m hm)).ne'
  have hpow : q ^ k = (((2 : ℝ) ^ k) ^ u)⁻¹ := by
    dsimp only [q]
    rw [inv_pow, ← Real.rpow_mul_natCast (by norm_num), mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
  rw [hpow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) hlo hu.le)

end GoldbachCircleToolkit.RomanoffMass
