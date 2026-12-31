import GoldbachCircleToolkit.SmallOrderBoundsKit
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Summing over small multiplicative orders

Independent extension of Kurlberg and Pomerance, *On the periods of the linear
congruential and power generators* (2005), Lemma 6 and (2), pp. 5–6 of
arXiv:math/0405120v2. We group moduli by exact order and use Cauchy condensation.
-/

namespace GoldbachCircleToolkit.LowOrderSeries

open Finset Real Filter

private theorem order_bounds {a m : ℕ} (hm : 1 < m) (hu : a.Coprime m) :
    0 < orderOf (a : ZMod m) ∧ orderOf (a : ZMod m) < m := by
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.coe_unitOfCoprime a hu, orderOf_units]
  refine ⟨orderOf_pos _, lt_of_le_of_lt orderOf_le_card_univ ?_⟩
  rw [ZMod.card_units_eq_totient]
  exact Nat.totient_lt m hm

/-- Transfer a pointwise bound to a sum over distinct orders for pairwise coprime
moduli. Independent weighted version of the product argument in Kurlberg–Pomerance
(2005), proof of Lemma 6, p. 5 of the preprint. -/
theorem sum_le_of_order_majorant {a : ℕ} (ha : 1 < a) (s : Finset ℕ)
    (hp : (s : Set ℕ).Pairwise Nat.Coprime)
    (hu : ∀ m ∈ s, 1 < m ∧ a.Coprime m) (f w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hf : ∀ m ∈ s, (orderOf (a : ZMod m) : ℝ) * f m ≤
      log m * w (orderOf (a : ZMod m))) :
    ∑ m ∈ s, f m ≤ log a * ∑ k ∈ s.image (fun m => orderOf (a : ZMod m)), w k := by
  let r (m : ℕ) := orderOf (a : ZMod m)
  have hmap (m) (hm : m ∈ s) : r m ∈ s.image r := mem_image_of_mem _ hm
  rw [← sum_fiberwise_of_maps_to hmap f, mul_sum]
  refine sum_le_sum fun k hk => ?_
  let D := s.filter fun m => r m = k
  obtain ⟨m, hm, hr⟩ := mem_image.mp hk
  have hk0 : 0 < (k : ℝ) := by
    rw [← hr]
    exact_mod_cast (order_bounds (hu m hm).1 (hu m hm).2).1
  have hD : D ⊆ s := filter_subset _ _
  have hd : D.image r = {k} := by
    ext j
    simp only [D, mem_image, mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, ⟨_, he⟩, hj⟩
      exact hj.symm.trans he
    · exact fun hj => ⟨m, ⟨hm, hr⟩, hr.trans hj.symm⟩
  have hprod : D.lcm id = D.prod id := lcm_eq_prod (hp.mono hD)
  have hlog : ∑ d ∈ D, log d ≤ (k : ℝ) * log a := by
    have h := SmallOrderBounds.log_lcm_le_sum_orders ha D (fun d hd => (hu d (hD hd)).2)
    rw [hprod, Nat.cast_prod, Real.log_prod, hd, sum_singleton] at h
    · exact h
    · intro d h
      exact Nat.cast_ne_zero.mpr (by have := (hu d (hD h)).1; change d ≠ 0; omega)
  apply le_of_mul_le_mul_left _ hk0
  calc
    _ ≤ ∑ d ∈ D, log d * w k := by
      rw [mul_sum]
      refine sum_le_sum fun d h => ?_
      rw [← (mem_filter.mp h).2]
      exact hf d (hD h)
    _ ≤ (k : ℝ) * log a * w k := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hlog (hw k)
    _ = _ := mul_assoc _ _ _

private theorem summable_order_weights {d : ℝ} (hd : 1 < d) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) * log ((k : ℝ) + 1) ^ d)) := by
  have hd0 : 0 < d := by linarith
  have hl (k : ℕ) : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by simp)
  apply (summable_condensed_iff_of_nonneg (fun k => ?_) ?_).mp
  · have hs := (Real.summable_one_div_nat_rpow.mpr hd).div_const (log 2 ^ d)
    refine hs.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0] with k hk
    have ht : 1 < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
    have h0 := Real.log_pos ht
    have h1 : 0 < log ((2 : ℝ) ^ k + 1) := Real.log_pos (by linarith)
    push_cast
    rw [Real.norm_of_nonneg (by positivity), div_div,
      ← Real.mul_rpow (by positivity) (log_nonneg (by norm_num)), ← Real.log_pow]
    calc
      _ = 1 / log ((2 : ℝ) ^ k + 1) ^ d := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.rpow_le_rpow h0.le (log_le_log (by positivity) (by linarith)) hd0.le)
  · intro m n hm hmn
    have hm' : 0 < log ((m : ℝ) + 1) := log_pos (by simp [hm])
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul (Nat.cast_le.mpr hmn)
        (Real.rpow_le_rpow hm'.le (log_le_log (by positivity) (by gcongr)) hd0.le)
        (by positivity) (Nat.cast_nonneg n))
  · have := hl k
    positivity

private theorem majorize {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    {u v : ℝ} (huv : u < v)
    (hb : (k : ℝ) ^ 2 * log m ^ v ≤ m) :
    (k : ℝ) * (log m ^ u / m) ≤ log m *
      (1 / ((k : ℝ) * log ((k : ℝ) + 1) ^ (v - u + 1))) := by
  have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have hm : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hm' : 0 < m := by omega
  have hk' : 0 < log ((k : ℝ) + 1) := log_pos (by simp [hk])
  have hd : 0 < v - u + 1 := by linarith
  have hx := Real.rpow_le_rpow hk'.le (log_le_log (by positivity) hkm') hd.le
  rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (k : ℝ) * log m ^ u * (k * log m ^ (v - u + 1)) := by gcongr
    _ = log m * ((k : ℝ) ^ 2 * log m ^ v) := by
      rw [show v - u + 1 = v + 1 - u by ring, Real.rpow_sub hm,
        Real.rpow_add hm, Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hm.le

/-- If `r² (log m)^v ≤ m` for the order `r` on a pairwise coprime family,
then its reciprocal sum converges even with weight `(log m)^u` for each `u < v`.
Independent extension of Kurlberg–Pomerance (2005), Lemma 6, p. 5. Their low-order
primes coprime to the base correspond to `v = 2`. -/
theorem summable_log_weight_of_order_le {a : ℕ} (ha : 1 < a) (S : Set ℕ)
    (hp : S.Pairwise Nat.Coprime) (hu : ∀ m ∈ S, 1 < m ∧ a.Coprime m)
    {u v : ℝ} (huv : u < v)
    (hb : ∀ m ∈ S, (orderOf (a : ZMod m) : ℝ) ^ 2 * log m ^ v ≤ m) :
    Summable (fun m : S => log (m : ℕ) ^ u / (m : ℕ)) := by
  let w (k : ℕ) := 1 / ((k : ℝ) * log ((k : ℝ) + 1) ^ (v - u + 1))
  let f (m : ℕ) := log m ^ u / (m : ℝ)
  have hw (k : ℕ) : 0 ≤ w k := by
    have : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by simp)
    dsimp only [w]
    positivity
  have hsum : Summable w := summable_order_weights (by linarith : 1 < v - u + 1)
  refine summable_of_sum_le (c := log a * ∑' k, w k) (fun m => ?_) (fun t => ?_)
  · have := Real.log_natCast_nonneg (m : ℕ)
    positivity
  let s := t.image (fun m : S => (m : ℕ))
  have hsub : (s : Set ℕ) ⊆ S := by
    intro m hm
    obtain ⟨n, _, rfl⟩ := mem_image.mp hm
    exact n.property
  have hf (m) (hm : m ∈ s) : (orderOf (a : ZMod m) : ℝ) * f m ≤
      log m * w (orderOf (a : ZMod m)) := by
    obtain ⟨hm1, hma⟩ := hu m (hsub hm)
    obtain ⟨hk, hkm⟩ := order_bounds hm1 hma
    exact majorize hk hkm huv (hb m (hsub hm))
  calc
    _ = ∑ m ∈ s, f m := by
      unfold s
      rw [sum_image Subtype.val_injective.injOn]
    _ ≤ log a * ∑ k ∈ s.image (fun m => orderOf (a : ZMod m)), w k :=
      sum_le_of_order_majorant ha s (hp.mono hsub) (fun m h => hu m (hsub h)) f w hw hf
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun k _ => hw k))
      (log_nonneg (by exact_mod_cast ha.le))

private theorem finite_product_hasSum {P : Set ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (s : Finset P) :
    HasSum ((Nat.factoredNumbers (s.image Subtype.val)).indicator
      (fun n : ℕ => 1 / (n : ℝ))) (∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ))⁻¹) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => 1 / (n : ℝ)
      map_one' := by simp
      map_mul' := by intro m n; simp [one_div, mul_comm] }
  have h (p : ℕ) (hpr : p.Prime) : ‖f p‖ < 1 := by
    change ‖1 / (p : ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpr.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) (fun {_} => h _) (s.image Subtype.val)).2
  have hpr (q : ℕ) (hq : q ∈ s.image Subtype.val) : q.Prime := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact hp p p.property
  rw [filter_true_of_mem hpr, prod_image Subtype.val_injective.injOn] at hs
  exact hasSum_subtype_iff_indicator.mp hs

private theorem finite_product_le {P : Set ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (s : Finset P) :
    (∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ))⁻¹) ≤
      exp (2 * ∑ p ∈ s, 1 / ((p : ℕ) : ℝ)) := by
  have h2 (p : P) : 2 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hp p p.property).two_le
  calc
    _ ≤ ∏ p ∈ s, exp (2 * (1 / ((p : ℕ) : ℝ))) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p _
        have hl : 1 < ((p : ℕ) : ℝ) := by linarith [h2 p]
        exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hl.le))
      · intro p _
        have hl : 1 < ((p : ℕ) : ℝ) := by linarith [h2 p]
        have hpos : 0 < ((p : ℕ) : ℝ) := by linarith
        have hh : 0 < 1 - 1 / ((p : ℕ) : ℝ) := sub_pos.mpr ((div_lt_one hpos).mpr hl)
        apply le_trans _ (Real.add_one_le_exp _)
        rw [inv_le_iff_one_le_mul₀ hh]
        field_simp
        nlinarith [h2 p]
    _ = _ := by rw [← Real.exp_sum, ← mul_sum]

/-- For any set of primes with summable reciprocals, the reciprocals of all
positive integers supported on the set are summable and the Euler product
converges to their sum. Independent formulation of Kurlberg–Pomerance (2005),
Lemma 6, equation (2), p. 5, allowing an arbitrary such set of primes. -/
theorem hasSum_and_hasProd_of_prime_support (P : Set ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : Summable (fun p : P => 1 / ((p : ℕ) : ℝ))) :
    let S := {n : ℕ | n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P}
    ∃ z : ℝ, HasSum (fun n : S => 1 / ((n : ℕ) : ℝ)) z ∧
      HasProd (fun p : P => (1 - 1 / ((p : ℕ) : ℝ))⁻¹) z := by
  classical
  intro S
  let f (n : ℕ) := 1 / (n : ℝ)
  let D (s : Finset P) := Nat.factoredNumbers (s.image Subtype.val)
  let g (p : P) := (1 - 1 / ((p : ℕ) : ℝ))⁻¹
  have hf : 0 ≤ f := by intro n; dsimp [f]; positivity
  have hD (s : Finset P) : D s ⊆ S := by
    intro n hn
    refine ⟨(Nat.mem_factoredNumbers.mp hn).1, fun p h => ?_⟩
    obtain ⟨q, _, he⟩ := mem_image.mp (Nat.mem_factoredNumbers'.mp hn p
      (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))
    exact he ▸ q.property
  have hprod (s : Finset P) : HasSum ((D s).indicator f) (∏ p ∈ s, g p) :=
    finite_product_hasSum hp s
  -- A finite list of integers only needs a finite list of primes.
  have hcover (t : Finset ℕ) :
      ∀ᶠ s : Finset P in atTop, (∑ n ∈ t, S.indicator f n) ≤ ∏ p ∈ s, g p := by
    let s₀ : Finset P := (t.biUnion Nat.primeFactors).subtype (· ∈ P)
    filter_upwards [eventually_ge_atTop s₀] with s hlarge
    apply le_trans _ (((hprod s).summable.sum_le_tsum t
      (fun n _ => Set.indicator_nonneg (fun m _ => hf m) n)).trans_eq (hprod s).tsum_eq)
    refine sum_le_sum fun n hn => ?_
    by_cases h : n ∈ S
    · have hmem : n ∈ D s := by
        refine Nat.mem_factoredNumbers'.mpr fun p hpr hd => ?_
        have hpn := Nat.mem_primeFactors.mpr ⟨hpr, hd, h.1⟩
        refine mem_image.mpr ⟨⟨p, h.2 p hpn⟩, hlarge ?_, rfl⟩
        exact mem_subtype.mpr (mem_biUnion.mpr ⟨n, hn, hpn⟩)
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun m _ => hf m) n
  have hsm : Summable (S.indicator f) := by
    refine summable_of_sum_le (c := exp (2 * ∑' p : P, 1 / ((p : ℕ) : ℝ)))
      (Set.indicator_nonneg (fun m _ => hf m)) (fun t => ?_)
    obtain ⟨s, h⟩ := (hcover t).exists
    apply le_trans (h.trans (finite_product_le hp s))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum s (fun p _ => by positivity)) (by norm_num))
  have hall := hasSum_subtype_iff_indicator.mpr hsm.hasSum
  refine ⟨_, hall, ?_⟩
  change HasProd g (∑' n, S.indicator f n)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨t, ht⟩ := ((tendsto_order.mp hsm.hasSum).1 c hc).exists
    exact (hcover t).mono fun s h => lt_of_lt_of_le ht h
  · intro c hc
    refine Eventually.of_forall fun s => lt_of_le_of_lt ?_ hc
    rw [← (hprod s).tsum_eq]
    exact (hprod s).summable.tsum_le_tsum (Set.indicator_le_indicator_of_subset (hD s) hf) hsm

end GoldbachCircleToolkit.LowOrderSeries
