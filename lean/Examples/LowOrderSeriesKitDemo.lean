import GoldbachCircleToolkit.LowOrderSeriesKit
import GoldbachCircleToolkit.PrimeSupportDensityKit

/-! Reciprocal sums for the low-order primes in Kurlberg–Pomerance, Lemma 6. -/

namespace GoldbachCircleToolkit.LowOrderSeries

open Real

/-- Primes dividing the base may be included. Only the coprime primes are
subject to the order bound. The logarithmic weight can have any exponent below two. -/
theorem lowOrderPrimesDemo {a : ℕ} (ha : 1 < a) (P : Set ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, a.Coprime p →
      (orderOf (a : ZMod p) : ℝ) ^ 2 * log p ^ 2 ≤ p)
    {u : ℝ} (hu : u < 2) :
    Summable (fun p : P => log (p : ℕ) ^ u / (p : ℕ)) := by
  classical
  let Q := {p ∈ P | a.Coprime p}
  let f (p : ℕ) := log p ^ u / (p : ℝ)
  have hf (p) : 0 ≤ f p := by
    have := log_natCast_nonneg p
    dsimp only [f]
    positivity
  have hpair : Q.Pairwise Nat.Coprime := by
    intro p h q h' hne
    exact (Nat.coprime_primes (hp p h.1) (hp q h'.1)).mpr hne
  have hQ : Summable (Q.indicator f) := by
    apply summable_subtype_iff_indicator.mp
    refine summable_log_weight_of_order_le ha Q hpair
      (fun p h => ⟨(hp p h.1).one_lt, h.2⟩) hu ?_
    intro p h
    simpa using hb p h.1 h.2
  let D : Set ℕ := a.primeFactors
  have hD : Summable (D.indicator f) :=
    summable_subtype_iff_indicator.mp (a.primeFactors.finite_toSet.summable f)
  apply (summable_subtype_iff_indicator (s := P) (f := f)).mpr
  refine (hQ.add hD).of_nonneg_of_le (Set.indicator_nonneg (fun p _ => hf p)) ?_
  intro p
  have hq : 0 ≤ Q.indicator f p := Set.indicator_nonneg (fun k _ => hf k) p
  have hd : 0 ≤ D.indicator f p := Set.indicator_nonneg (fun k _ => hf k) p
  by_cases h : p ∈ P
  · rw [Set.indicator_of_mem h]
    by_cases hu' : a.Coprime p
    · rw [Set.indicator_of_mem (show p ∈ Q from ⟨h, hu'⟩)]
      exact le_add_of_nonneg_right hd
    · have hdiv : p ∣ a := by
        by_contra hn
        exact hu' (((hp p h).coprime_iff_not_dvd.mpr hn).symm)
      have hx : p ∈ D := Nat.mem_primeFactors.mpr ⟨hp p h, hdiv, by omega⟩
      rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_left hq
  · rw [Set.indicator_of_notMem h]
    exact add_nonneg hq hd

/-- The convergent Euler product of Lemma 6, equation (2), including
all prime divisors of the base and the integer one. -/
theorem lowOrderEulerProductDemo {a : ℕ} (ha : 1 < a) :
    let P := {p : ℕ | Nat.Prime p ∧ (p ∣ a ∨
      (orderOf (a : ZMod p) : ℝ) ^ 2 * log p ^ 2 ≤ p)}
    let S := {n : ℕ | n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P}
    ∃ z : ℝ, HasSum (fun n : S => 1 / ((n : ℕ) : ℝ)) z ∧
      HasProd (fun p : P => (1 - 1 / ((p : ℕ) : ℝ))⁻¹) z := by
  intro P S
  have hp (p) (h : p ∈ P) : Nat.Prime p := h.1
  apply hasSum_and_hasProd_of_prime_support P hp
  have hb (p) (h : p ∈ P) (hu : a.Coprime p) :=
    h.2.resolve_left ((hp p h).coprime_iff_not_dvd.mp hu.symm)
  simpa only [Real.rpow_zero] using
    lowOrderPrimesDemo ha P hp hb (by norm_num : (0 : ℝ) < 2)

/-- Finite form of the prime count in Lemma 6. Split at the square root to
get an explicit leading constant without an estimate for the number of primes. -/
theorem lowOrderPrimeCountDemo {a X : ℕ} (ha : 1 < a) (hX : 1 < X) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ X)
    (hb : ∀ p ∈ P, a.Coprime p →
      (orderOf (a : ZMod p) : ℝ) ^ 2 * log p ^ 2 ≤ p) :
    (P.card : ℝ) ≤ a.primeFactors.card + √(X : ℝ) +
      8 * log a * X / log X ^ 3 := by
  let D := P.filter fun p => a.Coprime p ∧ √(X : ℝ) < p
  let r (m : ℕ) := orderOf (a : ZMod m)
  let Y := 2 * √(X : ℝ) / log X
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hl := log_pos hx
  have hy : 0 < Y := by dsimp only [Y]; positivity
  have hd {p} (h : p ∈ D) := Finset.mem_filter.mp h
  have hpr (p) (h : p ∈ D) := (hp p (hd h).1).1
  have hpair : (D : Set ℕ).Pairwise Nat.Coprime :=
    fun p h q h' => (Nat.coprime_primes (hpr p h) (hpr q h')).mpr
  have hlog (p) (h : p ∈ D) : log X / 2 ≤ log p := by
    rw [← Real.log_sqrt (by positivity)]
    exact Real.log_le_log (by positivity) (hd h).2.2.le
  have hr (p) (h : p ∈ D) : 0 < r p ∧ (r p : ℝ) ≤ Y := by
    have hu := (hd h).2.1
    have : NeZero p := ⟨(hpr p h).ne_zero⟩
    refine ⟨((ZMod.isUnit_iff_coprime a p).mpr hu).isOfFinOrder.orderOf_pos, ?_⟩
    have hsq : ((r p : ℝ) * log p) ^ 2 ≤ X := by
      rw [mul_pow]
      exact (hb p (hd h).1 hu).trans (Nat.cast_le.mpr (hp p (hd h).1).2)
    apply (le_div_iff₀ hl).mpr
    nlinarith [Real.le_sqrt_of_sq_le hsq,
      mul_le_mul_of_nonneg_left (hlog p h) (Nat.cast_nonneg (r p) : (0 : ℝ) ≤ _)]
  have hsum : ∑ k ∈ D.image r, (k : ℝ) ≤ Y ^ 2 := by
    have hsub : D.image r ⊆ Finset.Ioc 0 ⌊Y⌋₊ := by
      intro k hk
      obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Ioc.mpr ⟨(hr p h).1, Nat.le_floor (hr p h).2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    calc
      _ ≤ ∑ _k ∈ D.image r, Y := Finset.sum_le_sum fun k hk =>
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (hsub hk)).2).trans (Nat.floor_le hy.le)
      _ = ((D.image r).card : ℝ) * Y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hc).trans (Nat.floor_le hy.le)) hy.le
  have hD : (D.card : ℝ) ≤ 8 * log a * X / log X ^ 3 := by
    have h := sum_le_of_order_majorant ha D hpair
      (fun p h => ⟨(hpr p h).one_lt, (hd h).2.1⟩)
      (fun _ => log X / 2) (fun k => (k : ℝ)) (fun k => Nat.cast_nonneg k)
      (fun p hp => by
        rw [mul_comm (log p)]
        exact mul_le_mul_of_nonneg_left (hlog p hp) (Nat.cast_nonneg _))
    rw [Finset.sum_const, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log X / 2)
    apply le_trans (h.trans (mul_le_mul_of_nonneg_left hsum (log_natCast_nonneg a)))
    dsimp only [Y]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp; ring)
  have hsub : P ⊆ (a.primeFactors ∪ Finset.Ioc 0 ⌊√(X : ℝ)⌋₊) ∪ D := by
    intro p h
    obtain ⟨hpr, _⟩ := hp p h
    by_cases hpa : p ∣ a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hpr, hpa, by omega⟩))
    by_cases hsmall : (p : ℝ) ≤ √(X : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor hsmall⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨h, (hpr.coprime_iff_not_dvd.mpr hpa).symm, lt_of_not_ge hsmall⟩)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (by
    rw [Nat.cast_add, Nat.cast_add]
    exact add_le_add (add_le_add le_rfl (Nat.floor_le (by positivity))) hD)

/-- The supported-integer count of Kurlberg–Pomerance, Lemma 6, equation (3).
Here `H` is the sum from (2). Its value and the constant in the bound are
independent of both the cutoff and the finite test set. -/
theorem lowOrderSupportedCountDemo {a : ℕ} (ha : 1 < a) :
    let P := {p : ℕ | Nat.Prime p ∧ (p ∣ a ∨
      (orderOf (a : ZMod p) : ℝ) ^ 2 * log p ^ 2 ≤ p)}
    let S := {n : ℕ | n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P}
    let A := 11 * ((a.primeFactors.card : ℝ) + 1) + 8 * log a
    ∃ H : ℝ, HasSum (fun n : S => 1 / ((n : ℕ) : ℝ)) H ∧
      ∀ (X : ℕ), 1 < X → ∀ s : Finset ℕ, (∀ n ∈ s, n ∈ S ∧ n ≤ X) →
        (s.card : ℝ) ≤ (11 + 1248 * A * H ^ 2) * X / log X ^ 3 := by
  intro P S A
  obtain ⟨H, hsum, _⟩ := lowOrderEulerProductDemo ha
  refine ⟨H, hsum, ?_⟩
  have hA : 0 ≤ A := by
    have := log_natCast_nonneg a
    dsimp only [A]
    positivity
  have hP (y : ℕ) (q : Finset ℕ) (hq : ∀ p ∈ q, p ∈ P ∧ p ≤ y) :
      (q.card : ℝ) * log y ^ 3 ≤ A * y := by
    by_cases hy : 1 < y
    · have hbase := lowOrderPrimeCountDemo ha hy q
        (fun p h => ⟨(hq p h).1.1, (hq p h).2⟩)
        (fun p h hu => (hq p h).1.2.resolve_left
          ((hq p h).1.1.coprime_iff_not_dvd.mp hu.symm))
      have hy' : (1 : ℝ) < y := by exact_mod_cast hy
      have hl := log_pos hy'
      have hy1 := Real.one_le_sqrt.mpr hy'.le
      let w := (a.primeFactors.card : ℝ)
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have ht : w + √(y : ℝ) ≤ (w + 1) * √(y : ℝ) := by nlinarith
      calc
        _ ≤ ((w + 1) * √(y : ℝ) + 8 * log a * y / log y ^ 3) * log y ^ 3 :=
          mul_le_mul_of_nonneg_right (hbase.trans (add_le_add ht le_rfl)) (by positivity)
        _ = (w+1) * (√(y : ℝ) * log y ^ 3) + 8 * log a * y := by
          rw [add_mul, mul_assoc (w + 1), div_mul_cancel₀ _ (by positivity)]
        _ ≤ (w+1) * (11 * y) + 8 * log a * y :=
          (add_le_add (mul_le_mul_of_nonneg_left
            (PrimeSupportDensity.sqrt_mul_log_cube_le hy'.le) (by positivity)) le_rfl)
        _ = _ := by dsimp only [A, w]; ring
    · have he : y = 0 ∨ y = 1 := by omega
      rcases he with rfl | rfl <;> simp [hA]
  intro X hX s hs
  let f (n : ℕ) := 1 / (n : ℝ)
  have hsm : HasSum (S.indicator f) H := hasSum_subtype_iff_indicator.mp hsum
  let D := s.biUnion Nat.divisors
  have hd (d) (h : d ∈ D) : d ∈ S := by
    obtain ⟨n, hn, hdn⟩ := Finset.mem_biUnion.mp h
    have hn' := (hs n hn).1
    exact ⟨(Nat.pos_of_mem_divisors hdn).ne', fun p hp =>
      hn'.2 p (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdn) hn'.1 hp)⟩
  have hrec : (∑ d ∈ D, 1 / (d : ℝ)) ≤ H := by
    have h := hsm.summable.sum_le_tsum D (fun n _ =>
      Set.indicator_nonneg (fun m _ => by dsimp only [f]; positivity) n)
    rw [hsm.tsum_eq] at h
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun d h =>
      (Set.indicator_of_mem (hd d h) f).symm)) h
  have hl : 0 < log X := log_pos (by exact_mod_cast hX)
  apply (le_div_iff₀ (by positivity : 0 < log X ^ 3)).mpr
  apply le_trans (PrimeSupportDensity.card_mul_log_cube_le_of_prime_count hA hP hX.le s
    (fun n h => ⟨Nat.pos_of_ne_zero (hs n h).1.1, (hs n h).2, (hs n h).1.2⟩))
  gcongr

end GoldbachCircleToolkit.LowOrderSeries
