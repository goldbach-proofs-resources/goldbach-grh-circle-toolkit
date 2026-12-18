import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.PolynomialEnergyKit

/-!
# Signed triples with two prescribed sums

An ordered triple of integers has prescribed values of `a + b - c` and
`P(a) + P(b) - P(c)`. Require `a ≠ c` and `b ≠ c`. For a polynomial of
degree at least two, the number of these triples in the nonnegative box
of side length N is bounded by a constant times any positive power of N.

* `card_le_of_ne` gives a bound linear in the divisor count of the residual.
* `bounded_of_eq` handles a vanishing residual uniformly in the first sum.
* `card_le_rpow` combines both cases, uniformly in the prescribed values.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section
open Finset Polynomial Filter
namespace GoldbachCircleToolkit.SignedPolynomialTriple

/-- The last coordinate is the one subtracted in both sums. -/
def IsFiber (P : ℤ[X]) (s t : ℤ) (T : Finset (ℤ × ℤ × ℤ)) : Prop :=
  ∀ v ∈ T, v.1 + v.2.1 - v.2.2 = s ∧
    P.eval v.1 + P.eval v.2.1 - P.eval v.2.2 = t ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2

variable {P : ℤ[X]} {s t : ℤ} {T : Finset (ℤ × ℤ × ℤ)}

/-- All Taylor coefficients through the degree are eventually positive. -/
private theorem taylor_pos (Q : ℚ[X]) (hQ : 0 < Q.leadingCoeff) :
    ∀ᶠ m : ℚ in atTop, ∀ i ∈ Set.Iic Q.natDegree, 0 < (taylor m Q).coeff i := by
  apply (eventually_all_finite (Set.finite_Iic _)).mpr
  intro i hi
  change i ≤ Q.natDegree at hi
  obtain rfl | h := hi.eq_or_lt
  · exact Eventually.of_forall fun m => by rw [coeff_taylor_natDegree]; exact hQ
  let D := hasseDeriv i Q
  have top : 0 < D.coeff (Q.natDegree - i) := by
    rw [show D = hasseDeriv i Q from rfl, hasseDeriv_coeff, Nat.sub_add_cancel hi,
      coeff_natDegree]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hi) hQ
  have deg : D.natDegree = Q.natDegree - i :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_hasseDeriv_le Q i) top.ne'
  have pos : 0 < D.leadingCoeff := by rwa [← coeff_natDegree, deg]
  have dp : 0 < D.degree := by
    by_contra! e
    have := natDegree_le_of_degree_le (p := D) (n := 0) (by simpa using e)
    omega
  simp only [taylor_coeff]
  exact (tendsto_atTop_of_leadingCoeff_nonneg dp pos.le).eventually_gt_atTop 0

private theorem symmetric_lt {Q : ℚ[X]} {m x y : ℚ} (hd : 2 ≤ Q.natDegree)
    (hc : ∀ i ∈ Set.Iic Q.natDegree, 0 < (taylor m Q).coeff i) (hxy : |x| < |y|) :
    Q.eval (m + x) + Q.eval (m - x) < Q.eval (m + y) + Q.eval (m - y) := by
  have expand (u : ℚ) : Q.eval (m + u) + Q.eval (m - u) =
      ∑ i ∈ range (Q.natDegree + 1), (taylor m Q).coeff i * (u^i + (-u)^i) := by
    rw [add_comm m u, sub_eq_neg_add, ← taylor_eval, ← taylor_eval]
    simp only [eval_eq_sum_range, natDegree_taylor, ← sum_add_distrib, mul_add]
  rw [expand, expand]
  apply sum_lt_sum
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).le
    rcases Nat.even_or_odd i with he | ho
    · have hv : x^i ≤ y^i := by
        simpa only [he.pow_abs] using pow_le_pow_left₀ (abs_nonneg _) hxy.le i
      rw [he.neg_pow, he.neg_pow]
      exact add_le_add hv hv
    simp only [ho.neg_pow, add_neg_cancel, le_refl]
  refine ⟨2, mem_range.mpr (by omega), mul_lt_mul_of_pos_left ?_ (hc 2 hd)⟩
  have lt : x^2 < y^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hxy (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [neg_sq, neg_sq]
  exact add_lt_add lt lt

/-- With large enough total, equal sums of two arguments and their
polynomial values determine the pair up to order. The arguments can have
either sign, even when the degree is odd. -/
theorem pair_rigidity (P : ℤ[X]) (hd : 2 ≤ P.natDegree) :
    ∃ K : ℕ, ∀ a b c d : ℤ, (K : ℤ) ≤ a + b → a + b = c + d →
      P.eval a + P.eval b = P.eval c + P.eval d → a = c ∨ b = c := by
  let R := P.map (Int.castRingHom ℚ)
  have hr : R.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P
  have ne := leadingCoeff_ne_zero.mpr (show R ≠ 0 by
    intro h
    rw [h, natDegree_zero] at hr
    omega)
  let Q := C R.leadingCoeff * R
  have hq : 2 ≤ Q.natDegree := by unfold Q; rw [natDegree_C_mul ne, hr]; exact hd
  have pos : 0 < Q.leadingCoeff := by
    unfold Q
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact mul_self_pos.mpr ne
  obtain ⟨M, hM⟩ := eventually_atTop.mp (taylor_pos Q pos)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M)
  refine ⟨K, ?_⟩
  intro a b c d hlarge hsum heq
  let m := ((a : ℚ) + b) / 2
  have h₁ : (K : ℚ) ≤ (a : ℚ) + b := by exact_mod_cast hlarge
  have h₂ : (a : ℚ) + b = (c : ℚ) + d := by exact_mod_cast hsum
  have hc := hM m (by unfold m; linarith)
  have ev (z : ℤ) : Q.eval (z : ℚ) = R.leadingCoeff * ((P.eval z : ℤ) : ℚ) := by
    unfold Q
    rw [eval_mul, eval_C]
    exact congrArg (R.leadingCoeff * ·) (eval_map_apply (p := P) (Int.castRingHom ℚ) z)
  have sym : Q.eval (m + (a - m)) + Q.eval (m - (a - m)) =
      Q.eval (m + (c - m)) + Q.eval (m - (c - m)) := by
    rw [show m + (a - m) = a by ring, show m + (c - m) = c by ring,
      show m - (a - m) = b by unfold m; ring, show m - (c - m) = d by unfold m; linarith]
    simp only [ev, ← mul_add, ← Int.cast_add, heq]
  have same : |a - m| = |c - m| := by
    rcases lt_trichotomy |a - m| |c - m| with lt | eq | gt
    · exact ((symmetric_lt hq hc lt).ne sym).elim
    · exact eq
    exact ((symmetric_lt hq hc gt).ne sym.symm).elim
  rcases abs_eq_abs.mp same with e | e
  · left; exact_mod_cast (show (a : ℚ) = c by linarith)
  right
  unfold m at e
  exact_mod_cast (show (b : ℚ) = c by linarith)

private theorem fixed_second (hd : 2 ≤ P.natDegree) (hT : IsFiber P s t T) (b : ℤ) :
    (T.filter fun v => v.2.1 = b).card ≤ P.natDegree - 1 := by
  let U := T.filter fun v => v.2.1 = b
  rcases U.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · change U.card ≤ _
    rw [he, card_empty]
    exact Nat.zero_le _
  have diff (r : ℤ × ℤ × ℤ) (hr : r ∈ U) : r.1 = r.2.2 + (s - b) := by
    obtain ⟨mem, e⟩ := mem_filter.mp hr
    have := (hT r mem).1
    omega
  have hn : s - b ≠ 0 := by
    have := diff v hv
    have h := (hT v (mem_filter.mp hv).1).2.2.1
    omega
  let R := P.comp (X + C (s - b)) - P
  have deg : R.natDegree = P.natDegree - 1 := poly_diff_shift_natDegree P hd hn
  apply le_trans _ ((poly_eval_eq_card_le R (by omega)
    (U.image fun r => r.2.2) (t - P.eval b)).trans_eq deg)
  apply card_le_card_of_injOn (fun r : ℤ × ℤ × ℤ => r.2.2)
  · intro r hr
    obtain ⟨mem, e⟩ := mem_filter.mp hr
    have val := (hT r mem).2.1
    rw [e] at val
    refine mem_filter.mpr ⟨mem_image_of_mem _ hr, ?_⟩
    change R.eval r.2.2 = _
    rw [show R = P.comp (X + C (s - b)) - P from rfl, eval_sub, eval_comp, eval_add,
      eval_X, eval_C, ← diff r hr]
    omega
  intro x hx y hy eq
  have e : x.2.2 = y.2.2 := eq
  exact Prod.ext ((diff x hx).trans ((congrArg (· + (s - b)) e).trans (diff y hy).symm))
    (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e)

private theorem project_second (hd : 2 ≤ P.natDegree) (hT : IsFiber P s t T)
    {B : Finset ℤ} (mem : ∀ r ∈ T, r.2.1 ∈ B) :
    T.card ≤ B.card * (P.natDegree - 1) := by
  rw [card_eq_sum_card_fiberwise (s := T) (t := B) (f := fun r : ℤ × ℤ × ℤ => r.2.1) mem]
  apply (sum_le_sum (s := B) fun b _ => fixed_second hd hT b).trans_eq
  rw [sum_const, smul_eq_mul]

/-- If the residual vanishes and the two positive-sign inputs are
nonnegative, the bound depends only on the polynomial. -/
theorem bounded_of_eq (P : ℤ[X]) (hd : 2 ≤ P.natDegree) :
    ∃ K : ℕ, ∀ s T, IsFiber P s (P.eval s) T →
      (∀ r ∈ T, 0 ≤ r.1 ∧ 0 ≤ r.2.1) → T.card ≤ K := by
  obtain ⟨L, hL⟩ := pair_rigidity P hd
  refine ⟨L * (P.natDegree - 1), ?_⟩
  intro s T hT nn
  have inside (r) (hr : r ∈ T) : r.2.1 ∈ Ico (0 : ℤ) L := by
    obtain ⟨sum, val, a, b⟩ := hT r hr
    obtain ⟨ha, hb⟩ := nn r hr
    apply mem_Ico.mpr
    refine ⟨hb, ?_⟩
    by_contra! high
    exact (hL r.1 r.2.1 r.2.2 s (by omega) (by omega) (by omega)).elim a b
  simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast] using project_second hd hT inside

/-- Nonzero residual. No restriction on the signs or the magnitudes of
the three inputs is needed for this finite estimate. -/
theorem card_le_of_ne (hd : 2 ≤ P.natDegree) (hT : IsFiber P s t T) (hne : t ≠ P.eval s) :
    T.card ≤ 2 * (t - P.eval s).natAbs.divisors.card * (P.natDegree - 1) := by
  let D := (t - P.eval s).natAbs.divisors
  let B := D.image (fun n : ℕ => s - n) ∪ D.image (fun n : ℕ => s + n)
  have small : B.card ≤ 2 * D.card := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  apply le_trans _ (Nat.mul_le_mul_right _ small)
  apply project_second hd hT
  intro r hr
  obtain ⟨sum, val, _, _⟩ := hT r hr
  have e : s - r.2.1 = r.1 - r.2.2 := by omega
  have first : s - r.2.1 ∣ P.eval r.1 - P.eval r.2.2 := by
    rw [e]; exact sub_dvd_eval_sub ..
  have divides : s - r.2.1 ∣ t - P.eval s :=
    (dvd_sub first (sub_dvd_eval_sub s r.2.1 P)).trans (dvd_of_eq (by omega))
  have mem : (s - r.2.1).natAbs ∈ D := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr divides, Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)⟩
  rcases Int.natAbs_eq_iff.mp (rfl : (s - r.2.1).natAbs = _) with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨_, mem, by omega⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_, mem, by omega⟩)

private def size (P : ℤ[X]) : ℕ :=
  ∑ i ∈ range (P.natDegree + 1), (P.coeff i).natAbs

private theorem eval_bound (P : ℤ[X]) {x : ℤ} {M : ℕ} (hM : 1 ≤ M) (hx : x.natAbs ≤ M) :
    (P.eval x).natAbs ≤ size P * M ^ P.natDegree := by
  rw [← Int.ofNat_le, Int.natCast_natAbs, eval_eq_sum_range, size, sum_mul, Nat.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow, Nat.cast_mul, Int.natCast_natAbs, Nat.cast_pow, ← Int.natCast_natAbs x]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast (Nat.pow_le_pow_left hx i).trans
    (Nat.pow_le_pow_right hM (Nat.le_of_lt_succ (mem_range.mp hi)))

private theorem residual_bound {N : ℕ} (hn : 1 ≤ N) (hT : IsFiber P s t T)
    (box : ∀ r ∈ T, r.1.natAbs ≤ N ∧ r.2.1.natAbs ≤ N ∧ r.2.2.natAbs ≤ N)
    (ne : T.Nonempty) :
    (t - P.eval s).natAbs ≤ (4 * size P * 3^P.natDegree) * N^P.natDegree := by
  obtain ⟨r, hr⟩ := ne
  obtain ⟨a, b, c⟩ := box r hr
  obtain ⟨sum, val, _, _⟩ := hT r hr
  have hs : s.natAbs ≤ 3 * N := by
    rw [← sum]
    exact (Int.natAbs_sub_le ..).trans
      ((Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add a b)) c).trans_eq (by ring))
  have bound := fun x (hx : Int.natAbs x ≤ 3 * N) =>
    eval_bound P (by omega : 1 ≤ 3 * N) hx
  have a' := bound r.1 (by omega)
  have b' := bound r.2.1 (by omega)
  have c' := bound r.2.2 (by omega)
  rw [← val]
  apply (Int.natAbs_sub_le ..).trans
  apply (Nat.add_le_add ((Int.natAbs_sub_le ..).trans
    (Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add a' b')) c')) (bound s hs)).trans_eq
  rw [mul_pow]
  ring

/-- For every positive ε one constant works for every N ≥ 1 and both
prescribed sums. The subtracted input can range all the way down to -N. -/
theorem card_le_rpow (P : ℤ[X]) (hd : 2 ≤ P.natDegree) {ε : ℝ} (hp : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 1 ≤ N → ∀ s t T, IsFiber P s t T →
      (∀ r ∈ T, r.1 ∈ Icc (0 : ℤ) N ∧ r.2.1 ∈ Icc (0 : ℤ) N ∧ r.2.2 ∈ Icc (-(N : ℤ)) N) →
      (T.card : ℝ) ≤ L * (N : ℝ) ^ ε := by
  let d := P.natDegree
  let W := 4 * size P * 3^d
  let δ := ε / (d : ℝ)
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by unfold d; omega)
  have ds : 0 < δ := div_pos hp dp
  obtain ⟨L, lp, divisors⟩ := divisor_card_le_rpow ds
  obtain ⟨K, zero⟩ := bounded_of_eq P hd
  let C₀ := 2 * L * (W : ℝ)^δ * ((d - 1 : ℕ) : ℝ)
  have cp : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨K + 1 + C₀, by positivity, ?_⟩
  intro N hn s t T hT box
  rcases T.eq_empty_or_nonempty with e | ne
  · rw [e, card_empty, Nat.cast_zero]; positivity
  have data (r) (hr : r ∈ T) := box r hr
  by_cases h : t = P.eval s
  · subst t
    have le := zero s T hT (fun r hr =>
      ⟨(mem_Icc.mp (data r hr).1).1, (mem_Icc.mp (data r hr).2.1).1⟩)
    apply (Nat.cast_le.mpr le).trans
    exact (show (K : ℝ) ≤ K + 1 + C₀ by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) hp.le))
  have small : (t - P.eval s).natAbs ≤ W * N^d := by
    apply residual_bound hn hT _ ne
    intro r hr
    obtain ⟨a, b, c⟩ := data r hr
    rw [mem_Icc] at a b c
    exact ⟨by omega, by omega, by omega⟩
  have ratio : ((t - P.eval s).natAbs.divisors.card : ℝ) ≤ L * ((W : ℝ)^δ * (N : ℝ)^ε) := by
    apply (divisors _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr h))).trans
    apply mul_le_mul_of_nonneg_left _ lp.le
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr small) ds.le).trans_eq
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity), show (d : ℝ) * δ = ε by
        unfold δ; field_simp]
  apply (Nat.cast_le.mpr (card_le_of_ne hd hT h)).trans
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio
    (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show C₀ ≤ K + 1 + C₀ by linarith [(Nat.cast_nonneg (α := ℝ) K)]) (by positivity : 0 ≤ (N : ℝ)^ε))
  unfold C₀ d
  exact le_of_eq (by ring)

end GoldbachCircleToolkit.SignedPolynomialTriple
