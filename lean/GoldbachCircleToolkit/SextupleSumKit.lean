import Mathlib
import GoldbachCircleToolkit.LargeValuesRankinSieveKit

/-!
# Finite-sum rearrangement, hyperbolic cutoff correlation and bilinear energy bounds

Small reusable lemmas that recur across circle-method and bilinear-estimate files:

* six- and seven-fold finite sums: moving the outermost index to the innermost position
  (`sum_comm7`), expanding a product of two three-fold sums (`sum3_mul_sum3`),
  and the triangle inequality (`norm_sum6_le`); the termwise difference of two six-fold sums is a
  private lemma, a six-fold instance of `Finset.sum_sub_distrib`;
* two hyperbolic columns `m * n₁ ≤ X` and `m * n₂ ≤ X` meet in an ordinary integer interval
  (`filter_common_support`), which gives an exact cutoff correlation identity
  (`cutoff_correlation`);
* a Type-II bilinear energy bound with a constant cap on every correlation row
  (`norm_bilinear_sq_le_energy`);
* the elementary second moment of the von Mangoldt function over an interval
  (`mangoldt_column_energy_le`);
* the first logarithmic moment of a finite Euler product over the powerset
  (`powerset_moment`);
* a two-sided tangent bound for binomial coefficients valid at every index
  (`choose_key_pointwise`);
* splitting an interval integral along an arbitrary measurable set
  (`indicator_integral_split`).

Statements follow declarations of the goldbach-proofs repository (Apache-2.0).  The
attribution card records the exact correspondence and which proof is derived here from
a result already on main.
-/

namespace GoldbachCircleToolkit.SextupleSum

open Finset ComplexConjugate
open scoped BigOperators

/-! ### Six- and seven-fold finite sums -/

/-- Move the outermost of seven nested finite sums to the innermost position. -/
theorem sum_comm7 {R : Type*} [AddCommMonoid R] (Q A B C : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f q a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ∑ q ∈ Q, f q a b m r n s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

/-- Expand the product of two three-fold sums into a six-fold sum. -/
theorem sum3_mul_sum3 {R : Type*} [Semiring R] (A B C : Finset ℕ) (f g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ m ∈ B, ∑ n ∈ C, f a m n) * (∑ b ∈ A, ∑ r ∈ B, ∑ s ∈ C, g b r s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a m n * g b r s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

/-- The difference of two six-fold sums is the six-fold sum of the differences.
Private: a six-fold instance of `Finset.sum_sub_distrib`, and the gate's confirmation step
reports it as a restatement of `GoldbachCircleToolkit.TwistedFiberShiftsKit.BilinearGridError.sum_sub_eq`,
so it is not published a second time. -/
private theorem sum6_sub {R : Type*} [AddCommGroup R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) -
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s - g a b m r n s) := by
  simp only [Finset.sum_sub_distrib]

/-- The triangle inequality for a six-fold sum of complex terms.  `MajorArcGRH.norm_shift_combo`
is a triangle inequality of the same shape for `∑ s, w s * (A s - B s)` over `Finset ℤ` with a
pointwise error `E + T s`; this one is the plain six-fold bound over arbitrary index sets. -/
theorem norm_sum6_le (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s‖ ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ‖f a b m r n s‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  exact norm_sum_le _ _

/-! ### Hyperbolic cutoff -/

/-- Two hyperbolic cutoffs on the same index amount to one cutoff by the larger
column index. -/
private theorem product_support_iff (X m n₁ n₂ : ℕ) (hn : 0 < max n₁ n₂) :
    (m * n₁ ≤ X ∧ m * n₂ ≤ X) ↔ m ≤ X / max n₁ n₂ := by
  rw [Nat.le_div_iff_mul_le hn, mul_max, max_le_iff]

/-- Intersecting two hyperbolic columns leaves an ordinary integer interval.
Empty intervals and a zero value of one of the two column indices are allowed. -/
theorem filter_common_support (X L U n₁ n₂ : ℕ) (hn : 0 < max n₁ n₂) :
    (Finset.Icc L U).filter (fun m => m * n₁ ≤ X ∧ m * n₂ ≤ X) =
      Finset.Icc L (min U (X / max n₁ n₂)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, product_support_iff X m n₁ n₂ hn, le_min_iff]
  tauto

/-- Exact correlation identity for arbitrary complex hyperbolic columns. -/
theorem cutoff_correlation (X L U n₁ n₂ : ℕ) (hn : 0 < max n₁ n₂) (f g : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc L U,
      (if m * n₁ ≤ X then f m else 0) *
        conj (if m * n₂ ≤ X then g m else 0)) =
      ∑ m ∈ Finset.Icc L (min U (X / max n₁ n₂)), f m * conj (g m) := by
  rw [← filter_common_support X L U n₁ n₂ hn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h₁ : m * n₁ ≤ X <;> by_cases h₂ : m * n₂ ≤ X <;> simp [h₁, h₂]

/-! ### Bilinear energy with a constant row cap -/

/-- Reversing a correlation conjugates it, hence preserves its norm. -/
private theorem correlation_norm_symm {α β : Type*} (s : Finset α)
    (z : α → β → ℂ) (n k : β) :
    ‖∑ m ∈ s, z m n * starRingEnd ℂ (z m k)‖ =
      ‖∑ m ∈ s, z m k * starRingEnd ℂ (z m n)‖ := by
  have hc : (∑ m ∈ s, z m n * starRingEnd ℂ (z m k)) =
      starRingEnd ℂ (∑ m ∈ s, z m k * starRingEnd ℂ (z m n)) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hc, Complex.norm_conj]

/-- A finite real Schur bound, proved by symmetrizing `2xy ≤ x² + y²`.
The coefficients need not be nonnegative. -/
private theorem symmetric_weighted_sum_le {β : Type*} (t : Finset β)
    (f : β → ℝ) (K : β → β → ℝ)
    (hK : ∀ n ∈ t, ∀ k ∈ t, 0 ≤ K n k)
    (hsym : ∀ n ∈ t, ∀ k ∈ t, K n k = K k n) :
    (∑ n ∈ t, ∑ k ∈ t, f n * f k * K n k) ≤
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
  have hfirst : (∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    simp only [Finset.mul_sum]
  have hsecond : (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    rw [hsym k hk n hn]
  calc
    _ ≤ ∑ n ∈ t, ∑ k ∈ t, (f n ^ 2 * K n k + f k ^ 2 * K n k) / 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro k hk
      nlinarith [mul_nonneg (sq_nonneg (f n - f k)) (hK n hn k hk)]
    _ = ((∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) +
        (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k)) / 2 := by
      simp only [add_div, Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hfirst, hsecond]; ring

/-- Type-II energy bound using a constant cap on the absolute correlation rows.  Unlike the
bounded-coefficient version, this retains both coefficient squared sums and therefore applies
directly to divisor-coefficient second-moment estimates.

The Cauchy--Schwarz expansion it starts from is
`GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq` (read with the two
index sets exchanged); `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound`
and `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz` are that expansion with the
energy of the inner sums kept as a real part; the symmetrization under the row bound `C` is what
is added here.  `GoldbachCircleToolkit.CrossSchurKit.cross_pairing`
is a different estimate: there both weights sit on the same index set and the cap is entrywise,
whereas here the weights sit on the two different index sets and the cap is one constant for
every row. -/
theorem norm_bilinear_sq_le_energy {α β : Type*} (s : Finset α) (t : Finset β)
    (a : α → ℂ) (b : β → ℂ) (z : α → β → ℂ) (C : ℝ)
    (hrow : ∀ n ∈ t,
      (∑ k ∈ t, ‖∑ m ∈ s, z m n * starRingEnd ℂ (z m k)‖) ≤ C) :
    ‖∑ m ∈ s, a m * ∑ n ∈ t, b n * z m n‖ ^ 2 ≤
      (∑ m ∈ s, ‖a m‖ ^ 2) * C * (∑ n ∈ t, ‖b n‖ ^ 2) := by
  have hweight := symmetric_weighted_sum_le t (fun n => ‖b n‖)
    (fun n k => ‖∑ m ∈ s, z m n * starRingEnd ℂ (z m k)‖)
    (fun _ _ _ _ => norm_nonneg _)
    (fun n _ k _ => correlation_norm_symm s z n k)
  have hbound :
      (∑ n ∈ t, ∑ k ∈ t, ‖b n‖ * ‖b k‖ *
        ‖∑ m ∈ s, z m n * starRingEnd ℂ (z m k)‖) ≤
      C * ∑ n ∈ t, ‖b n‖ ^ 2 := by
    refine hweight.trans ?_
    rw [Finset.mul_sum t (fun n => (‖b n‖ : ℝ) ^ 2) C]
    apply Finset.sum_le_sum
    intro n hn
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hrow n hn) (sq_nonneg ‖b n‖)
  have hswap : (∑ m ∈ s, a m * ∑ n ∈ t, b n * z m n) =
      ∑ n ∈ t, b n * ∑ m ∈ s, a m * z m n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hswap]
  calc
    _ ≤ (∑ m ∈ s, ‖a m‖ ^ 2) *
        (∑ n ∈ t, ∑ k ∈ t, ‖b n‖ * ‖b k‖ *
          ‖∑ m ∈ s, z m n * starRingEnd ℂ (z m k)‖) :=
      GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq t s a
        (fun n m => z m n) b
    _ ≤ (∑ m ∈ s, ‖a m‖ ^ 2) * (C * ∑ n ∈ t, ‖b n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

/-! ### von Mangoldt column energy -/

/-- The elementary bounded-weight column energy: the von Mangoldt function is at most `log`
on `(0, T]`, so its second moment over any sub-interval is at most `T (log T)²`. -/
theorem mangoldt_column_energy_le (V T : ℕ) :
    (∑ n ∈ Finset.Ioc V T, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2) ≤
      (T : ℝ) * (Real.log T) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc V T, (Real.log T) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := Finset.mem_Ioc.mp hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le V) h.1
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast h.2))
    _ = ((T - V : ℕ) : ℝ) * (Real.log T) ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T V) (sq_nonneg _)

/-! ### Powerset moment -/

/-- First logarithmic moment of a finite Euler product over the powerset. -/
theorem powerset_moment (s : Finset ℕ) (g l : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ t ∈ s.powerset, (∏ i ∈ t, g i) * (∑ i ∈ t, l i)) =
      (∏ i ∈ s, (1 + g i)) * (∑ i ∈ s, g i / (1 + g i) * l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : 1 + g a ≠ 0 := by have := hg a (Finset.mem_insert_self ..); linarith
    have hi := ih (fun p hp => hg p (mem_insert_of_mem hp))
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hexp : (∑ t ∈ s.powerset, (∏ i ∈ insert a t, g i) * (∑ i ∈ insert a t, l i)) =
        g a * l a * (∏ i ∈ s, (1 + g i)) +
        g a * (∑ t ∈ s.powerset, (∏ i ∈ t, g i) * (∑ i ∈ t, l i)) := by
      rw [Finset.prod_one_add s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      ring
    rw [hexp, hi]
    field_simp
    ring

/-! ### Binomial tangent bound -/

/-- Two-sided tangent bound for binomial coefficients, valid at every index `n`: the chord
through `(B, C(B, A))` with slope `C(B, A - 1)` lies below `n ↦ C(n, A)`.
`GoldbachCircleToolkit.OccupancyBinom.choose_tangent_lower` (for `n ≤ B`) and
`GoldbachCircleToolkit.OccupancyBinom.choose_tangent_upper` (for `B ≤ n`) say the same thing
with the factor `B - n` or `n - B` written out; this is the two of them as one inequality
without a case split, proved directly by the two inductions.
`GoldbachCircleToolkit.BinomialDescFactorialRatio.mul_choose_pred_pred` is the identity
`a * C(a - 1, b - 1) = b * C(a, b)`, which rearranges the slope but does not bound it. -/
theorem choose_key_pointwise (A B : ℕ) (hA : 1 ≤ A) (_hAB : A ≤ B) (n : ℕ) :
    B.choose (A - 1) * n + B.choose A ≤ n.choose A + B.choose (A - 1) * B := by
  have hpas : ∀ k, (k + 1).choose A = k.choose A + k.choose (A - 1) := by
    intro k
    have h := Nat.choose_succ_succ' k (A - 1)
    rw [Nat.sub_add_cancel hA] at h
    simpa [Nat.add_comm] using h
  rcases le_or_gt n B with hn | hn
  · have hmain : B.choose A ≤ n.choose A + B.choose (A - 1) * (B - n) := by
      revert hn
      refine Nat.decreasingInduction (n := B) (m := n)
        (motive := fun m _ => B.choose A ≤ m.choose A + B.choose (A - 1) * (B - m)) ?_ ?_
      · intro k hk ih
        have hle : k.choose (A - 1) ≤ B.choose (A - 1) := Nat.choose_le_choose _ (le_of_lt hk)
        rw [hpas k] at ih
        have hd : B - k = B - (k + 1) + 1 := by omega
        rw [hd]
        nlinarith [ih, hle]
      · simp
    nlinarith [hmain, Nat.sub_add_cancel hn]
  · have hlt : B ≤ n := le_of_lt hn
    have hmain : B.choose A + B.choose (A - 1) * (n - B) ≤ n.choose A := by
      revert hlt
      refine Nat.le_induction (motive := fun m _ => B.choose A + B.choose (A - 1) * (m - B) ≤ m.choose A) ?_ ?_ n
      · simp
      · intro m hm ih
        have hle : B.choose (A - 1) ≤ m.choose (A - 1) := Nat.choose_le_choose _ hm
        rw [hpas m]
        have hd : m + 1 - B = (m - B) + 1 := by omega
        rw [hd]
        nlinarith [ih, hle]
    nlinarith [hmain, Nat.sub_add_cancel hlt]

/-! ### Indicator split of an interval integral -/

open MeasureTheory in
/-- Split any interval-integrable complex function at an arbitrary measurable set. -/
theorem indicator_integral_split {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    intervalIntegral (s.indicator f) a b volume +
      intervalIntegral (sᶜ.indicator f) a b volume = intervalIntegral f a b volume := by
  have hi {u : Set ℝ} (hu : MeasurableSet u) :
      IntervalIntegrable (u.indicator f) volume a b :=
    ⟨hf.1.indicator hu, hf.2.indicator hu⟩
  rw [← intervalIntegral.integral_add (hi hs) (hi hs.compl)]
  apply congrArg (fun g : ℝ → ℂ => intervalIntegral g a b volume)
  funext t
  by_cases ht : t ∈ s <;> simp [ht]

end GoldbachCircleToolkit.SextupleSum
