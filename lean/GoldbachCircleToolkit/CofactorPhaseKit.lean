/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Reindex prime incidences by cofactors and expand reciprocal degrees into cyclic twists of bounded total coefficient norm.
Use PrimeSplit.prime_split to obtain degree denominators and DegreePhase.degree_transfer to move their cyclic twists. -/
namespace GoldbachCircleToolkit.CofactorPhase

/-! Finite Ramaré decomposition with arbitrary complex weights. -/
namespace PrimeSplit
open Finset

variable {α ι β : Type*} [DecidableEq ι]

/-- Each nonempty incidence set distributes its total weight exactly once. -/
theorem split_sum (N : Finset α) (P : Finset ι) (hits : α → Finset ι)
    (f : α → ℂ) (hP : ∀ n ∈ N, hits n ⊆ P) :
    (∑ n ∈ N, f n) = (∑ n ∈ N with hits n = ∅, f n) +
      ∑ p ∈ P, ∑ n ∈ N with p ∈ hits n, f n / (hits n).card := by
  simp only [sum_filter]
  rw [sum_comm (s := P), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hP n hn)]
  by_cases h : hits n = ∅
  · simp [h]
  have hc : ((hits n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  rw [ite_eq_right h, zero_add, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]

/-- Reindex a single label by a cofactor map with explicit inverse.
The remaining weight may depend on the label, e.g. an additive phase. -/
theorem fiber_eq (N : Finset α) (hits : α → Finset ι) (f : α → ℂ)
    (p : ι) (M : Finset β) (join : β → α) (quot : α → β)
    (ω : β → ℕ) (a : ℂ) (b : β → ℂ)
    (hj : ∀ m ∈ M, join m ∈ N ∧ p ∈ hits (join m))
    (hq : ∀ n ∈ N, p ∈ hits n → quot n ∈ M)
    (hl : ∀ m ∈ M, quot (join m) = m)
    (hr : ∀ n ∈ N, p ∈ hits n → join (quot n) = n)
    (hc : ∀ m ∈ M, (hits (join m)).card = 1 + ω m)
    (hf : ∀ m ∈ M, f (join m) = a * b m) :
    (∑ n ∈ N with p ∈ hits n, f n / (hits n).card) =
      a * ∑ m ∈ M, b m / (1 + (ω m : ℂ)) := by
  rw [mul_sum]
  symm
  refine sum_nbij' join quot (fun m hm => mem_filter.mpr (hj m hm))
    (fun n hn => hq n (mem_filter.mp hn).1 (mem_filter.mp hn).2) hl
    (fun n hn => hr n (mem_filter.mp hn).1 (mem_filter.mp hn).2) ?_
  intro m hm
  rw [hf m hm, hc m hm, Nat.cast_add, Nat.cast_one, mul_div_assoc]

def divisorsIn (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter (fun p => p ∣ n)

def cofactors (N : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (N.filter (fun n => p ∣ n)).image (fun n => n / p)

/-- Exactly one new prime label on adjoining a prime not dividing m. -/
theorem count_mul (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {p m : ℕ} (hp : p ∈ P) (hm : ¬ p ∣ m) :
    (divisorsIn P (p * m)).card = 1 + (divisorsIn P m).card := by
  have he : divisorsIn P (p * m) = insert p (divisorsIn P m) := by
    ext q
    simp only [divisorsIn, mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hd⟩
      rcases (hP q hq).dvd_mul.mp hd with h | h
      · exact Or.inl (((Nat.dvd_prime (hP p hp)).mp h).resolve_left (hP q hq).ne_one)
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, hd⟩)
      · exact ⟨hp, dvd_mul_right _ _⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hd _⟩
  rw [he, card_insert_of_notMem (show p ∉ divisorsIn P m from fun h => hm (mem_filter.mp h).2), Nat.add_comm]

/-- Multiplication by p parametrizes the full incidence fiber. The square
exclusion is required only for prime labels in P, not for all primes. -/
theorem prime_split (N P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsq : ∀ p ∈ P, ∀ n ∈ N, ¬ p ^ 2 ∣ n)
    (f a : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (hf : ∀ p ∈ P, ∀ m ∈ cofactors N p, f (p * m) = a p * b p m) :
    (∑ n ∈ N, f n) = (∑ n ∈ N with divisorsIn P n = ∅, f n) +
      ∑ p ∈ P, a p * ∑ m ∈ cofactors N p, b p m / (1 + ((divisorsIn P m).card : ℂ)) := by
  rw [split_sum N P (divisorsIn P) f (fun _ _ => filter_subset _ _)]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hj (m : ℕ) (hm : m ∈ cofactors N p) : p * m ∈ N := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
    exact (mem_filter.mp hn).1
  refine fiber_eq N (divisorsIn P) f p (cofactors N p) (fun m => p * m)
    (fun n => n / p) (fun m => (divisorsIn P m).card) (a p) (b p)
    (fun m hm => ⟨hj m hm, mem_filter.mpr ⟨hp, dvd_mul_right _ _⟩⟩)
    (fun n hn h => mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, (mem_filter.mp h).2⟩, rfl⟩)
    (fun m _ => Nat.mul_div_cancel_left m (hP p hp).pos)
    (fun _ _ h => Nat.mul_div_cancel' (mem_filter.mp h).2) ?_ (hf p hp)
  intro m hm
  apply count_mul P hP hp
  intro hd
  apply hsq p hp _ (hj m hm)
  rw [sq]
  exact mul_dvd_mul_left p hd

end PrimeSplit

/-! Column Gram identities for finite complex arrays. The two row spaces may differ. -/
namespace Gram
open Finset
open scoped ComplexConjugate

variable {J K X Y : Type*} [Fintype J] [Fintype K] [Fintype X] [Fintype Y]

/-- Column kernel, linear in its first column. -/
private def gram (A : J → X → ℂ) (x y : X) : ℂ :=
  ∑ j, A j x * conj (A j y)

private theorem polarized (A : J → X → ℂ) (f g : X → ℂ) :
    (∑ j, (∑ x, A j x * f x) * conj (∑ y, A j y * g y)) =
      ∑ x, ∑ y, gram A x y * (f x * conj (g y)) := by
  conv_rhs => rw [sum_comm]
  simp only [gram, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

private theorem energy_eq (A : J → X → ℂ) (f : X → ℂ) :
    (∑ j, ‖∑ x, A j x * f x‖ ^ 2) =
      ∑ x, ∑ y, (gram A x y * (f x * conj (f y))).re := by
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using congrArg Complex.re (polarized A f f)

end Gram

/-! Common-address transfer with a cyclic Fourier expansion of reciprocal degrees. -/
namespace DegreePhase
open Finset ZMod AddChar
open scoped ComplexConjugate

variable {α ι : Type*} [Mul α] [Fintype ι]

/-- The multiplicativity and expansion hypotheses are local to the summation set. -/
theorem transfer (s : Finset α) (a : α) (W b ψ : α → ℂ) (g : ι → ℂ) (h : ι → α → ℂ)
    (hb : ∀ m ∈ s, b m = ∑ i, g i * h i m)
    (hm : ∀ i, ∀ m ∈ s, h i (a * m) = h i a * h i m)
    (hu : ∀ i, ‖h i a‖ = 1) :
    (∑ m ∈ s, W (a * m) * b m * ψ m) =
      ∑ i, g i / h i a * ∑ m ∈ s, (W * h i) (a * m) * ψ m := by
  simp only [mul_sum, Pi.mul_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hmem => ?_
  rw [hb m hmem, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hn : h i a ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [hm i m hmem]
  field_simp

variable {N : ℕ} [NeZero N]

noncomputable def phase (k r : ZMod N) : ℂ := stdAddChar (-(k * r))

theorem phase_unit (k r : ZMod N) : ‖phase k r‖ = 1 := Circle.norm_coe _

theorem phase_add (k r t : ZMod N) : phase k (r + t) = phase k r * phase k t := by
  rw [phase, mul_add, neg_add, map_add_eq_mul]
  rfl

/-- Distinct cyclic phases are orthogonal for the counting measure. -/
theorem phase_gram (k l : ZMod N) :
    Gram.gram (fun r i => phase i r) k l = if k = l then (N : ℂ) else 0 := by
  unfold Gram.gram
  by_cases h : k = l
  · subst l
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_unit, ZMod.card]
  rw [ite_eq_right h]
  refine Eq.trans ?_ (sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm h))))
  change _ = ∑ r, stdAddChar ((l - k) * r)
  refine sum_congr rfl fun r _ => ?_
  have hc : conj (phase l r) = stdAddChar (l * r) := by
    unfold phase
    rw [stdAddChar_apply, ← Circle.coe_inv_eq_conj, map_neg_eq_inv, inv_inv]
    rfl
  change phase k r * conj (phase l r) = stdAddChar ((l - k) * r)
  rw [hc, phase, ← map_add_eq_mul, sub_mul, sub_eq_add_neg, add_comm]

noncomputable def profile (r : ZMod N) : ℂ := 1 / ((r.val : ℂ) + 1)
noncomputable def coeff (k : ZMod N) : ℂ := dft.symm profile k

/-- Exact energy of the reciprocal profile coefficients, using the Gram expansion
at this particular input. For arbitrary cyclic data see CyclicDftMaskKit. -/
theorem coeff_energy : (N : ℝ) * ∑ k : ZMod N, ‖coeff k‖ ^ 2 =
    ∑ r : ZMod N, ‖profile r‖ ^ 2 := by
  have hc : dft (coeff (N := N)) = profile := dft.apply_symm_apply _
  conv_rhs => rw [← hc]
  symm
  change (∑ r, ‖∑ i, phase i r * coeff i‖ ^ 2) = _
  rw [Gram.energy_eq (fun r i => phase i r) coeff, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [phase_gram, ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro j _ hj
    rw [phase_gram, ite_eq_right (Ne.symm hj), zero_mul, Complex.zero_re]

/-- Expand the reciprocal degree exactly below the modulus. -/
theorem expansion (n : ℕ) (hn : n < N) :
    1 / ((n : ℂ) + 1) = ∑ k : ZMod N, coeff k * phase k (n : ZMod N) := by
  have he := congrFun (dft.apply_symm_apply (profile (N := N))) (n : ZMod N)
  rw [dft_apply] at he
  simpa only [profile, val_natCast_of_lt hn, coeff, phase, smul_eq_mul, mul_comm] using he.symm

theorem reciprocal_sq (n : ℕ) :
    ∑ r ∈ range n, (1 / ((r : ℝ) + 1)) ^ 2 ≤ 2 - 2 / (n + 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 2 / (n + 1 : ℝ) - 2 / (n + 1 + 1 : ℝ) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

theorem profile_sq : ∑ r : ZMod N, ‖profile r‖ ^ 2 ≤ 2 := by
  have he : (∑ r : ZMod N, ‖profile r‖ ^ 2) =
      ∑ n ∈ range N, (1 / ((n : ℝ) + 1)) ^ 2 := by
    refine sum_bij (fun r _ => r.val) (fun r _ => mem_range.mpr r.val_lt)
      (fun _ _ _ _ he => val_injective N he) ?_ ?_
    · exact fun n hn => ⟨n, mem_univ _, val_natCast_of_lt (mem_range.mp hn)⟩
    · intro r _
      rw [profile, norm_div, norm_one, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [he]
  exact (reciprocal_sq N).trans (sub_le_self _ (by positivity))

theorem coeff_sq : ∑ k : ZMod N, ‖coeff k‖ ^ 2 ≤ 2 / (N : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos N) : 0 < (N : ℝ)), mul_comm, coeff_energy]
  exact profile_sq

/-- The squared coefficient mass is at most two for every positive modulus. -/
theorem coeff_l1_sq : (∑ k : ZMod N, ‖coeff k‖) ^ 2 ≤ 2 := by
  have h : (∑ k : ZMod N, ‖coeff k‖) ^ 2 ≤ (N : ℝ) * ∑ k : ZMod N, ‖coeff k‖ ^ 2 := by
    simpa [ZMod.card] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod N => (1 : ℝ))
      (fun k => ‖coeff k‖)
  refine h.trans ((mul_le_mul_of_nonneg_left coeff_sq (Nat.cast_nonneg _)).trans ?_)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Move a reciprocal degree onto product arguments by a finite cyclic expansion. -/
theorem degree_transfer (s : Finset α) (a : α) (W ψ : α → ℂ) (ω : α → ℕ)
    (hr : ∀ m ∈ s, ω m < N) (ha : ∀ m ∈ s, ω (a * m) = ω a + ω m) :
    (∑ m ∈ s, W (a * m) * (1 / ((ω m : ℂ) + 1)) * ψ m) =
      ∑ k : ZMod N, coeff k / phase k (ω a) *
        ∑ m ∈ s, (W (a * m) * phase k (ω (a * m))) * ψ m := by
  refine transfer s a W (fun m => 1 / ((ω m : ℂ) + 1)) ψ coeff
    (fun k m => phase k (ω m : ZMod N)) (fun m hm => expansion _ (hr m hm)) ?_
    (fun k => phase_unit k _)
  intro k m hm
  rw [ha m hm, Nat.cast_add, phase_add]

end DegreePhase

/-! Exact short-divisor fit for a convolution with a gap above one. -/
namespace RoughTail
open Finset

variable (g B : ℕ → ℂ) {N R a : ℕ}

noncomputable def conv (a : ℕ) : ℂ := ∑ d ∈ a.divisors, g d * B (a / d)

/-- Erasing the diagonal also handles inputs at or below the cutoff. -/
noncomputable def fit (N a : ℕ) : ℂ :=
  ∑ d ∈ a.divisors.erase a with d ≤ N, g d * B (a / d)

theorem fit_of_lt (h : N < a) :
    fit g B N a = ∑ d ∈ a.divisors with d ≤ N, g d * B (a / d) := by
  unfold fit
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun hd => ⟨⟨(hd.2.trans_lt h).ne, hd.1⟩, hd.2⟩⟩

variable (h1 : B 1 = 1) (gap : ∀ h, 1 < h → h ≤ R → B h = 0)

include gap in
theorem omitted_zero (ha : 0 < a) (hr : a ≤ N * R) {d : ℕ}
    (hd : d ∈ a.divisors.erase a) (hn : N < d) : B (a / d) = 0 := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp hd
  have hdiv := Nat.dvd_of_mem_divisors hmem
  have he : d * (a / d) = a := Nat.mul_div_cancel' hdiv
  have hp : 0 < d := Nat.zero_le N |>.trans_lt hn
  apply gap
  · apply Nat.lt_of_mul_lt_mul_left
    rw [he, mul_one]
    exact lt_of_le_of_ne (Nat.le_of_dvd ha hdiv) hne
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [he]
    exact hr.trans (Nat.mul_le_mul_right R hn.le)

include h1 gap in
/-- The convolution splits into the diagonal and the truncated proper-divisor sum. -/
theorem decompose (ha : 0 < a) (hr : a ≤ N * R) :
    conv g B a = g a + fit g B N a := by
  have hm := Nat.mem_divisors.mpr (show a ∣ a ∧ a ≠ 0 from ⟨dvd_refl _, ha.ne'⟩)
  unfold conv fit
  rw [← add_sum_erase _ _ hm, Nat.div_self ha, h1, mul_one, sum_filter]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  split
  · rfl
  · rename_i hn
    rw [omitted_zero B gap ha hr hd (lt_of_not_ge hn), mul_zero]

include h1 gap in
/-- For positive inputs up to the product cutoff the omitted part is exactly the diagonal. -/
theorem residual (ha : 0 < a) (hr : a ≤ N * R) :
    conv g B a - fit g B N a = g a := by
  rw [decompose g B h1 gap ha hr, add_sub_cancel_right]

variable {I : Type*} (s : Finset I) (A : I → ℕ) (w : I → ℂ)
    (ha : ∀ i ∈ s, 0 < A i) (hr : ∀ i ∈ s, A i ≤ N * R)

include h1 gap ha hr in
/-- Reindex the weighted expansion on the prescribed finite set. -/
theorem weighted_eq :
    (∑ i ∈ s, w i * conv g B (A i)) - (∑ i ∈ s, w i * fit g B N (A i)) =
      ∑ i ∈ s, w i * g (A i) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by rw [← mul_sub, residual g B h1 gap (ha i hi) (hr i hi)]

include h1 gap ha hr in
theorem weighted_mean_le (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖(∑ i ∈ s, w i * conv g B (A i)) - (∑ i ∈ s, w i * fit g B N (A i))‖ / s.card ≤
      (∑ i ∈ s, ‖g (A i)‖) / (s.card : ℝ) := by
  rw [weighted_eq g B h1 gap s A w ha hr]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

include h1 gap ha hr in
theorem mean_norm_le (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    (∑ i ∈ s, ‖w i * (conv g B (A i) - fit g B N (A i))‖) / (s.card : ℝ) ≤
      (∑ i ∈ s, ‖g (A i)‖) / (s.card : ℝ) := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
  rw [residual g B h1 gap (ha i hi) (hr i hi), norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

end RoughTail

/-! Blockwise factorization with a separate quadratic cost for the residual. -/
namespace FactorBudget
open Finset

variable {B J : Type*} [Fintype B] [Fintype J]
    (x y : B → J → ℂ) (u err : J → ℂ) (X Y : B → ℝ) (E : ℝ)
    (hu : ∀ j, u j = (∑ b, x b j * y b j) + err j)
    (hX : ∀ b, 0 ≤ X b) (hY : ∀ b, 0 ≤ Y b) (hE : 0 ≤ E)
    (hx : ∀ b, ∑ j, ‖x b j‖ ^ 2 ≤ X b ^ 2)
    (hy : ∀ b, ∑ j, ‖y b j‖ ^ 2 ≤ Y b ^ 2)
    (he : ∑ j, ‖err j‖ ^ 2 ≤ E ^ 2)
include hu hX hY hE hx hy he

/-- The explicit nonnegative ceiling covers the empty label type as well. -/
theorem weighted (w : J → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ j, 0 ≤ w j) (hcap : ∀ j, w j ≤ M) :
    (∑ j, w j * ‖u j‖) ≤ M * (∑ b, X b * Y b) + √(∑ j, w j ^ 2) * E := by
  have row (b : B) : (∑ j, ‖x b j‖ * ‖y b j‖) ≤ X b * Y b := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun j => ‖x b j‖)
      (fun j => ‖y b j‖)).trans ?_
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hX b, hx b⟩)
      (Real.sqrt_le_iff.mpr ⟨hY b, hy b⟩) (Real.sqrt_nonneg _) (hX b)
  have point (j : J) : w j * ‖u j‖ ≤
      M * (∑ b, ‖x b j‖ * ‖y b j‖) + w j * ‖err j‖ := by
    rw [hu]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have hn := norm_sum_le univ (fun b => x b j * y b j)
    simp only [norm_mul] at hn
    exact mul_le_mul (hcap j) hn (norm_nonneg _) hM
  refine (sum_le_sum fun j _ => point j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => row b) hM) ?_
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ w (fun j => ‖err j‖)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hE, he⟩) (Real.sqrt_nonneg _))

theorem weighted_nonempty [Nonempty J] (w : J → ℝ) {M : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hcap : ∀ j, w j ≤ M) :
    (∑ j, w j * ‖u j‖) ≤ M * (∑ b, X b * Y b) + √(∑ j, w j ^ 2) * E := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact weighted x y u err X Y E hu hX hY hE hx hy he w ((hw j).trans (hcap j)) hw hcap

/-- Sum the block bounds with the square-root cardinality cost for the residual. -/
theorem uniform :
    (∑ j, ‖u j‖) ≤ (∑ b, X b * Y b) + √(Fintype.card J : ℝ) * E := by
  simpa using weighted x y u err X Y E hu hX hY hE hx hy he
    (fun _ => 1) zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl)

end FactorBudget

end GoldbachCircleToolkit.CofactorPhase
