/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Recover mass after random subset updates from a reciprocal-product moment and marginal inclusion bounds.
Start with SubsetExchange.subset_exchange and PowerRecovery.recover_of_exp_le.
ExchangeKernel.variance and SplitSpectrum.eigenvalue supply separate operator identities.
-/

namespace GoldbachCircleToolkit.SubsetExchangeRecovery

/-! Conditional averaging for any finite nonnegative joint measure.
The reverse operator uses the transposed weights. Null rows require no choices. -/
namespace ExchangeKernel
open Finset
open scoped RealInnerProductSpace

variable {A G E : Type*} [Fintype A] [Fintype G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

noncomputable def marginal (w : A → G → ℝ) (a : A) : ℝ := ∑ g, w a g

noncomputable def R (w : A → G → ℝ) (b : G → E) (a : A) : E :=
  ∑ g, (w a g / marginal w a) • b g

variable {w : A → G → ℝ}

omit [Fintype A] in
theorem marginal_nonneg (hw : ∀ a g, 0 ≤ w a g) (a : A) : 0 ≤ marginal w a :=
  sum_nonneg fun g _ => hw a g

omit [Fintype A] in
theorem row_inner (hw : ∀ a g, 0 ≤ w a g) (b : G → E) (a : A) (v : E) :
    marginal w a * ⟪v, R w b a⟫ = ∑ g, w a g * ⟪v, b g⟫ := by
  unfold R
  rw [inner_sum, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [real_inner_smul_right, ← mul_assoc]
  by_cases hz : marginal w a = 0
  · have hle : w a g ≤ marginal w a :=
      single_le_sum (f := w a) (fun i _ => hw a i) (mem_univ g)
    rw [le_antisymm (hle.trans_eq hz) (hw a g), zero_div, mul_zero]
  rw [mul_div_cancel₀ _ hz]

/-- Transposing the joint weights gives the adjoint relative to the two marginals. -/
theorem adjoint (hw : ∀ a g, 0 ≤ w a g) (h : A → E) (b : G → E) :
    (∑ a, marginal w a * ⟪h a, R w b a⟫) =
      ∑ g, marginal (Function.swap w) g * ⟪R (Function.swap w) h g, b g⟫ := by
  simp_rw [row_inner hw b]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [real_inner_comm, row_inner (w := Function.swap w) (fun g a => hw a g)]
  exact sum_congr rfl fun a _ => congrArg (w a g * ·) (real_inner_comm _ _)

/-- Exact energy lost by averaging, including non-normalised measures. -/
theorem variance (hw : ∀ a g, 0 ≤ w a g) (b : G → E) :
    (∑ a, marginal w a * ‖R w b a‖ ^ 2) +
      (∑ a, ∑ g, w a g * ‖R w b a - b g‖ ^ 2) =
      ∑ g, marginal (Function.swap w) g * ‖b g‖ ^ 2 := by
  have hc : (∑ g, marginal (Function.swap w) g * ‖b g‖ ^ 2) =
      ∑ a, ∑ g, w a g * ‖b g‖ ^ 2 := by
    simp only [marginal, Function.swap, sum_mul]
    rw [sum_comm]
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he := row_inner hw b a (R w b a)
  rw [real_inner_self_eq_norm_sq] at he
  simp only [norm_sub_sq_real, mul_add, mul_sub, mul_left_comm (w a _) (2 : ℝ),
    sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [← he]
  unfold marginal
  ring

/-- Conditional averaging contracts the marginally weighted square norm. -/
theorem contraction (hw : ∀ a g, 0 ≤ w a g) (b : G → E) :
    (∑ a, marginal w a * ‖R w b a‖ ^ 2) ≤
      ∑ g, marginal (Function.swap w) g * ‖b g‖ ^ 2 := by
  rw [← variance hw b]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ =>
    sum_nonneg fun g _ => mul_nonneg (hw a g) (sq_nonneg _))

/-- A measured joint correlation gives a lower bound on the averaged energy
without dividing by the energy of the probe. -/
theorem correlation_sq (hw : ∀ a g, 0 ≤ w a g) (h : A → E) (b : G → E) :
    (∑ a, ∑ g, w a g * ⟪h a, b g⟫) ^ 2 ≤
      (∑ a, marginal w a * ‖h a‖ ^ 2) * ∑ a, marginal w a * ‖R w b a‖ ^ 2 := by
  simp_rw [← row_inner hw b]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun a _ => mul_nonneg (marginal_nonneg hw a) (sq_nonneg _))
    (fun a _ => mul_nonneg (marginal_nonneg hw a) (sq_nonneg _)) ?_
  intro a _
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (h a) (R w b a)) 2
  rw [sq_abs, mul_pow] at he
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg (marginal w a))).trans_eq (by ring)

end ExchangeKernel

/-! Binomial eigenfunctions for independent uniform degree splits. -/
namespace SplitSpectrum
open Finset

/-- Includes the zero terms below k and also the case k > n. -/
theorem hockey (n k : ℕ) :
    (∑ j ∈ range (n + 1), j.choose k) = (n + 1).choose (k + 1) := by
  induction n with
  | zero => rw [Nat.choose_succ_succ 0 k]; simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.add_comm, Nat.choose_succ_succ (n + 1) k]

theorem average (n k : ℕ) :
    1 / ((n : ℝ) + 1) * ∑ j ∈ range (n + 1), (j.choose k : ℝ) =
      (n.choose k : ℝ) / (k + 1 : ℝ) := by
  rw [← Nat.cast_sum, hockey, one_div, inv_mul_eq_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm (n.choose k : ℝ)]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

theorem average_fin (n k : ℕ) :
    1 / ((n : ℝ) + 1) * ∑ j : Fin (n + 1), (j.val.choose k : ℝ) =
      (n.choose k : ℝ) / (k + 1 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j.choose k : ℝ))]
  exact average n k

/-- The same average written directly over ordered decompositions a+b=n. -/
theorem split_average (n k : ℕ) :
    1 / ((n : ℝ) + 1) * ∑ ab ∈ antidiagonal n, (ab.1.choose k : ℝ) =
      (n.choose k : ℝ) / (k + 1 : ℝ) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (a.choose k : ℝ))]
  exact average n k

theorem split_average_right (n k : ℕ) :
    1 / ((n : ℝ) + 1) * ∑ ab ∈ antidiagonal n, (ab.2.choose k : ℝ) =
      (n.choose k : ℝ) / (k + 1 : ℝ) := by
  have he := Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun ab => (ab.1.choose k : ℝ))
  exact (congrArg (fun u : ℝ => 1 / ((n : ℝ) + 1) * u) he).trans (split_average n k)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The total mass is normalized by the size of the whole product space. -/
theorem tensor (n k : I → ℕ) :
    1 / (Fintype.card (∀ i, Fin (n i + 1)) : ℝ) *
      (∑ j : ∀ i, Fin (n i + 1), ∏ i, ((j i).val.choose (k i) : ℝ)) =
      ∏ i, ((n i).choose (k i) : ℝ) / (k i + 1 : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum
    (fun i (j : Fin (n i + 1)) => (j.val.choose (k i) : ℝ))]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_div, ← prod_inv_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by simpa only [one_div] using average_fin (n i) (k i)

/-- Explicit product eigenvalue, without dividing by possibly vanishing basis values. -/
theorem eigenvalue (n k : I → ℕ) :
    1 / (Fintype.card (∀ i, Fin (n i + 1)) : ℝ) *
      (∑ j : ∀ i, Fin (n i + 1), ∏ i, ((j i).val.choose (k i) : ℝ)) =
      (∏ i, 1 / (k i + 1 : ℝ)) * ∏ i, ((n i).choose (k i) : ℝ) := by
  rw [tensor, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [one_div, inv_mul_eq_div]

end SplitSpectrum

/-! Finite orthogonal expansions with squared gain equal to a reciprocal weight. -/
namespace ProductTower
open Finset
open scoped RealInnerProductSpace

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- No completeness or finiteness of the ambient spaces is needed. -/
theorem norm_sq (s : Finset I) (v : I → E) (c : I → ℝ)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 * ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum, sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← mul_assoc, sq (c i)]
  · intro j hj hji
    rw [real_inner_smul_left, real_inner_smul_right, hv i hi j hj hji.symm, mul_zero, mul_zero]

variable (s : Finset I) (v : I → E) (T : E →ₗ[ℝ] F) (τ c : I → ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪T (v i), T (v j)⟫ = 0)
    (hg : ∀ i ∈ s, ‖T (v i)‖ ^ 2 = 1 / τ i)
include ho hg

theorem image_sq :
    ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 = ∑ i ∈ s, c i ^ 2 / τ i := by
  rw [map_sum]
  simp only [map_smul]
  rw [norm_sq s (fun i => T (v i)) c ho]
  refine sum_congr rfl fun i hi => ?_
  rw [hg i hi, ← mul_div_assoc, mul_one]

/-- Any subcollection above the threshold is controlled by the full input energy. -/
theorem subset_sq_le (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) {R : ℝ} (hR : 0 < R)
    (t : Finset I) (ht : t ⊆ s) (hτ : ∀ i ∈ t, R ≤ τ i) :
    ‖T (∑ i ∈ t, c i • v i)‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 / R := by
  rw [image_sq t v T τ c (fun i hi j hj => ho i (ht hi) j (ht hj))
    (fun i hi => hg i (ht hi)), norm_sq s v c hv, sum_div]
  have hsub : (∑ i ∈ t, c i ^ 2 / R) ≤ ∑ i ∈ s, c i ^ 2 / R :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => div_nonneg (sq_nonneg _) hR.le
  refine (sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg (c i)) hR (hτ i hi)).trans
    (hsub.trans_eq (sum_congr rfl fun i hi => ?_))
  rw [hn i hi, one_pow, mul_one]

theorem tail_sq_le (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) {R : ℝ} (hR : 0 < R) :
    ‖T (∑ i ∈ s with R < τ i, c i • v i)‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 / R :=
  subset_sq_le s v T τ c ho hg hv hn hR _ (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2.le)

end ProductTower

/-! Weighted logarithmic exchange and total coordinate losses for product multiplicities. -/
namespace LogExchange
open Finset

variable {I J : Type*} (s : Finset I) (e τ : I → ℝ) {B : ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) (hτ : ∀ i ∈ s, 1 ≤ τ i)
    (hD : 0 < ∑ i ∈ s, e i) (hB : ∑ i ∈ s, τ i * e i ≤ B)

include he hτ hD hB in
theorem log_budget :
    ∑ i ∈ s, e i * Real.log (τ i) ≤
      (∑ i ∈ s, e i) * Real.log (B / ∑ i ∈ s, e i) := by
  let D := ∑ i ∈ s, e i
  have hDB : D ≤ B :=
    (sum_le_sum fun i hi => le_mul_of_one_le_left (he i hi) (hτ i hi)).trans hB
  let M := B / D
  have hp : 0 < M := div_pos (hD.trans_le hDB) hD
  have hlin : ∑ i ∈ s, (e i * Real.log (τ i) - e i * Real.log M) ≤
      ∑ i ∈ s, (τ i * e i * M⁻¹ - e i) := by
    refine sum_le_sum fun i hi => ?_
    have ht := zero_lt_one.trans_le (hτ i hi)
    have h := Real.log_le_sub_one_of_pos (div_pos ht hp)
    rw [Real.log_div ht.ne' hp.ne', div_eq_mul_inv] at h
    rw [← mul_sub, mul_comm (τ i), mul_assoc]
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left h (he i hi)
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← sum_mul] at hlin
  have hc : B * M⁻¹ = D := by
    rw [← div_eq_mul_inv, div_eq_iff hp.ne', mul_comm]
    exact (div_mul_cancel₀ B hD.ne').symm
  have hr := (mul_le_mul_of_nonneg_right hB (inv_pos.mpr hp).le).trans_eq hc
  exact sub_nonpos.mp (hlin.trans (sub_nonpos.mpr hr))

variable (K : Finset J) (x : I → J → ℝ)

include he hτ hD hB in
theorem coordinate_loss (hx : ∀ i ∈ s, ∀ k ∈ K, 0 < x i k)
    (hprod : ∀ i ∈ s, τ i = ∏ k ∈ K, (x i k)⁻¹) :
    ∑ k ∈ K, ∑ i ∈ s, e i * (1 - x i k) ≤
      (∑ i ∈ s, e i) * Real.log (B / ∑ i ∈ s, e i) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i hi => ?_) (log_budget s e τ he hτ hD hB)
  rw [← mul_sum, hprod i hi, Real.log_prod (fun k hk => (inv_pos.mpr (hx i hi k hk)).ne')]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (he i hi)
  rw [Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos (hx i hi k hk)]

include he hD in
/-- The sum of all coordinate losses costs only a logarithm of the average reciprocal product. -/
theorem product_loss (hx : ∀ i ∈ s, ∀ k ∈ K, 0 < x i k ∧ x i k ≤ 1)
    (hb : ∑ i ∈ s, (∏ k ∈ K, (x i k)⁻¹) * e i ≤ B) :
    ∑ k ∈ K, ∑ i ∈ s, e i * (1 - x i k) ≤
      (∑ i ∈ s, e i) * Real.log (B / ∑ i ∈ s, e i) := by
  refine coordinate_loss s e (fun i => ∏ k ∈ K, (x i k)⁻¹) he ?_ hD hb K x
    (fun i hi k hk => (hx i hi k hk).1) (fun _ _ => rfl)
  intro i hi
  exact one_le_prod₀ fun k hk => (one_le_inv₀ (hx i hi k hk).1).mpr (hx i hi k hk).2

end LogExchange

/-! Finite lower bounds for a lazy product of exchange factors. -/
namespace LazyExchange
open Finset

theorem product_lower {K : Type*} (T : Finset K) (x : K → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : ∀ k ∈ T, 0 ≤ x k) (hx' : ∀ k ∈ T, x k ≤ 1) :
    1 - t * (∑ k ∈ T, (1 - x k)) ≤ ∏ k ∈ T, (1 - t + t * x k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    have h₀ := hx k (mem_insert_self k T)
    have h₁ := hx' k (mem_insert_self k T)
    have h₂ : 0 ≤ 1 - t + t * x k := add_nonneg (sub_nonneg.mpr ht') (mul_nonneg ht h₀)
    have h₃ : 0 ≤ ∑ j ∈ T, (1 - x j) :=
      sum_nonneg fun j hj => sub_nonneg.mpr (hx' j (mem_insert_of_mem hj))
    have hp := ih (fun j hj => hx j (mem_insert_of_mem hj))
      (fun j hj => hx' j (mem_insert_of_mem hj))
    rw [sum_insert hk, prod_insert hk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp h₂)
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h₁)) h₃]

/-- Average a pointwise product lower bound over nonnegative spectral masses. -/
theorem weighted {I K : Type*} (S : Finset I) (T : Finset K) (e : I → ℝ)
    (x : I → K → ℝ) (t : ℝ) (he : ∀ i ∈ S, 0 ≤ e i)
    (hx : ∀ i ∈ S, ∀ k ∈ T, 0 ≤ x i k) (hx' : ∀ i ∈ S, ∀ k ∈ T, x i k ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ i ∈ S, e i) - t * (∑ k ∈ T, ∑ i ∈ S, e i * (1 - x i k)) ≤
      ∑ i ∈ S, e i * ∏ k ∈ T, (1 - t + t * x i k) := by
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_left (product_lower T (x i) t ht ht' (hx i hi) (hx' i hi))
    (he i hi)
  rw [mul_sub, mul_one, mul_left_comm (e i), mul_sum (s := T) (a := e i)] at h
  exact h

private theorem two_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [sq_nonneg (‖u‖ - ‖v‖)]

/-- Perturbing both endpoints costs only the two squared approximation errors. -/
theorem noisy {E : Type*} [SeminormedAddCommGroup E] (h h' g g' : E) :
    ‖h - h'‖ ^ 2 ≤ 2 * ‖g - g'‖ ^ 2 + 4 * ‖h - g‖ ^ 2 + 4 * ‖h' - g'‖ ^ 2 := by
  have h₁ := two_sq (g - g') ((h - g) + (g' - h'))
  have h₂ := two_sq (h - g) (g' - h')
  rw [show g - g' + (h - g + (g' - h')) = h - h' by abel] at h₁
  rw [norm_sub_rev g' h'] at h₂
  linarith only [h₁, h₂]

end LazyExchange

/-! Product lower bounds from marginal inclusion probabilities.
There is no independence assumption on the random subset. -/
namespace SubsetExchange
open Finset

variable {A K : Type*}

theorem weighted_exp (t : Finset A) (w y : A → ℝ)
    (hw : ∀ a ∈ t, 0 ≤ w a) (hw1 : ∑ a ∈ t, w a = 1) :
    Real.exp (∑ a ∈ t, w a * y a) ≤ ∑ a ∈ t, w a * Real.exp (y a) := by
  let m := ∑ a ∈ t, w a * y a
  have hc : (∑ a ∈ t, w a * (y a - m + 1)) = 1 := by
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, hw1, one_mul, m, sub_self, zero_add]
  calc
    _ = ∑ a ∈ t, w a * (y a - m + 1) * Real.exp m := by
      rw [← sum_mul, hc, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw a ha)
      refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y a - m))
        (Real.exp_pos m).le).trans_eq ?_
      rw [← Real.exp_add, sub_add_cancel]

variable [DecidableEq K]

theorem log_average (s : Finset K) (t : Finset A) (S : A → Finset K)
    (w : A → ℝ) (x : K → ℝ) {θ : ℝ} (hS : ∀ a ∈ t, S a ⊆ s)
    (hx : ∀ k ∈ s, 0 < x k ∧ x k ≤ 1)
    (hm : ∀ k ∈ s, ∑ a ∈ t with k ∈ S a, w a ≤ θ) :
    θ * (∑ k ∈ s, Real.log (x k)) ≤
      ∑ a ∈ t, w a * Real.log (∏ k ∈ S a, x k) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ s, (∑ a ∈ t with k ∈ S a, w a) * Real.log (x k) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonpos_right (hm k hk)
        (Real.log_nonpos (hx k hk).1.le (hx k hk).2)
    _ = _ := by
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [Real.log_prod (fun k hk => (hx k (hS a ha hk)).1.ne'), mul_sum, ← sum_filter]
      have hset : s.filter (fun k => k ∈ S a) = S a := by
        ext k
        exact mem_filter.trans (and_iff_right_of_imp (fun hk => hS a ha hk))
      rw [hset]

/-- A marginal inclusion cap controls the average product even for dependent subsets. -/
theorem subset_exchange (s : Finset K) (t : Finset A) (S : A → Finset K)
    (w : A → ℝ) (x : K → ℝ) {θ : ℝ} (hS : ∀ a ∈ t, S a ⊆ s)
    (hw : ∀ a ∈ t, 0 ≤ w a) (hw1 : ∑ a ∈ t, w a = 1)
    (hx : ∀ k ∈ s, 0 < x k ∧ x k ≤ 1)
    (hm : ∀ k ∈ s, ∑ a ∈ t with k ∈ S a, w a ≤ θ) :
    Real.exp (θ * ∑ k ∈ s, Real.log (x k)) ≤ ∑ a ∈ t, w a * ∏ k ∈ S a, x k := by
  refine (Real.exp_le_exp.mpr (log_average s t S w x hS hx hm)).trans ?_
  refine (weighted_exp t w (fun a => Real.log (∏ k ∈ S a, x k)) hw hw1).trans_eq ?_
  refine sum_congr rfl fun a ha => ?_
  rw [Real.exp_log (prod_pos fun k hk => (hx k (hS a ha hk)).1)]

end SubsetExchange

/-! Recover weighted mass after reciprocal-power damping from a first moment bound. -/
namespace PowerRecovery
open Finset

/-- The tangent at one is a lower bound for every nonnegative damping exponent. -/
theorem tangent {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    1 + (1 - z) * t ≤ z ^ (-t) := by
  rw [Real.rpow_def_of_pos hz]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hz) ht]

variable {I : Type*} (s : Finset I) (e τ : I → ℝ) {D B t : ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) (hτ : ∀ i ∈ s, 0 < τ i)
    (hm : ∑ i ∈ s, e i = D) (hD : 0 < D) (hB : ∑ i ∈ s, e i * τ i ≤ B)
include he hτ hm hD hB

theorem budget_pos : 0 < B := by
  have hp : ∃ i ∈ s, 0 < e i := by
    by_contra! hn
    exact hD.not_ge (hm.symm.le.trans (sum_nonpos hn))
  obtain ⟨i, hi, hi'⟩ := hp
  exact (sum_pos' (fun j hj => mul_nonneg (he j hj) (hτ j hj).le)
    ⟨i, hi, mul_pos hi' (hτ i hi)⟩).trans_le hB

/-- Recover reciprocal-power mass from a first moment without an upper cutoff. -/
theorem recover (ht : 0 ≤ t) :
    D * (B / D) ^ (-t) ≤ ∑ i ∈ s, e i * (τ i) ^ (-t) := by
  let b := B / D
  have hb : 0 < b := div_pos (budget_pos s e τ he hτ hm hD hB) hD
  have hratio : (∑ i ∈ s, e i * τ i) / b ≤ D := by
    rw [div_le_iff₀ hb, show D * b = B from mul_div_cancel₀ _ hD.ne']
    exact hB
  have hsum : D ≤ ∑ i ∈ s, e i * (1 + (1 - τ i / b) * t) := by
    simp only [mul_add, mul_one, ← mul_assoc, mul_sub, ← mul_div_assoc,
      sum_add_distrib, ← sum_mul, sum_sub_distrib, ← sum_div, hm]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hratio) ht)
  have h := hsum.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (tangent (div_pos (hτ i hi) hb) ht) (he i hi))
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hb (-t))).mp
  refine h.trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Real.div_rpow (hτ i hi).le hb.le, mul_div_assoc]

/-- Transfer the power bound to a measured response above its exponential model. -/
theorem recover_of_exp_le (c : I → ℝ) (ht : 0 ≤ t)
    (hc : ∀ i ∈ s, Real.exp (-t * Real.log (τ i)) ≤ c i) :
    D * (B / D) ^ (-t) ≤ ∑ i ∈ s, e i * c i := by
  refine (recover s e τ he hτ hm hD hB ht).trans (sum_le_sum fun i hi => ?_)
  apply mul_le_mul_of_nonneg_left _ (he i hi)
  rw [Real.rpow_def_of_pos (hτ i hi), mul_comm]
  exact hc i hi

end PowerRecovery

/-! Exponential degree cost of the subset expansion, charged to the reciprocal product. -/
namespace DegreeCost
open Finset
variable {K J : Type*} [DecidableEq K]

theorem expansion (b : Finset K) (x : K → ℝ) :
    (∑ I ∈ b.powerset, 2 ^ I.card * (∏ k ∈ I, (1 - x k)) * ∏ k ∈ b \ I, x k) =
      ∏ k ∈ b, (2 - x k) := by
  have h (k : K) : 2 * (1 - x k) + x k = 2 - x k := by ring
  simpa only [h, prod_mul_distrib, prod_const] using
    (Finset.prod_add (fun k => 2 * (1 - x k)) x b).symm

omit [DecidableEq K] in
theorem product_le (b : Finset K) (x : K → ℝ)
    (hx : ∀ k ∈ b, 0 < x k) (hx1 : ∀ k ∈ b, x k ≤ 1) :
    (∏ k ∈ b, (2 - x k)) ≤ ∏ k ∈ b, (x k)⁻¹ := by
  refine prod_le_prod₀ (fun k hk => by linarith [hx1 k hk]) fun k hk => ?_
  rw [← one_div, le_div_iff₀ (hx k hk)]
  nlinarith only [sq_nonneg (1 - x k)]

theorem degree_le (b : Finset K) (x : K → ℝ)
    (hx : ∀ k ∈ b, 0 < x k) (hx1 : ∀ k ∈ b, x k ≤ 1) :
    (∑ I ∈ b.powerset, 2 ^ I.card * (∏ k ∈ I, (1 - x k)) * ∏ k ∈ b \ I, x k) ≤
      ∏ k ∈ b, (x k)⁻¹ := by
  rw [expansion]
  exact product_le b x hx hx1

/-- Charge the exponential moment of the degree to the weighted inverse product. -/
theorem weighted (s : Finset J) (e : J → ℝ) (b : J → Finset K) (x : J → K → ℝ)
    (he : ∀ j ∈ s, 0 ≤ e j) (hx : ∀ j ∈ s, ∀ k ∈ b j, 0 < x j k)
    (hx1 : ∀ j ∈ s, ∀ k ∈ b j, x j k ≤ 1) :
    (∑ j ∈ s, e j * ∑ I ∈ (b j).powerset,
      2 ^ I.card * (∏ k ∈ I, (1 - x j k)) * ∏ k ∈ b j \ I, x j k) ≤
      ∑ j ∈ s, e j * ∏ k ∈ b j, (x j k)⁻¹ :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (degree_le (b j) (x j) (hx j hj) (hx1 j hj)) (he j hj)

end DegreeCost

/-! Exponential degree tails for arbitrary nonnegative finite masses. -/
namespace DegreeTail
open Finset

variable {I : Type*} {s : Finset I} {w : I → ℝ} {d : I → ℕ} {B C E err : ℝ}

/-- The tail includes the threshold itself. No normalisation is needed. -/
theorem tail (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hB : ∑ i ∈ s, (2 : ℝ) ^ d i * w i ≤ B) :
    (∑ i ∈ s with k ≤ d i, w i) ≤ B / 2 ^ k := by
  rw [le_div_iff₀ (pow_pos zero_lt_two k), mul_comm, mul_sum]
  calc
    _ ≤ ∑ i ∈ s with k ≤ d i, (2 : ℝ) ^ d i * w i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨his, hki⟩ := mem_filter.mp hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hki) (hw i his)
    _ ≤ ∑ i ∈ s, (2 : ℝ) ^ d i * w i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
        mul_nonneg (pow_nonneg zero_le_two _) (hw i hi)
    _ ≤ B := hB

/-- Only the product of the two prefactors needs to be nonnegative. -/
theorem error_sq (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hB : ∑ i ∈ s, (2 : ℝ) ^ d i * w i ≤ B) (hCE : 0 ≤ C * E)
    (herr : err ^ 2 ≤ C * E * ∑ i ∈ s with k ≤ d i, w i) :
    err ^ 2 ≤ C * E * B / 2 ^ k := by
  rw [mul_div_assoc]
  exact herr.trans (mul_le_mul_of_nonneg_left (tail k hw hB) hCE)

end DegreeTail

end GoldbachCircleToolkit.SubsetExchangeRecovery
