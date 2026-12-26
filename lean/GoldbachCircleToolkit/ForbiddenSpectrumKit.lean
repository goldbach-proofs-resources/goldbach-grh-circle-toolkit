/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert a signed phase sum on the support into a reciprocal block-size contribution plus exact squared deviations. Obtain a variance lower bound from forbidden outcomes. -/
namespace GoldbachCircleToolkit.ForbiddenSpectrum

/-! Exact one-step energy gain and its telescoping budget along a finite chain. -/
namespace ConditionalGain
open Finset
open scoped RealInnerProductSpace

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positivity of the weights is unnecessary for the identity. -/
theorem decomposition (s : Finset I) (p : I → ℝ) (Y : I → H) (μ : H)
    (hp : ∑ i ∈ s, p i = 1) (hm : μ = ∑ i ∈ s, p i • Y i) :
    (∑ i ∈ s, p i * ‖Y i‖ ^ 2) =
      ‖μ‖ ^ 2 + ∑ i ∈ s, p i * ‖Y i - μ‖ ^ 2 := by
  have term (i : I) : p i * ‖Y i - μ‖ ^ 2 =
      p i * ‖Y i‖ ^ 2 - 2 * ⟪p i • Y i, μ⟫ + p i * ‖μ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp,
    one_mul, ← sum_inner, ← hm, real_inner_self_eq_norm_sq]
  ring

/-- Sum the exact increments of a finite refinement chain. -/
theorem chain_identity (E gain : ℕ → ℝ) (N : ℕ)
    (step : ∀ j < N, E (j + 1) = E j + gain j) :
    ∑ j ∈ range N, gain j = E N - E 0 := by
  refine Eq.trans ?_ (sum_range_sub E N)
  refine sum_congr rfl fun j hj => ?_
  rw [step j (mem_range.mp hj), add_sub_cancel_left]

end ConditionalGain

/-! The variance of a constant-energy family and the gain from exposing one factor. -/
namespace RevealGain
open Finset
open scoped RealInnerProductSpace

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem variance (s : Finset I) (p : I → ℝ) (X : I → H) (μ : H) {B : ℝ}
    (hp : ∑ i ∈ s, p i = 1) (hm : μ = ∑ i ∈ s, p i • X i)
    (hb : ∀ i ∈ s, ‖X i‖ ^ 2 = B) :
    (∑ i ∈ s, p i * ‖X i - μ‖ ^ 2) = B - ‖μ‖ ^ 2 := by
  have term (i : I) (hi : i ∈ s) : p i * ‖X i - μ‖ ^ 2 =
      p i * B - 2 * ⟪p i • X i, μ⟫ + p i * ‖μ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, hb i hi]
    ring
  rw [sum_congr rfl term]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp,
    one_mul, ← sum_inner, ← hm, real_inner_self_eq_norm_sq]
  ring

/-- The gain formula uses no division, so a zero factor is allowed. -/
theorem reveal [DecidableEq I] (s S : Finset I) (a : I → ℝ) {j : I}
    (hj : j ∈ s) (hnew : j ∉ S) :
    (∏ k ∈ s \ (S ∪ {j}), a k) - (∏ k ∈ s \ S, a k) =
      (1 - a j) * ∏ k ∈ s \ (S ∪ {j}), a k := by
  have hs : s \ (S ∪ {j}) = (s \ S).erase j := by
    ext k
    simp only [mem_sdiff, mem_union, mem_singleton, mem_erase, not_or]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [hs, ← mul_prod_erase (s \ S) a (mem_sdiff.mpr ⟨hj, hnew⟩), sub_mul, one_mul]

end RevealGain

/-! Energy gained by replacing a mean with two conditional means. -/
namespace SplitGain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y μ b : H} {p q : ℝ}

theorem gain (hpq : p + q = 1) (hμ : μ = p • x + q • y) :
    p * ‖x‖ ^ 2 + q * ‖y‖ ^ 2 - ‖μ‖ ^ 2 = p * q * ‖x - y‖ ^ 2 := by
  have hq : q = 1 - p := eq_sub_of_add_eq' hpq
  rw [hμ, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]
  ring

private theorem offset (hpq : p + q = 1) (hμ : μ = p • x + q • y) :
    x - μ = q • (x - y) := by
  have hp : p = 1 - q := eq_sub_of_add_eq hpq
  rw [hμ, hp, sub_smul, one_smul, ← sub_sub, sub_sub_cancel, smul_sub]

/-- Compute the centered energy of two conditional means without dividing by their weights. -/
theorem centered_gain (hpq : p + q = 1) (hμ : μ = p • x + q • y) :
    p * ‖x - μ‖ ^ 2 + q * ‖y - μ‖ ^ 2 = p * q * ‖x - y‖ ^ 2 := by
  have hy := offset (p := q) (q := p) (x := y) (y := x) (by rwa [add_comm])
    (μ := μ) (hμ.trans (add_comm _ _))
  rw [offset hpq hμ, hy, norm_smul, norm_smul, norm_sub_rev y x,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  rw [show q = 1 - p from eq_sub_of_add_eq' hpq]
  ring

/-- Express the squared weighted bias through the gain of a binary split. -/
theorem bias (hpq : p + q = 1) (hμ : μ = p • x + q • y) (hb : b = p • (x - μ)) :
    p * q * (p * ‖x‖ ^ 2 + q * ‖y‖ ^ 2 - ‖μ‖ ^ 2) = ‖b‖ ^ 2 := by
  rw [gain hpq hμ, hb, offset hpq hμ, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end SplitGain

/-! Conditional variance forced by vanishing on forbidden outcomes. -/
namespace ForbiddenGain
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (s A : Finset I) (w : I → ℝ) (x : I → E) (μ : E)
  (hA : A ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
  (hz : ∀ i ∈ s, i ∉ A → x i = 0) (hm : μ = ∑ i ∈ s, w i • x i)

include hA hw hz hm

theorem mean_sq :
    ‖μ‖ ^ 2 ≤ (∑ i ∈ A, w i) * ∑ i ∈ s, w i * ‖x i‖ ^ 2 := by
  have hμ : μ = ∑ i ∈ A, w i • x i := by
    rw [hm]
    exact (sum_subset hA (fun i hi hi' => by rw [hz i hi hi', smul_zero])).symm
  have hn (i : I) (hi : i ∈ s) := mul_nonneg (hw i hi) (sq_nonneg ‖x i‖)
  have ha (i : I) (hi : i ∈ A) := hw i (hA hi)
  rw [hμ]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => hn i hi)) (sum_nonneg ha))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul A ha (fun i hi => hn i (hA hi)) ?_
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
  exact le_of_eq (by ring)

variable (h1 : ∑ i ∈ s, w i = 1)
include h1

/-- The product form includes the case of zero allowed mass. -/
theorem gain :
    (1 - ∑ i ∈ A, w i) * ‖μ‖ ^ 2 ≤
      (∑ i ∈ A, w i) * ∑ i ∈ s, w i * ‖x i - μ‖ ^ 2 := by
  have term (i : I) : w i * ‖x i - μ‖ ^ 2 =
      w i * ‖x i‖ ^ 2 - 2 * ⟪w i • x i, μ⟫ + w i * ‖μ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  have hd : (∑ i ∈ s, w i * ‖x i - μ‖ ^ 2) =
      (∑ i ∈ s, w i * ‖x i‖ ^ 2) - ‖μ‖ ^ 2 := by
    simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1,
      one_mul, ← sum_inner, ← hm, real_inner_self_eq_norm_sq]
    ring
  rw [hd]
  linarith only [mean_sq s A w x μ hA hw hz hm]

/-- A positive allowed mass gives a variance lower bound with the forbidden-to-allowed ratio. -/
theorem gain_ratio (hp : 0 < ∑ i ∈ A, w i) :
    (1 - ∑ i ∈ A, w i) / (∑ i ∈ A, w i) * ‖μ‖ ^ 2 ≤
      ∑ i ∈ s, w i * ‖x i - μ‖ ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ (∑ i ∈ A, w i)]
  exact gain s A w x μ hA hw hz hm h1

end ForbiddenGain

/-! Local deletion of a constant term and the sign on a product of local alphabets. -/
namespace LocalProduct
open Finset

variable {P : Type*} [Fintype P] [DecidableEq P] {A : P → Type*} [∀ p, Fintype (A p)]

theorem product_sign (κ : ∀ p, A p → ℂ) (hs : ∀ p, ∑ a, κ p a = -1) :
    (∑ a : ∀ p, A p, ∏ p, κ p (a p)) = (↑((-1 : ℝ) ^ Fintype.card P) : ℂ) := by
  rw [← Fintype.prod_sum κ]
  simp [hs]

private theorem erase_constant {I : Type*} [DecidableEq I] (s : Finset I) (κ : I → ℂ)
    {i : I} (hi : i ∈ s) (hs : ∑ a ∈ s, κ a = 0) (hc : κ i = 1) :
    ∑ a ∈ s.erase i, κ a = -1 := by
  have h := sum_erase_add _ κ hi
  rw [hc, hs] at h
  exact eq_neg_of_add_eq_zero_left h

theorem geometric (q : ℂ) (n : ℕ) (hn : 0 < n) (hq : q ^ n = 1) (hne : q ≠ 1) :
    ∑ j ∈ (range n).erase 0, q ^ j = -1 := by
  refine erase_constant (range n) (fun j => q ^ j) (mem_range.mpr hn) ?_ (pow_zero _)
  exact (mul_eq_zero.mp ((geom_sum_mul q n).trans (sub_eq_zero.mpr hq))).resolve_right
    (sub_ne_zero.mpr hne)

/-- Delete the constant entry of each zero-sum alphabet and multiply the resulting signs. -/
theorem product_deleted [∀ p, DecidableEq (A p)] (κ : ∀ p, A p → ℂ) (i : ∀ p, A p)
    (hs : ∀ p, ∑ a, κ p a = 0) (hc : ∀ p, κ p (i p) = 1) :
    (∑ a : ∀ p, {u : A p // u ≠ i p}, ∏ p, κ p (a p)) =
      (↑((-1 : ℝ) ^ Fintype.card P) : ℂ) := by
  apply product_sign (A := fun p => {u : A p // u ≠ i p}) (fun p u => κ p u)
  intro p
  rw [← Finset.sum_subtype (univ.erase (i p)) (by simp) (κ p)]
  exact erase_constant univ (κ p) (mem_univ _) (hs p) (hc p)

end LocalProduct

/-! Transfer a constant phase sum on the support, then remove an outer unit phase. -/
namespace RamanujanTransfer
open Finset

variable {A I X : Type*} [Fintype A] [Fintype I]

private theorem pointwise (Z : I → X → ℂ) (phase : A → I → X → ℂ) (s : ℝ) (x : X)
    (hs : ∀ i, Z i x ≠ 0 → ∑ a, phase a i x = (s : ℂ)) :
    (∑ a, ∑ i, Z i x * phase a i x) = s • (∑ i, Z i x) := by
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  by_cases hi : Z i x = 0
  · simp [hi]
  · rw [hs i hi, mul_comm, Complex.real_smul]

/-- Transfer a phase sum identity imposed only where the input is nonzero. -/
theorem transfer (Z : I → X → ℂ) (phase : A → I → X → ℂ) (s : ℝ)
    (hs : ∀ i x, Z i x ≠ 0 → ∑ a, phase a i x = (s : ℂ)) :
    (∑ a, fun x => ∑ i, Z i x * phase a i x) = s • (fun x => ∑ i, Z i x) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact pointwise Z phase s x (fun i => hs i x)

omit [Fintype A] in
private theorem remove_unit (Z : I → X → ℂ) (phase : A → I → X → ℂ)
    (χ : A → I → ℂ) (ψ : A → X → ℂ) (a : A) (x : X)
    (hphase : ∀ i, phase a i x = χ a i * ψ a x) (hψ : ‖ψ a x‖ = 1) :
    ‖∑ i, Z i x * phase a i x‖ = ‖∑ i, Z i x * χ a i‖ := by
  simp only [hphase, ← mul_assoc, ← sum_mul, norm_mul, hψ, mul_one]

end RamanujanTransfer

/-! Exact primitive energy with the full squared deviation from the signed mean. -/
namespace PrimitiveGain
open Finset
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset I) (u : I → E) (v : E) {s : ℝ}
    (hS : S.Nonempty) (hs : s ^ 2 = 1) (hu : (∑ a ∈ S, u a) = s • v)

include hS hu in
private theorem scaled :
    (∑ a ∈ S, ‖u a‖ ^ 2) = s ^ 2 * ‖v‖ ^ 2 / (S.card : ℝ) +
      ∑ a ∈ S, ‖u a - (s / (S.card : ℝ)) • v‖ ^ 2 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_inner, hu, sum_const, nsmul_eq_mul, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp
  ring

include hS hs hu

/-- Preserve the entire squared deviation from the signed mean. -/
theorem identity :
    (∑ a ∈ S, ‖u a‖ ^ 2) = ‖v‖ ^ 2 / (S.card : ℝ) +
      ∑ a ∈ S, ‖u a - (s / (S.card : ℝ)) • v‖ ^ 2 := by
  simpa only [hs, one_mul] using scaled S u v hS hu

theorem lower :
    ‖v‖ ^ 2 / (S.card : ℝ) ≤ ∑ a ∈ S, ‖u a‖ ^ 2 := by
  rw [identity S u v hS hs hu]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end PrimitiveGain

/-! Energy of the primitive twists, including the phase-corrected variance. -/
namespace PrimitiveBridge
open Finset
variable {A I X : Type*} [Fintype A] [Nonempty A] [Fintype I]
    (Z : I → X → ℂ) (χ : A → I → ℂ) (ψ : A → X → ℂ) (s : ℝ)
    (hs : s ^ 2 = 1)
    (hc : ∀ i x, Z i x ≠ 0 → ∑ a, χ a i * ψ a x = (s : ℂ))
    (hp : ∀ a x, ‖ψ a x‖ = 1)

include hs hc hp

/-- Extract the common contribution at one coordinate after multiplying by unit phases. -/
theorem pointwise (x : X) :
    (∑ a, ‖∑ i, Z i x * χ a i‖ ^ 2) =
      ‖∑ i, Z i x‖ ^ 2 / (Fintype.card A : ℝ) +
      ∑ a, ‖(∑ i, Z i x * χ a i) * ψ a x -
        (s / (Fintype.card A : ℝ)) • (∑ i, Z i x)‖ ^ 2 := by
  let phase := fun a i x => χ a i * ψ a x
  have hu := RamanujanTransfer.pointwise Z phase s x (fun i => hc i x)
  have hg := PrimitiveGain.identity univ (fun a => ∑ i, Z i x * phase a i x)
    (∑ i, Z i x) univ_nonempty hs hu
  refine Eq.trans (b := ∑ a, ‖∑ i, Z i x * phase a i x‖ ^ 2) ?_ ?_
  · exact sum_congr rfl fun a _ => congrArg (· ^ 2)
      (RamanujanTransfer.remove_unit Z phase χ ψ a x (fun _ => rfl) (hp a x)).symm
  · simpa only [phase, ← mul_assoc, ← sum_mul, card_univ] using hg

variable [Fintype X]

/-- Sum the phase-corrected identity over all coordinates of a common input. -/
theorem identity :
    (∑ a, ∑ x, ‖∑ i, Z i x * χ a i‖ ^ 2) =
      (∑ x, ‖∑ i, Z i x‖ ^ 2) / (Fintype.card A : ℝ) +
      ∑ x, ∑ a, ‖(∑ i, Z i x * χ a i) * ψ a x -
        (s / (Fintype.card A : ℝ)) • (∑ i, Z i x)‖ ^ 2 := by
  rw [sum_comm, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    rw [← div_eq_mul_inv]
    exact pointwise Z χ ψ s hs hc hp x

theorem lower :
    (∑ x, ‖∑ i, Z i x‖ ^ 2) / (Fintype.card A : ℝ) ≤
      ∑ a, ∑ x, ‖∑ i, Z i x * χ a i‖ ^ 2 := by
  rw [identity Z χ ψ s hs hc hp]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end PrimitiveBridge

/-! Summing a common sieve contribution and transferring it to centered readings. -/
namespace SieveBudget
open Finset

variable {I : Type*} {s : Finset I} {φ g e a b : I → ℝ} {Q B L ε : ℝ}

theorem common (s : Finset I) (φ : I → ℝ) (Q : ℝ) :
    (∑ d ∈ s, Q / φ d) = (∑ d ∈ s, 1 / φ d) * Q := by
  rw [sum_mul]
  exact sum_congr rfl fun d _ => by rw [mul_comm, ← mul_div_assoc, mul_one]

/-- Aggregate the reciprocal weights and keep the complete sum of remainders. -/
theorem budget (hg : ∀ d ∈ s, g d = Q / φ d + e d) (hB : ∑ d ∈ s, g d ≤ B) :
    (∑ d ∈ s, 1 / φ d) * Q + (∑ d ∈ s, e d) ≤ B := by
  rw [← common, ← sum_add_distrib, ← sum_congr rfl hg]
  exact hB

theorem bound (hQ : 0 ≤ Q) (hg : ∀ d ∈ s, g d = Q / φ d + e d)
    (he : ∀ d ∈ s, 0 ≤ e d) (hB : ∑ d ∈ s, g d ≤ B)
    (hL : 0 < L) (hl : L ≤ ∑ d ∈ s, 1 / φ d) : Q ≤ B / L := by
  rw [le_div_iff₀ hL, mul_comm]
  exact (mul_le_mul_of_nonneg_right hl hQ).trans
    ((le_add_of_nonneg_right (sum_nonneg he)).trans (budget hg hB))

/-- Bound the surviving energy after a relative error in each block. -/
theorem centered (hQ : 0 ≤ Q) (hφ : ∀ d ∈ s, 0 < φ d) (hε : ε ≤ 1)
    (ha : ∀ d ∈ s, √(Q / φ d) ≤ a d + b d)
    (hb : ∀ d ∈ s, b d ≤ ε * √(Q / φ d)) :
    (1 - ε) ^ 2 * (∑ d ∈ s, 1 / φ d) * Q ≤ ∑ d ∈ s, a d ^ 2 := by
  rw [mul_assoc, ← common, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h : (1 - ε) * √(Q / φ d) ≤ a d := by
    linarith only [ha d hd, hb d hd]
  have hsq := pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr hε) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow, Real.sq_sqrt (div_nonneg hQ (hφ d hd).le)] at hsq

end SieveBudget

/-! Folding two inputs and restricting a Parseval transform to a gate. -/
namespace TwoFold
open Finset

variable {X B : Type*}

/-- Folding can at most double the sum of the separate squared norms. -/
theorem fold_sq (s : Finset X) (u v : X → ℂ) :
    (∑ x ∈ s, ‖u x + v x‖ ^ 2) ≤
      2 * ((∑ x ∈ s, ‖u x‖ ^ 2) + ∑ x ∈ s, ‖v x‖ ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖u x‖ - ‖v x‖)]

/-- Parseval is only required for the folded input. No positivity of the
threshold is needed as long as the estimate is kept in product form. -/
theorem gate (s : Finset X) (freq G : Finset B) (u v : X → ℂ)
    (T : B → X → ℂ) (c : B → ℂ) {α : ℝ} (hG : G ⊆ freq)
    (hP : (∑ b ∈ freq, ‖∑ x ∈ s, T b x * (u x + v x)‖ ^ 2) =
      ∑ x ∈ s, ‖u x + v x‖ ^ 2)
    (hc : ∀ b ∈ G, α * ‖c b‖ ^ 2 ≤ ‖∑ x ∈ s, T b x * (u x + v x)‖ ^ 2) :
    α * (∑ b ∈ G, ‖c b‖ ^ 2) ≤
      2 * ((∑ x ∈ s, ‖u x‖ ^ 2) + ∑ x ∈ s, ‖v x‖ ^ 2) := by
  rw [mul_sum]
  refine (sum_le_sum hc).trans ?_
  refine le_trans ?_ (hP.trans_le (fold_sq s u v))
  exact sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => sq_nonneg _

end TwoFold

/-! An average of pairwise collision tests incurs no factor for the number of pairs. -/
namespace CollisionPrice
open Finset

variable {Ω P D : Type*} (T : Finset Ω) (I : Finset P) (S : Finset D)
    (w A L : Ω → ℝ) (b q : D → ℝ) (F : P → D → Ω → ℝ) {C : ℝ}
    (hI : I.Nonempty) (hw : ∀ ω ∈ T, 0 ≤ w ω) (hA : ∀ ω ∈ T, 0 ≤ A ω)
    (hb : ∀ d ∈ S, 0 ≤ b d)
    (hL : ∀ ω ∈ T, L ω ≤ (∑ i ∈ I, ∑ d ∈ S, b d * F i d ω) / (I.card : ℝ))
    (hF : ∀ i ∈ I, ∀ d ∈ S, ∑ ω ∈ T, w ω * A ω * F i d ω ≤ C * q d)

include hI hw hA hb hL hF

/-- Average the collision tests under the common weighted moment bound. -/
theorem average :
    (∑ ω ∈ T, w ω * A ω * L ω) ≤ C * ∑ d ∈ S, b d * q d := by
  have hn : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ ∑ ω ∈ T, w ω * A ω * ∑ i ∈ I, ∑ d ∈ S, b d * F i d ω := by
      rw [sum_mul]
      refine sum_le_sum fun ω hω => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp (hL ω hω))
        (mul_nonneg (hw ω hω) (hA ω hω))
    _ ≤ ∑ _i ∈ I, C * ∑ d ∈ S, b d * q d := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      calc
        _ = b d * (∑ ω ∈ T, w ω * A ω * F i d ω) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ ≤ b d * (C * q d) := mul_le_mul_of_nonneg_left (hF i hi d hd) (hb d hd)
        _ = _ := mul_left_comm _ _ _
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Bound a weighted response by an average over collision tests without a factor for their count. -/
theorem gate (g : Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ ω ∈ T, g ω ≤ K * L ω * A ω) :
    (∑ ω ∈ T, w ω * g ω) ≤ K * (C * ∑ d ∈ S, b d * q d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (average T I S w A L b q F hI hw hA hb hL hF) hK)
  rw [mul_sum]
  exact sum_le_sum fun ω hω =>
    (mul_le_mul_of_nonneg_left (hg ω hω) (hw ω hω)).trans_eq (by ring)

end CollisionPrice

end GoldbachCircleToolkit.ForbiddenSpectrum
