/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turn support intersections into Gram bounds, including periodic support grids and one-sided Fourier estimates. -/

namespace GoldbachCircleToolkit.CyclicSupportEnergy

/-! Column Gram identities for finite complex arrays. The two row spaces may differ. -/
namespace ColumnGram
open Finset
open scoped ComplexConjugate

variable {J K X Y : Type*} [Fintype J] [Fintype K] [Fintype X] [Fintype Y]

/-- Column kernel, linear in its first column. -/
def gram (A : J → X → ℂ) (x y : X) : ℂ :=
  ∑ j, A j x * conj (A j y)

theorem polarized (A : J → X → ℂ) (f g : X → ℂ) :
    (∑ j, (∑ x, A j x * f x) * conj (∑ y, A j y * g y)) =
      ∑ x, ∑ y, gram A x y * (f x * conj (g y)) := by
  conv_rhs => rw [sum_comm]
  simp only [gram, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

theorem energy_eq (A : J → X → ℂ) (f : X → ℂ) :
    (∑ j, ‖∑ x, A j x * f x‖ ^ 2) =
      ∑ x, ∑ y, (gram A x y * (f x * conj (f y))).re := by
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using congrArg Complex.re (polarized A f f)

/-- Signed energy difference, retaining every phase. -/
theorem energy_sub (A : J → X → ℂ) (B : K → X → ℂ) (f : X → ℂ) :
    (∑ j, ‖∑ x, A j x * f x‖ ^ 2) - (∑ k, ‖∑ x, B k x * f x‖ ^ 2) =
      ∑ x, ∑ y, ((gram A x y - gram B x y) * (f x * conj (f y))).re := by
  rw [energy_eq, energy_eq]
  simp only [sub_mul, Complex.sub_re, sum_sub_distrib]

theorem energy_eq_of_gram_eq (A : J → X → ℂ) (B : K → X → ℂ) (f : X → ℂ)
    (h : ∀ x y, gram A x y = gram B x y) :
    (∑ j, ‖∑ x, A j x * f x‖ ^ 2) = ∑ k, ‖∑ x, B k x * f x‖ ^ 2 := by
  rw [energy_eq, energy_eq]
  simp only [h]

/-- Reindex the columns and their phases by the same bijection. -/
theorem energy_eq_reindex (A : J → X → ℂ) (B : K → Y → ℂ) (f : X → ℂ)
    (e : Y ≃ X) (h : ∀ x y, gram A (e x) (e y) = gram B x y) :
    (∑ j, ‖∑ x, A j x * f x‖ ^ 2) = ∑ k, ‖∑ y, B k y * f (e y)‖ ^ 2 := by
  refine Eq.trans ?_ (energy_eq_of_gram_eq (fun j y => A j (e y)) B (f ∘ e) h)
  exact sum_congr rfl fun j _ => by
    rw [← Equiv.sum_comp e (fun x => A j x * f x)]
    rfl

end ColumnGram

/-! A weighted Schur bound for the column Gram matrix of a finite array. -/
namespace WeightedGram
open Finset
open scoped ComplexConjugate
open ColumnGram
variable {J I : Type*} [Fintype J] [Fintype I]

omit [Fintype I] in
theorem gram_norm_symm (A : J → I → ℂ) (i k : I) :
    ‖gram A k i‖ = ‖gram A i k‖ := by
  have h : gram A k i = conj (gram A i k) := by
    simp only [gram, map_sum, map_mul, starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, Complex.norm_conj]

omit [Fintype I] in
theorem gram_norm_diag (A : J → I → ℂ) (i : I) :
    ‖gram A i i‖ = ∑ j, ‖A j i‖ ^ 2 := by
  simp only [gram, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

/-- A positive vector that bounds absolute Gram rows controls synthesis energy. -/
theorem energy_le (A : J → I → ℂ) (x : I → ℂ) (z : I → ℝ) (K : ℝ)
    (hz : ∀ i, 0 < z i)
    (h : ∀ i, (∑ k, ‖gram A i k‖ * z k) ≤ K * z i) :
    (∑ j, ‖∑ i, A j i * x i‖ ^ 2) ≤ K * ∑ i, ‖x i‖ ^ 2 := by
  let y (i : I) := ‖x i‖ / z i
  have hy (i : I) : y i * z i = ‖x i‖ := div_mul_cancel₀ _ (hz i).ne'
  let B (i k : I) := ‖gram A i k‖ * z k * (z i * y i ^ 2)
  have pair (i k : I) :
      2 * (gram A i k * (x i * conj (x k))).re ≤ B i k + B k i := by
    refine le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two) ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, ← hy i, ← hy k]
    unfold B
    rw [gram_norm_symm A i k]
    have hb := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (gram A i k))
      (hz i).le) (hz k).le) (sq_nonneg (y i - y k))
    linarith only [hb]
  have row (i : I) : (∑ k, B i k) ≤ K * ‖x i‖ ^ 2 := by
    unfold B
    rw [← sum_mul, ← hy i]
    refine (mul_le_mul_of_nonneg_right (h i) (mul_nonneg (hz i).le (sq_nonneg _))).trans_eq ?_
    ring
  rw [energy_eq]
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => pair i k
  simp only [← mul_sum, sum_add_distrib] at ht
  rw [sum_comm (f := fun i k => B k i)] at ht
  have hr := sum_le_sum (s := univ) fun i _ => row i
  rw [← mul_sum] at hr
  linarith only [ht, hr]

theorem energy_le_offdiag [DecidableEq I] (A : J → I → ℂ) (x : I → ℂ) (z : I → ℝ)
    (D R : ℝ) (hz : ∀ i, 0 < z i)
    (hd : ∀ i, ‖gram A i i‖ ≤ D)
    (hr : ∀ i, (∑ k ∈ univ.erase i, ‖gram A i k‖ * z k) ≤ R * z i) :
    (∑ j, ‖∑ i, A j i * x i‖ ^ 2) ≤ (D + R) * ∑ i, ‖x i‖ ^ 2 := by
  apply energy_le A x z _ hz
  intro i
  rw [← add_sum_erase _ _ (mem_univ i), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hd i) (hz i).le) (hr i)

end WeightedGram

/-! Finite synthesis and analysis bounds from column support overlaps. -/
namespace SupportBound
open Finset ColumnGram
open scoped ComplexConjugate

variable {T B : Type*} [Fintype T] [Fintype B]

/-- Transposition preserves the squared operator bound. We use the conjugate
of the output as a test vector so that the transpose carries no conjugation. -/
theorem transpose (F : T → B → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x : B → ℂ, (∑ t, ‖∑ b, F t b * x b‖ ^ 2) ≤ K * ∑ b, ‖x b‖ ^ 2)
    (y : T → ℂ) :
    (∑ b, ‖∑ t, F t b * y t‖ ^ 2) ≤ K * ∑ t, ‖y t‖ ^ 2 := by
  let v (b : B) := ∑ t, F t b * y t
  let w (t : T) := ∑ b, F t b * conj (v b)
  let E := ∑ b, ‖v b‖ ^ 2
  change E ≤ _
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  rcases hE.eq_or_lt with he | he
  · exact he.symm.le.trans (mul_nonneg hK (sum_nonneg fun _ _ => sq_nonneg _))
  have hp : (E : ℂ) = ∑ t, w t * y t := by
    calc
      _ = ∑ b, v b * conj (v b) := by
        simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, E]
      _ = _ := by
        unfold w
        simp only [sum_mul]
        rw [sum_comm (s := (univ : Finset T))]
        refine sum_congr rfl fun b _ => ?_
        change (∑ t, F t b * y t) * conj (v b) = _
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have hpair : E ≤ ∑ t, ‖w t‖ * ‖y t‖ := by
    have hn := norm_sum_le univ (fun t => w t * y t)
    rw [← hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE] at hn
    simpa only [norm_mul] using hn
  have hw : (∑ t, ‖w t‖ ^ 2) ≤ K * E := by
    simpa only [Complex.norm_conj] using h (fun b => conj (v b))
  apply le_of_mul_le_mul_left _ he
  calc
    E * E = E ^ 2 := (sq _).symm
    _ ≤ (∑ t, ‖w t‖ * ‖y t‖) ^ 2 := pow_le_pow_left₀ hE hpair _
    _ ≤ _ := (sum_mul_sq_le_sq_mul_sq univ (fun t => ‖w t‖) (fun t => ‖y t‖)).trans
      ((mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
        (by ac_rfl))

variable [DecidableEq T] (F : T → B → ℂ) (S : B → Finset T) (L : B → ℝ)
    (hL : ∀ b, 0 ≤ L b) (hs : ∀ b t, t ∉ S b → F t b = 0)
    (hf : ∀ b, ∀ t ∈ S b, ‖F t b‖ ≤ L b)

include hL hs hf

omit [Fintype B] in
theorem gram_le (b c : B) :
    ‖gram F b c‖ ≤ ((S b ∩ S c).card : ℝ) * L b * L c := by
  have hsub : (∑ t ∈ S b ∩ S c, F t b * conj (F t c)) = gram F b c := by
    refine sum_subset (subset_univ _) fun t _ ht => ?_
    by_cases hb : t ∈ S b
    · have hc : t ∉ S c := fun h => ht (mem_inter.mpr ⟨hb,h⟩)
      simp [hs c t hc]
    · simp [hs b t hb]
  rw [← hsub]
  calc
    _ ≤ ∑ t ∈ S b ∩ S c, ‖F t b * conj (F t c)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ S b ∩ S c, L b * L c := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hb,hc⟩ := mem_inter.mp ht
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hf b t hb) (hf c t hc) (norm_nonneg _) (hL b)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

variable (z : B → ℝ) (K : ℝ) (hz : ∀ b, 0 < z b)
    (hr : ∀ b, (∑ c, ((S b ∩ S c).card : ℝ) * L b * L c * z c) ≤ K * z b)
include hz hr

/-- Apply the overlap estimate to an arbitrary vector of coefficients. -/
theorem synthesis (x : B → ℂ) :
    (∑ t, ‖∑ b, F t b * x b‖ ^ 2) ≤ K * ∑ b, ‖x b‖ ^ 2 := by
  refine WeightedGram.energy_le F x z K hz fun b => le_trans ?_ (hr b)
  exact sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_right (gram_le F S L hL hs hf b c) (hz c).le

/-- Transfer the weighted support-overlap estimate to the transposed array. -/
theorem analysis (hK : 0 ≤ K) (y : T → ℂ) :
    (∑ b, ‖∑ t, F t b * y t‖ ^ 2) ≤ K * ∑ t, ‖y t‖ ^ 2 :=
  transpose F K hK (synthesis F S L hL hs hf z K hz hr) y

end SupportBound

/-! Frequency grids in a common cyclic group of positive order R. -/
namespace FrequencyGrid
open Finset

def grid (R : ℕ) [NeZero R] (d : ℕ) : Finset (ZMod R) :=
  univ.filter fun x => d • x = 0

variable {R : ℕ} [NeZero R] {d e : ℕ}

theorem mem_grid (x : ZMod R) (d : ℕ) : x ∈ grid R d ↔ d • x = 0 := by
  simp [grid]

theorem mem_iff_dvd (x : ZMod R) (d : ℕ) : x ∈ grid R d ↔ R ∣ d * x.val := by
  rw [mem_grid, nsmul_eq_mul, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem inter_grid (R : ℕ) [NeZero R] (d e : ℕ) :
    grid R d ∩ grid R e = grid R (Nat.gcd d e) := by
  ext x
  rw [mem_inter, mem_iff_dvd, mem_iff_dvd, mem_iff_dvd, ← Nat.dvd_gcd_iff, Nat.gcd_mul_right]

/-- The d residues are represented by 0, R/d, ..., (d-1)R/d. -/
theorem card_grid (hd : d ∣ R) : (grid R d).card = d := by
  have hR := NeZero.pos R
  have hdpos := Nat.pos_of_dvd_of_pos hd hR
  obtain ⟨q, heq⟩ := hd
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (heq.symm ▸ dvd_mul_left q d : q ∣ R) hR
  have hlt (k : ℕ) : q * k < R ↔ k < d := by
    rw [heq, Nat.mul_comm d q, Nat.mul_lt_mul_left hq]
  have hmem (x : ZMod R) : x ∈ grid R d ↔ q ∣ x.val := by
    rw [mem_iff_dvd]
    exact (show R ∣ d * x.val ↔ q ∣ x.val by
      conv_lhs => lhs; rw [heq]
      exact Nat.mul_dvd_mul_iff_left hdpos)
  suffices (range d).card = (grid R d).card by simpa using this.symm
  refine card_bij (fun k _ => ((q * k : ℕ) : ZMod R)) ?_ ?_ ?_
  · intro k hk
    rw [hmem, ZMod.val_natCast_of_lt ((hlt k).mpr (mem_range.mp hk))]
    exact dvd_mul_right q k
  · intro k hk j hj he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt ((hlt k).mpr (mem_range.mp hk)),
      ZMod.val_natCast_of_lt ((hlt j).mpr (mem_range.mp hj))] at h
    exact Nat.mul_left_cancel hq h
  · intro x hx
    obtain ⟨k, hk⟩ := (hmem x).mp hx
    refine ⟨k, mem_range.mpr ((hlt k).mp (hk ▸ x.val_lt)), ?_⟩
    rw [← hk, ZMod.natCast_zmod_val]

/-- For periods which need not divide the ambient order. -/
theorem card_grid_gcd (R : ℕ) [NeZero R] (d : ℕ) :
    (grid R d).card = Nat.gcd d R := by
  have hall : grid R R = univ := by
    ext x
    rw [mem_iff_dvd, iff_true_intro (mem_univ x)]
    exact iff_of_true (dvd_mul_right R x.val) trivial
  have h := inter_grid R d R
  rw [hall, inter_univ] at h
  rw [h, card_grid (Nat.gcd_dvd_right d R)]

/-- Compute intersection size without assuming the periods divide the ambient order. -/
theorem card_inter_gcd (R : ℕ) [NeZero R] (d e : ℕ) :
    (grid R d ∩ grid R e).card = Nat.gcd (Nat.gcd d e) R := by
  rw [inter_grid, card_grid_gcd]

/-- The first divisibility hypothesis alone suffices. -/
theorem card_inter_of_dvd (hd : d ∣ R) (e : ℕ) :
    (grid R d ∩ grid R e).card = Nat.gcd d e := by
  rw [inter_grid, card_grid (dvd_trans (Nat.gcd_dvd_left d e) hd)]

theorem card_inter (hd : d ∣ R) (_he : e ∣ R) :
    (grid R d ∩ grid R e).card = Nat.gcd d e :=
  card_inter_of_dvd hd e

end FrequencyGrid

/-! Positive Fourier majorants for weighted samples on a finite period. -/
namespace PeriodicEnvelope
open Finset
open scoped ComplexConjugate

variable {I H X : Type*}

/-- The sample weights may even be signed. The factor A bounds every coefficient. -/
theorem weighted_le [Fintype H] (p : Finset I) (u : I → ℝ) (t : I → X)
    (f : X → ℝ) (c : H → ℂ) (e : H → X → ℂ) {A : ℝ}
    (hf : ∀ x, f x = (∑ h, c h * e h x).re) (hc : ∀ h, ‖c h‖ ≤ A) :
    (∑ i ∈ p, u i * f (t i)) ≤ A * ∑ h, ‖∑ i ∈ p, (u i : ℂ) * e h (t i)‖ := by
  calc
    _ = ∑ i ∈ p, ∑ h, (c h * ((u i : ℂ) * e h (t i))).re := by
      refine sum_congr rfl fun i _ => ?_
      rw [hf, Complex.re_sum, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_left_comm]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun h _ => ?_
      rw [← Complex.re_sum, ← mul_sum]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc h) (norm_nonneg _)

/-- A normalized transform with any kernel of modulus at most one. -/
theorem kernel_le [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (g : X → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (n : ℕ) :
    ‖(n : ℂ)⁻¹ * ∑ x, g x * (f x : ℂ)‖ ≤ (∑ x, f x) / n := by
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf x)]
  exact mul_le_of_le_one_left (hf x) (hg x)

theorem coefficient_le [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (c : H → ℂ) (e : H → X → ℂ) (he : ∀ h x, ‖e h x‖ ≤ 1) (n : ℕ)
    (hc : ∀ h, c h = (1 / (n : ℂ)) * ∑ x, (f x : ℂ) * conj (e h x)) (h : H) :
    ‖c h‖ ≤ (∑ x, f x) / n := by
  rw [hc, one_div]
  simp_rw [mul_comm (f _ : ℂ)]
  exact kernel_le f hf (fun x => conj (e h x)) (fun x => by simpa using he h x) n

variable {d : ℕ} [NeZero d]

/-- The forward DFT uses a negative sign, and normalization is by d. -/
theorem zmod_coeff_le (f : ZMod d → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ZMod d) :
    ‖(d : ℂ)⁻¹ * ZMod.dft (fun x => (f x : ℂ)) h‖ ≤ (∑ x, f x) / d := by
  rw [ZMod.dft_apply]
  exact kernel_le f hf (fun x => ZMod.stdAddChar (-(x * h)))
    (fun x => by simp [ZMod.stdAddChar_apply]) d

/-- Unconditional finite cyclic estimate, with arbitrary repetitions of the labels. -/
theorem zmod_weighted_le (p : Finset I) (u : I → ℝ) (t : I → ZMod d)
    (f : ZMod d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ p, u i * f (t i)) ≤ ((∑ x, f x) / d) *
      ∑ h : ZMod d, ‖∑ i ∈ p, (u i : ℂ) * ZMod.stdAddChar (h * t i)‖ := by
  refine weighted_le p u t f _ (fun h x => ZMod.stdAddChar (h * x)) ?_ (zmod_coeff_le f hf)
  intro x
  have hinv := congrFun (ZMod.dft.symm_apply_apply (fun y => (f y : ℂ))) x
  rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum] at hinv
  rw [← Complex.ofReal_re (f x), ← hinv]
  apply congrArg Complex.re
  refine sum_congr rfl fun h _ => ?_
  rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _), mul_assoc]

end PeriodicEnvelope

/-! Discrete summation by parts for weighted powers and complete periods. -/
namespace CycleSum
open Finset

/-- Variation of the first n weights extended by zero on both sides. -/
noncomputable def variation (a : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ‖a 0‖ + ‖a n‖ + ∑ k ∈ range n, ‖a (k + 1) - a k‖

/-- The two boundary terms cancel for the empty sum. -/
theorem difference (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (1 - z) * (∑ k ∈ range n, a k * z ^ k) =
      a 0 - a (n - 1) * z ^ n +
        ∑ k ∈ range (n - 1), (a (k + 1) - a k) * z ^ (k + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, sub_mul, one_mul]
    have hs : z * (∑ k ∈ range (n + 1), a k * z ^ k) =
        (∑ k ∈ range n, a k * z ^ (k + 1)) + a n * z ^ (n + 1) := by
      rw [← sum_range_succ (fun k => a k * z ^ (k + 1)), mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hs, sum_range_succ' (fun k => a k * z ^ k), pow_zero, mul_one]
    simp only [sub_mul, sum_sub_distrib]
    ring

theorem norm_difference_le (a : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(1 - z) * (∑ k ∈ range n, a k * z ^ k)‖ ≤ variation a n := by
  cases n with
  | zero => simp [variation]
  | succ n =>
    rw [difference, Nat.succ_sub_one, variation]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sub_le _ _).trans (by simp [norm_pow, hz])
    · exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])

theorem norm_sum_le_div (a : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    {η : ℝ} (hη : 0 < η) (hsep : η ≤ ‖1 - z‖) (n : ℕ) :
    ‖∑ k ∈ range n, a k * z ^ k‖ ≤ variation a n / η := by
  have h := norm_difference_le a hz n
  rw [norm_mul] at h
  rw [le_div_iff₀ hη, mul_comm]
  exact (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)).trans h

/-- Only the unweighted sum is guaranteed to vanish on a complete period. -/
theorem cycle_zero {z : ℂ} {d : ℕ} (hd : z ^ d = 1) (hz : z ≠ 1) :
    (∑ k ∈ range d, z ^ k) = 0 := by
  have h := difference (fun _ => 1) z d
  simp [hd] at h
  exact h.resolve_left (sub_ne_zero.mpr hz.symm)

end CycleSum

/-! Weighted Schur estimates obtained from residue-class mass bounds. -/
namespace Residue
open Finset

variable {E T : Type*} [Fintype T] [DecidableEq T]

/-- Each label has mass at most N. The majorant need only be summable over labels. -/
theorem fibre_le (s : Finset E) (c : E → T) (w g : E → ℝ) (F : T → ℝ)
    (N A D : ℝ) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hF : ∀ t, 0 ≤ F t)
    (hm : ∀ t, (∑ e ∈ s with c e = t, w e) ≤ N)
    (hd : (∑ t, F t) ≤ D) (hg : ∀ e ∈ s, g e ≤ A * F (c e)) :
    (∑ e ∈ s, w e * g e) ≤ N * A * D := by
  have hc : ∀ e ∈ s, c e ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (mul_nonneg hN hA))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm t) (mul_nonneg hA (hF t)))
  rw [sum_mul]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hes, heq⟩ := mem_filter.mp he
  exact mul_le_mul_of_nonneg_left (heq ▸ hg e hes) (hw e hes)

variable {J B I : Type*} [Fintype J] [Fintype B] [Fintype I]

/-- Per-window label masses may vary. Only their sum is used. -/
theorem windows_le (c : J → B → T) (r g : J → B → ℝ) (F : J → T → ℝ)
    (m : J → ℝ) (M A D : ℝ) (hm : ∀ j, 0 ≤ m j) (hM : (∑ j, m j) ≤ M)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hr : ∀ j b, 0 ≤ r j b) (hF : ∀ j t, 0 ≤ F j t)
    (hw : ∀ j t, (∑ b with c j b = t, r j b) ≤ m j)
    (hd : ∀ j, (∑ t, F j t) ≤ D) (hg : ∀ j b, g j b ≤ A * F j (c j b)) :
    (∑ j, ∑ b, r j b * g j b) ≤ M * A * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hA) hD)
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun j _ => fibre_le univ (c j) (r j) (g j) (F j) (m j) A D
    (hm j) hA (fun b _ => hr j b) (hF j) (hw j) (hd j) (fun b _ => hg j b)

theorem row_sq (a x : I → ℂ) :
    ‖∑ i, a i * x i‖ ^ 2 ≤ (∑ i, ‖a i‖) * ∑ i, ‖a i‖ * ‖x i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => norm_nonneg _)
    (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
  intro i _
  rw [norm_mul, mul_pow, sq ‖a i‖, mul_assoc]

theorem energy_le (K : J → B → I → ℂ) (x : I → ℂ) (r : J → B → ℝ)
    (L C : ℝ) (hL : 0 ≤ L) (hr : ∀ j b, 0 ≤ r j b)
    (hrow : ∀ j b, (∑ i, ‖K j b i‖) ≤ L)
    (hcol : ∀ i, (∑ j, ∑ b, r j b * ‖K j b i‖) ≤ C) :
    (∑ j, ∑ b, r j b * ‖∑ i, K j b i * x i‖ ^ 2) ≤ L * C * ∑ i, ‖x i‖ ^ 2 := by
  calc
    _ ≤ ∑ j, ∑ b, ∑ i, L * ((r j b * ‖K j b i‖) * ‖x i‖ ^ 2) := by
      refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
      simp only [mul_assoc, ← mul_sum]
      rw [mul_left_comm L (r j b)]
      exact mul_le_mul_of_nonneg_left ((row_sq (K j b) x).trans
        (mul_le_mul_of_nonneg_right (hrow j b) (sum_nonneg fun _ _ =>
          mul_nonneg (norm_nonneg _) (sq_nonneg _)))) (hr j b)
    _ = ∑ i, L * ((∑ j, ∑ b, r j b * ‖K j b i‖) * ‖x i‖ ^ 2) := by
      simp only [sum_mul, mul_sum]
      conv_lhs =>
        arg 2
        ext j
        rw [sum_comm]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcol i) (sq_nonneg _)) hL

/-- One denominator. Row and column labels need not agree, and may take values
in different finite spaces. The window allowances may depend on the input. -/
theorem energy_of_residues {U : Type*} [Fintype U] [DecidableEq U]
    (K : J → B → I → ℂ) (x : I → ℂ) (r : J → B → ℝ)
    (c : J → B → I → T) (d : I → J → B → U)
    (F : J → B → T → ℝ) (G : I → J → U → ℝ) (m : I → J → ℝ)
    (N H β A D : ℝ) (hN : 0 ≤ N) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hr : ∀ j b, 0 ≤ r j b)
    (hF : ∀ j b t, 0 ≤ F j b t) (hG : ∀ i j u, 0 ≤ G i j u)
    (hFd : ∀ j b, (∑ t, F j b t) ≤ D) (hGd : ∀ i j, (∑ u, G i j u) ≤ D)
    (hcount : ∀ j b t, ((univ.filter fun i => c j b i = t).card : ℝ) ≤ N)
    (hm : ∀ i j, 0 ≤ m i j) (hM : ∀ i, (∑ j, m i j) ≤ H * β)
    (hw : ∀ i j u, (∑ b with d i j b = u, r j b) ≤ m i j)
    (hrow : ∀ j b i, ‖K j b i‖ ≤ A * F j b (c j b i))
    (hcol : ∀ i j b, ‖K j b i‖ ≤ A * G i j (d i j b)) :
    (∑ j, ∑ b, r j b * ‖∑ i, K j b i * x i‖ ^ 2) ≤
      (N * A * D) * (H * β * A * D) * ∑ i, ‖x i‖ ^ 2 := by
  refine energy_le K x r _ _ (mul_nonneg (mul_nonneg hN hA) hD) hr ?_ ?_
  · intro j b
    simpa only [one_mul] using fibre_le univ (c j b) (fun _ => 1) (fun i => ‖K j b i‖)
      (F j b) N A D hN hA (fun _ _ => zero_le_one) (hF j b)
      (fun t => by simpa using hcount j b t) (hFd j b) (fun i _ => hrow j b i)
  · intro i
    exact windows_le (d i) r (fun j b => ‖K j b i‖) (G i) (m i) (H * β) A D
      (hm i) (hM i) hA hD hr (hG i) (hw i) (hGd i) (hcol i)

end Residue

/-! Grouping rational frequencies by their reduced denominator. -/
namespace Denominator
open Finset

variable {B D T : Type*}

theorem block_sq (s : Finset T) (X : T → ℝ) (n : ℝ) (hn : (s.card : ℝ) ≤ n) :
    (∑ t ∈ s, X t) ^ 2 ≤ n * ∑ t ∈ s, X t ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _))
  simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun _ => (1 : ℝ)) (g := fun t => X t ^ 2) (r := X)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)

variable [Fintype B] [Fintype D] [DecidableEq D]

theorem sum_by_denominator (divs : B → Finset D) (r : B → ℝ) (Z : D → ℝ) :
    (∑ b, r b * ∑ d ∈ divs b, Z d) =
      ∑ d, (∑ b with d ∈ divs b, r b) * Z d := by
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm (f := fun d b => if d ∈ divs b then r b * Z d else 0)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, ← sum_filter]
  simp

/-- Each frequency is charged once per block containing it. When each frequency
has a unique reduced denominator, the blocks are disjoint. -/
theorem energy_le (divs : B → Finset D) (F : D → Finset T)
    (Y : B → ℂ) (X : T → ℝ) (r : B → ℝ) (n : D → ℝ) (A τ M : ℝ)
    (hτ : 0 ≤ τ) (hr : ∀ b, 0 ≤ r b)
    (hdiv : ∀ b, ((divs b).card : ℝ) ≤ τ) (hn : ∀ d, ((F d).card : ℝ) ≤ n d)
    (hY : ∀ b, ‖Y b‖ ≤ A * ∑ d ∈ divs b, ∑ t ∈ F d, X t)
    (hM : ∀ d, n d * (∑ b with d ∈ divs b, r b) ≤ M) :
    (∑ b, r b * ‖Y b‖ ^ 2) ≤ A ^ 2 * τ * M * ∑ d, ∑ t ∈ F d, X t ^ 2 := by
  let E (d : D) := ∑ t ∈ F d, X t ^ 2
  have hE (d : D) : 0 ≤ E d := sum_nonneg fun _ _ => sq_nonneg _
  have row (b : B) : ‖Y b‖ ^ 2 ≤ A ^ 2 * τ * ∑ d ∈ divs b, n d * E d := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hY b) 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (block_sq (divs b) (fun d => ∑ t ∈ F d, X t) τ (hdiv b)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => block_sq (F d) X (n d) (hn d)) hτ
  calc
    _ ≤ A ^ 2 * τ * ∑ b, r b * ∑ d ∈ divs b, n d * E d := by
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [mul_left_comm (A ^ 2 * τ) (r b)]
      exact mul_le_mul_of_nonneg_left (row b) (hr b)
    _ ≤ _ := by
      rw [sum_by_denominator divs r (fun d => n d * E d), mul_assoc (A ^ 2 * τ) M]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hτ)
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [mul_left_comm _ (n d), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM d) (hE d)

/- Disjoint denominator blocks cost exactly the energy of the union. -/
omit [DecidableEq D] in
/-- Sum over the union after separating reduced denominators. -/
theorem energy_union [DecidableEq T] (F : D → Finset T) (X : T → ℝ)
    (h : Set.PairwiseDisjoint (↑(univ : Finset D) : Set D) F) :
    (∑ d, ∑ t ∈ F d, X t ^ 2) = ∑ t ∈ univ.biUnion F, X t ^ 2 := by
  rw [sum_biUnion h]

end Denominator

/-! Finite amplification by translated families with a weighted multiplicity bound. -/
namespace Amplify
open Finset

variable {I D S T V : Type*} [NormedAddCommGroup V]

/-- Each family contributes the reciprocal of its size to the gain. -/
theorem row (s : Finset S) (x : V) (y : S → V) (z : S → ℝ)
    (hs : s.Nonempty) (hx : ‖x‖ ≤ ‖∑ a ∈ s, y a‖)
    (hy : ∀ a ∈ s, ‖y a‖ ≤ z a) :
    (1 / (s.card : ℝ)) * ‖x‖ ^ 2 ≤ ∑ a ∈ s, z a ^ 2 := by
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [one_div, inv_mul_le_iff₀ hp]
  calc
    _ ≤ (∑ a ∈ s, z a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (hx.trans ((norm_sum_le _ _).trans (sum_le_sum hy))) _
    _ ≤ _ := by simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) z

variable [Fintype I] [Fintype D] [Fintype T] [DecidableEq T]

/-- The load counts each triple separately, including repeated destinations
within one family. The envelope is only constrained at used destinations. -/
theorem amplify (s : D → Finset S) (X : I → V) (Y : I → D → S → V)
    (loc : I → D → S → T) (h : I → ℝ) (Z : T → ℝ) (M : ℝ)
    (hs : ∀ d, (s d).Nonempty) (hh : ∀ i, 0 ≤ h i)
    (hx : ∀ i d, ‖X i‖ ≤ ‖∑ a ∈ s d, Y i d a‖)
    (hy : ∀ i d, ∀ a ∈ s d, ‖Y i d a‖ ≤ Z (loc i d a))
    (hload : ∀ t, (∑ i, ∑ d, ∑ a ∈ s d with loc i d a = t, h i) ≤ M) :
    (∑ d, 1 / ((s d).card : ℝ)) * (∑ i, h i * ‖X i‖ ^ 2) ≤ M * ∑ t, Z t ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ d, ∑ a ∈ s d, h i * Z (loc i d a) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [mul_left_comm, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (row (s d) (X i) (Y i d) (fun a => Z (loc i d a)) (hs d) (hx i d) (hy i d)) (hh i)
    _ = ∑ t, (∑ i, ∑ d, ∑ a ∈ s d with loc i d a = t, h i) * Z t ^ 2 := by
      simp only [sum_mul]
      rw [sum_comm (s := (univ : Finset T))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := (univ : Finset T))]
      refine sum_congr rfl fun d _ => ?_
      simp only [sum_filter]
      rw [sum_comm (s := (univ : Finset T))]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hload t) (sq_nonneg _)

end Amplify

/-! One-sided Fejér expansion with the zero frequency separated. -/
namespace Fejer
open Finset

private theorem step (z : ℂ) (N : ℕ) :
    (∑ k ∈ Ico 1 (N + 1), ((N : ℝ) + 1 - k) * (z ^ k).re) =
      (∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (z ^ k).re) +
      (z * ∑ k ∈ range N, z ^ k).re := by
  have hzero :
      (∑ k ∈ Ico 1 (N + 1), ((N : ℝ) - k) * (z ^ k).re) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (z ^ k).re := by
    cases N with
    | zero => simp
    | succ n => rw [sum_Ico_succ_top (Nat.succ_pos n)]; simp
  have hshift : (z * ∑ k ∈ range N, z ^ k).re = ∑ k ∈ Ico 1 (N + 1), (z ^ k).re := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum, Complex.re_sum]
    exact sum_congr rfl fun k _ => by rw [Nat.add_comm, pow_succ']
  rw [← hzero, hshift, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [add_sub_right_comm, add_mul, one_mul]

/-- Exact expansion. The weight N - k is a real difference. -/
theorem fejer_eq {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ k ∈ range N, z ^ k‖ ^ 2 =
      (N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (z ^ k).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : (∑ k ∈ range (N + 1), z ^ k) = 1 + z * ∑ k ∈ range N, z ^ k := by
      rw [sum_range_succ', pow_zero, add_comm, mul_sum]
      simp only [pow_succ']
    simp only [Nat.cast_succ]
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul, one_mul, Complex.conj_re,
      step, ih]
    ring

theorem one_sided_lower {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    -(N : ℝ) / 2 ≤ ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (z ^ k).re := by
  linarith only [fejer_eq hz N, sq_nonneg ‖∑ k ∈ range N, z ^ k‖]

end Fejer

/-! Recovering real target energy from one-sided complex row estimates. -/
namespace OneSided

open Finset

variable {B : Type*} (Y : B → ℂ) (g d : B → ℝ)

/-- Nonnegative weights preserve the signed lower bound before squaring.
No sign assumptions on the targets or errors are needed for this step. -/
theorem weighted (s : Finset B) (c : B → ℝ) (hc : ∀ b ∈ s, 0 ≤ c b)
    (h : ∀ b ∈ s, g b ≤ (Y b).re + d b) :
    (∑ b ∈ s, c b * g b) ≤ (∑ b ∈ s, (c b : ℂ) * Y b).re + ∑ b ∈ s, c b * d b := by
  rw [Complex.re_sum, ← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  rw [Complex.re_ofReal_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h b hb) (hc b hb)

variable [Fintype B]

theorem energy (hg : ∀ b, 0 ≤ g b) (h : ∀ b, g b ≤ (Y b).re + d b) :
    ∑ b, g b ^ 2 ≤ 2 * (∑ b, ‖Y b‖ ^ 2) + 2 * ∑ b, d b ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hle : g b ≤ ‖Y b‖ + d b := (h b).trans (add_le_add (Complex.re_le_norm _) le_rfl)
  refine (pow_le_pow_left₀ (hg b) hle 2).trans ?_
  linarith only [sq_nonneg (‖Y b‖ - d b)]

theorem zero_error (hg : ∀ b, 0 ≤ g b) (h : ∀ b, g b ≤ (Y b).re) :
    ∑ b, g b ^ 2 ≤ ∑ b, ‖Y b‖ ^ 2 :=
  sum_le_sum fun b _ => pow_le_pow_left₀ (hg b) ((h b).trans (Complex.re_le_norm _)) 2

theorem relative (hg : ∀ b, 0 ≤ g b) (h : ∀ b, g b ≤ (Y b).re + d b)
    (hd : ∑ b, d b ^ 2 ≤ (∑ b, g b ^ 2) / 4) :
    ∑ b, g b ^ 2 ≤ 4 * ∑ b, ‖Y b‖ ^ 2 := by
  linarith only [energy Y g d hg h, hd]

end OneSided

/-! Weighted observation cost under an absolute Gram row bound and an ℓ¹ error. -/
namespace ObservationCost
open Finset ColumnGram

variable {V Q : Type*} [Fintype V] [Fintype Q]

theorem weighted_sq (F : V → Q → ℂ) (z : Q → ℝ) (B : ℝ)
    (hz : ∀ q, 0 < z q) (hB : 0 ≤ B)
    (hr : ∀ q, (∑ r, ‖gram F q r‖ * z r) ≤ B * z q)
    (w : V → ℂ) (Y : Q → ℂ) (c : Q → ℝ) (maxWeight D : ℝ)
    (hm : 0 ≤ maxWeight) (hc : ∀ q, 0 ≤ c q) (hcap : ∀ q, c q ≤ maxWeight)
    (hd : ∑ q, ‖Y q - ∑ v, F v q * w v‖ ≤ D) :
    (max ((∑ q, c q * ‖Y q‖) - maxWeight * D) 0) ^ 2 ≤
      (∑ q, c q ^ 2) * B * ∑ v, ‖w v‖ ^ 2 := by
  let X (q : Q) := ∑ v, F v q * w v
  have hx : ∑ q, ‖X q‖ ^ 2 ≤ B * ∑ v, ‖w v‖ ^ 2 :=
    SupportBound.transpose F B hB (fun x => WeightedGram.energy_le F x z B hz hr) w
  have row (q : Q) : c q * ‖Y q‖ ≤ c q * ‖X q‖ + maxWeight * ‖Y q - X q‖ := by
    have hh := sub_le_iff_le_add'.mp (norm_sub_norm_le (Y q) (X q))
    refine (mul_le_mul_of_nonneg_left hh (hc q)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcap q) (norm_nonneg _))
  have ht := sum_le_sum (s := univ) fun q _ => row q
  rw [sum_add_distrib, ← mul_sum] at ht
  have hl : max ((∑ q, c q * ‖Y q‖) - maxWeight * D) 0 ≤ ∑ q, c q * ‖X q‖ :=
    max_le (sub_le_iff_le_add.mpr (ht.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hm))))
      (sum_nonneg fun q _ => mul_nonneg (hc q) (norm_nonneg _))
  rw [mul_assoc]
  exact (pow_le_pow_left₀ (le_max_right _ _) hl 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ c (fun q => ‖X q‖)).trans
      (mul_le_mul_of_nonneg_left hx (sum_nonneg fun _ _ => sq_nonneg _)))

end ObservationCost

namespace SupportedKernels
open Finset

/-- A pointwise periodic envelope + a support-overlap certificate.
    Carrier frequencies are abstract. The final sampling bound is an input. -/
theorem frequency_energy {I B T : Type*} [Fintype I] [Fintype B]
    [Fintype T] [DecidableEq T] (u : I → ℂ) (K : B → I → ℂ)
    (A : I → ℝ) (F : T → B → ℂ) (e : T → I → ℂ)
    (S : B → Finset T) (L z : B → ℝ) (M D : ℝ)
    (hK : ∀ b i, ‖K b i‖ ≤ A i * (∑ t, F t b * e t i).re)
    (hL : ∀ b, 0 ≤ L b) (hs : ∀ b t, t ∉ S b → F t b = 0)
    (hf : ∀ b, ∀ t ∈ S b, ‖F t b‖ ≤ L b)
    (hz : ∀ b, 0 < z b) (hM : 0 ≤ M)
    (hr : ∀ b, (∑ c, ((S b ∩ S c).card : ℝ) * L b * L c * z c) ≤ M * z b)
    (hD : (∑ t, ‖∑ i, ((‖u i‖ * A i : ℝ) : ℂ) * e t i‖ ^ 2) ≤ D) :
    (∑ b, ‖∑ i, u i * K b i‖ ^ 2) ≤ M * D := by
  let y (t : T) := ∑ i, ((‖u i‖ * A i : ℝ) : ℂ) * e t i
  refine le_trans ?_ ((SupportBound.analysis F S L hL hs hf z M hz hr hM y).trans
    (mul_le_mul_of_nonneg_left hD hM))
  refine sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    _ ≤ ∑ i, ‖u i‖ * (A i * (∑ t, F t b * e t i).re) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK b i) (norm_nonneg _)
    _ = (∑ t, F t b * y t).re := by
      simp only [y, mul_sum, Complex.re_sum]
      rw [sum_comm (s := (univ : Finset I))]
      refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
      rw [mul_left_comm (F t b), Complex.re_ofReal_mul, mul_assoc]
    _ ≤ _ := Complex.re_le_norm _

/-- The ambient cyclic grid may use any common multiple of the periods.
Set the sampling functions to zero outside the union of occupied grids. -/
theorem gcd_energy {I B : Type*} [Fintype I] [Fintype B] {R : ℕ} [NeZero R]
    (d : B → ℕ) (hd : ∀ b, d b ∣ R) (u : I → ℂ) (K : B → I → ℂ)
    (A : I → ℝ) (F : ZMod R → B → ℂ) (e : ZMod R → I → ℂ)
    (L z : B → ℝ) (M D : ℝ)
    (hK : ∀ b i, ‖K b i‖ ≤ A i * (∑ t, F t b * e t i).re)
    (hL : ∀ b, 0 ≤ L b) (hs : ∀ b t, t ∉ FrequencyGrid.grid R (d b) → F t b = 0)
    (hf : ∀ b, ∀ t ∈ FrequencyGrid.grid R (d b), ‖F t b‖ ≤ L b)
    (hz : ∀ b, 0 < z b) (hM : 0 ≤ M)
    (hr : ∀ b, (∑ c, (Nat.gcd (d b) (d c) : ℝ) * L b * L c * z c) ≤ M * z b)
    (hD : (∑ t, ‖∑ i, ((‖u i‖ * A i : ℝ) : ℂ) * e t i‖ ^ 2) ≤ D) :
    (∑ b, ‖∑ i, u i * K b i‖ ^ 2) ≤ M * D := by
  refine frequency_energy u K A F e (fun b => FrequencyGrid.grid R (d b))
    L z M D hK hL hs hf hz hM ?_ hD
  intro b
  simpa only [FrequencyGrid.card_inter_of_dvd (hd b)] using hr b

end SupportedKernels

namespace Packets
open Finset
variable {E : Type*} [Fintype E]

/-- The one-sided synthesis polynomial with the constant omitted. -/
noncomputable def packet (N : ℕ) (u : ℂ) : ℂ :=
  ∑ k ∈ Ico 1 N, (((N : ℝ) - k : ℝ) : ℂ) * u ^ k

theorem packet_re {u : ℂ} (hu : ‖u‖ = 1) (N : ℕ) :
    (packet N u).re + (N : ℝ) / 2 = ‖∑ k ∈ range N, u ^ k‖ ^ 2 / 2 := by
  rw [packet, Complex.re_sum, Fejer.fejer_eq hu]
  simp only [Complex.re_ofReal_mul]
  ring

omit [Fintype E] in
/-- Use one-sided packets on every carrier, including the unwanted ones.
The target credit is normally N^2 / 4 on the chosen cell and zero elsewhere. -/
theorem deleted_packet_lower (N : ℕ) (s : Finset E) (u : E → ℂ) (weight credit : E → ℝ)
    (hu : ∀ e ∈ s, ‖u e‖ = 1) (hw : ∀ e ∈ s, 0 ≤ weight e)
    (hcredit : ∀ e ∈ s, 2 * credit e ≤ ‖∑ k ∈ range N, u e ^ k‖ ^ 2) :
    (∑ e ∈ s, weight e * credit e) ≤
      (∑ e ∈ s, (weight e : ℂ) * packet N (u e)).re +
      ∑ e ∈ s, weight e * ((N : ℝ) / 2) := by
  apply OneSided.weighted (fun e => packet N (u e)) credit
    (fun _ => (N : ℝ) / 2) s weight hw
  intro e he
  rw [packet_re (hu e he)]
  linarith only [hcredit e he]

end Packets

end GoldbachCircleToolkit.CyclicSupportEnergy
