/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! Separate the contribution of a nonzero-residue mean and control the remainder over many tests. -/

namespace GoldbachCircleToolkit.NonzeroResidueBias

/-! Exact averages over all nonzero numerators, including nonunits for composite moduli. -/
namespace NonzeroSum
open Finset AddChar ZMod

variable {d : ℕ} [NeZero d]

theorem kernel (u : (ZMod d)ˣ) (t : ZMod d) :
    (∑ a ∈ univ.erase (0 : ZMod d), stdAddChar (a * (u : ZMod d) * t)) =
      (if t = 0 then (d : ℂ) else 0) - 1 := by
  have hfull : (∑ a : ZMod d, stdAddChar (a * (u : ZMod d) * t)) =
      if t = 0 then (d : ℂ) else 0 := by
    split_ifs with h
    · simp [h, map_zero_eq_one, ZMod.card]
    · have hn : (u : ZMod d) * t ≠ 0 := by
        intro e
        apply h
        simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
          congrArg (fun z => (↑(u⁻¹) : ZMod d) * z) e
      trans ∑ a : ZMod d, stdAddChar (((u : ZMod d) * t) * a)
      · exact sum_congr rfl fun a _ => by rw [mul_assoc, mul_comm a]
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar d hn)
  rw [← hfull, ← sum_erase_add _ _ (mem_univ (0 : ZMod d))]
  simp [map_zero_eq_one]

theorem sum_nonzero {V : Type*} (u : (ZMod d)ˣ) (s : Finset V)
    (t : V → ZMod d) (w : V → ℂ) :
    (∑ a ∈ univ.erase (0 : ZMod d), ∑ v ∈ s, w v * stdAddChar (a * (u : ZMod d) * t v)) =
      (d : ℂ) * (∑ v ∈ s with t v = 0, w v) - ∑ v ∈ s, w v := by
  rw [sum_comm, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum, kernel, mul_sub, mul_one]
  split_ifs <;> simp [mul_comm]

theorem sum_nat (u : (ZMod d)ˣ) (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ a ∈ univ.erase (0 : ZMod d), ∑ v ∈ s,
      w v * stdAddChar (a * (u : ZMod d) * (v : ZMod d))) =
      (d : ℂ) * (∑ v ∈ s with d ∣ v, w v) - ∑ v ∈ s, w v := by
  simpa only [ZMod.natCast_eq_zero_iff] using sum_nonzero u s (fun v => (v : ZMod d)) w

theorem sum_units {J : Type*} (S : Finset J) (u : J → (ZMod d)ˣ) (c : J → ℂ)
    (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ a ∈ univ.erase (0 : ZMod d), ∑ j ∈ S, c j * ∑ v ∈ s,
      w v * stdAddChar (a * (u j : ZMod d) * (v : ZMod d))) =
      (∑ j ∈ S, c j) * ((d : ℂ) * (∑ v ∈ s with d ∣ v, w v) - ∑ v ∈ s, w v) := by
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, sum_nat]

end NonzeroSum

/-! Nonzero residues include nonunits. The fixed multiplier alone must be a unit. -/
namespace Centering
open Finset ZMod
noncomputable section

variable {d : ℕ} [NeZero d]

def K (a : (ZMod d)ˣ) (s : Finset ℕ) (w : ℕ → ℂ) (r : ZMod d) : ℂ :=
  ∑ v ∈ s, w v * stdAddChar (r * (a : ZMod d) * (v : ZMod d))

def bias (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ((m : ℂ) * (∑ v ∈ s with m ∣ v, w v) - ∑ v ∈ s, w v) / ((m : ℂ) - 1)

variable (a : (ZMod d)ˣ) (s : Finset ℕ) (w : ℕ → ℂ)

theorem card_nonzero : (card (univ.erase (0 : ZMod d)) : ℂ) = (d : ℂ) - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub NeZero.one_le,
    Nat.cast_one]

/-- Average the transform over all nonzero arguments, including nonunits. -/
theorem mean (_hd : 1 < d) :
    (∑ r ∈ (univ.erase (0 : ZMod d)), K a s w r) /
      (card (univ.erase (0 : ZMod d)) : ℂ) = bias d s w := by
  rw [card_nonzero, show (∑ r ∈ (univ.erase (0 : ZMod d)), K a s w r) = _ from NonzeroSum.sum_nat a s w]
  rfl

theorem centered (hd : 1 < d) : ∑ r ∈ (univ.erase (0 : ZMod d)), (K a s w r - bias d s w) = 0 := by
  have hn : (card (univ.erase (0 : ZMod d)) : ℂ) ≠ 0 := by
    rw [card_nonzero, sub_ne_zero]
    exact_mod_cast hd.ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mean a s w hd, mul_div_cancel₀ _ hn, sub_self]

/-- The front weights can be centered at any constant, in particular at their mean. -/
theorem split_sum (hd : 1 < d) (U : ZMod d → ℂ) (c : ℂ) :
    (∑ r ∈ (univ.erase (0 : ZMod d)), U r * K a s w r) = (∑ r ∈ (univ.erase (0 : ZMod d)), U r) * bias d s w +
      ∑ r ∈ (univ.erase (0 : ZMod d)), (U r - c) * (K a s w r - bias d s w) := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, centered a s w hd, mul_zero, sub_zero]
  simp only [mul_sub, sum_sub_distrib, sum_mul, add_sub_cancel]

/-- Bound the squared residual by the product of two centered energies. -/
theorem error_sq (hd : 1 < d) (U : ZMod d → ℂ) (c : ℂ) :
    ‖(∑ r ∈ (univ.erase (0 : ZMod d)), U r * K a s w r) - (∑ r ∈ (univ.erase (0 : ZMod d)), U r) * bias d s w‖ ^ 2 ≤
      (∑ r ∈ (univ.erase (0 : ZMod d)), ‖U r - c‖ ^ 2) * ∑ r ∈ (univ.erase (0 : ZMod d)), ‖K a s w r - bias d s w‖ ^ 2 := by
  rw [split_sum a s w hd U c, add_sub_cancel_left]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Exact energy saved by removing the nonzero-residue mean. -/
theorem centered_energy (hd : 1 < d) :
    (∑ r ∈ (univ.erase (0 : ZMod d)), ‖K a s w r - bias d s w‖ ^ 2) =
      (∑ r ∈ (univ.erase (0 : ZMod d)), ‖K a s w r‖ ^ 2) - (card (univ.erase (0 : ZMod d)) : ℝ) * ‖bias d s w‖ ^ 2 := by
  let B := bias d s w
  let F := fun r => K a s w r - B
  have hz : ∑ r ∈ (univ.erase (0 : ZMod d)), F r = 0 := centered a s w hd
  have h : (∑ r ∈ (univ.erase (0 : ZMod d)), F r * star (F r)) = (∑ r ∈ (univ.erase (0 : ZMod d)), K a s w r * star (K a s w r)) -
      (∑ _r ∈ (univ.erase (0 : ZMod d)), B * star B) := by
    have hK : ∀ r, K a s w r = F r + B := fun r => (sub_add_cancel _ _).symm
    simp only [hK, star_add, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum,
      ← star_sum, hz, star_zero, mul_zero, zero_mul, add_zero, zero_add, add_sub_cancel_right]
  simpa only [Complex.star_def, Complex.mul_conj, Complex.sub_re, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, sum_const, nsmul_eq_mul, F, B,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
      congrArg Complex.re h

/-- Push arbitrary complex weights to their residue labels before centering. -/
theorem split_fibres {I : Type*} (hd : 1 < d) (t : Finset I) (f : I → ZMod d)
    (hf : ∀ i ∈ t, f i ≠ 0) (b : I → ℂ) (c : ℂ) :
    (∑ i ∈ t, b i * K a s w (f i)) = (∑ i ∈ t, b i) * bias d s w +
      ∑ r ∈ (univ.erase (0 : ZMod d)), ((∑ i ∈ t with f i = r, b i) - c) * (K a s w r - bias d s w) := by
  have h : ∀ i ∈ t, f i ∈ (univ.erase (0 : ZMod d)) := fun i hi => mem_erase.mpr ⟨hf i hi, mem_univ _⟩
  rw [← sum_fiberwise_of_maps_to h b, ← split_sum a s w hd (fun r => ∑ i ∈ t with f i = r, b i) c,
    ← sum_fiberwise_of_maps_to h (fun i => b i * K a s w (f i))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end
end Centering

/-! Joint row bounds from two square budgets. Signed factors are allowed. -/
namespace RowErrors
open Finset

variable {I : Type*} [Fintype I] {Y M : I → ℂ} {U W E : I → ℝ} {A B s t : ℝ}

private theorem mass_sq {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ |U i * W i|)
    (hu : ∑ i, U i ^ 2 ≤ A) (hw : ∑ i, W i ^ 2 ≤ B) :
    (∑ i, f i) ^ 2 ≤ A * B := by
  have hu0 : 0 ≤ ∑ i, U i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ i, |U i| * |W i|) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun i _ => hf i)
        (sum_le_sum fun i _ => by simpa only [abs_mul] using h i) _
    _ ≤ (∑ i, U i ^ 2) * ∑ i, W i ^ 2 := by
      simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i => |U i|) (fun i => |W i|)
    _ ≤ _ := mul_le_mul hu hw (sum_nonneg fun _ _ => sq_nonneg _) (hu0.trans hu)

theorem sum_norm_sq (h : ∀ i, ‖Y i - M i‖ ≤ U i * W i)
    (hu : ∑ i, U i ^ 2 ≤ A) (hw : ∑ i, W i ^ 2 ≤ B) :
    (∑ i, ‖Y i - M i‖) ^ 2 ≤ A * B :=
  mass_sq (fun _ => norm_nonneg _) (fun i => (h i).trans (le_abs_self _)) hu hw

/-- Charge only the positive excess over the perturbation at each row. -/
theorem excess_sq (h : ∀ i, ‖Y i - M i‖ ≤ U i * W i + E i)
    (hu : ∑ i, U i ^ 2 ≤ A) (hw : ∑ i, W i ^ 2 ≤ B) :
    (∑ i, max (‖Y i - M i‖ - E i) 0) ^ 2 ≤ A * B :=
  mass_sq (fun _ => le_max_right _ _)
    (fun i => max_le ((sub_le_iff_le_add.mpr (h i)).trans (le_abs_self _)) (abs_nonneg _)) hu hw

theorem card_sq (hst : s < t) (h : ∀ i, ‖Y i - M i‖ ≤ U i * W i)
    (hu : ∑ i, U i ^ 2 ≤ A) (hw : ∑ i, W i ^ 2 ≤ B) :
    (((univ.filter fun i => t ≤ ‖Y i‖ ∧ ‖M i‖ ≤ s).card : ℝ) * (t - s)) ^ 2 ≤ A * B := by
  let S := univ.filter fun i => t ≤ ‖Y i‖ ∧ ‖M i‖ ≤ s
  have hl : (S.card : ℝ) * (t - s) ≤ ∑ i, ‖Y i - M i‖ := by
    calc
      _ = ∑ _i ∈ S, (t - s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ‖Y i - M i‖ := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hy, hm⟩ := (mem_filter.mp hi).2
        exact (sub_le_sub hy hm).trans (norm_sub_norm_le _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _
  exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hst.le)) hl 2).trans
    (sum_norm_sq h hu hw)

end RowErrors

/-! Fibre energy on selected labels only. No load restriction is imposed elsewhere. -/
namespace LoadBias
open Finset

variable {I R : Type*} [DecidableEq R]

theorem load_sq (s : Finset I) (t : Finset R) (f : I → R) (w : I → ℂ) (M : ℕ)
    (hm : ∀ r ∈ t, (s.filter fun i => f i = r).card ≤ M) :
    (∑ r ∈ t, ‖∑ i ∈ s with f i = r, w i‖ ^ 2) ≤ (M : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  have hc : ∀ i ∈ s, f i ∈ t ∪ s.image f :=
    fun i hi => mem_union_right _ (mem_image_of_mem f hi)
  calc
    _ ≤ ∑ r ∈ t, (M : ℝ) * ∑ i ∈ s with f i = r, ‖w i‖ ^ 2 := by
      refine sum_le_sum fun r hr => ?_
      let A := s.filter fun i => f i = r
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A w) 2).trans ?_
      have h : (∑ i ∈ A, ‖w i‖) ^ 2 ≤ (A.card : ℝ) * ∑ i ∈ A, ‖w i‖ ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun i => ‖w i‖)
      exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm r hr))
        (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, ← sum_fiberwise_of_maps_to hc (fun i => ‖w i‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

end LoadBias

/-! A zero-total right inverse for row sums on exclusive address sets. -/
namespace ExclusiveSupport
open Finset
noncomputable section

variable {Q V : Type*} [Fintype Q] [DecidableEq V]

def block (A : Finset V) (x : ℂ) (v : V) : ℂ :=
  if v ∈ A then x / (A.card : ℂ) else 0

def w (E : Q → Finset V) (E₀ : Finset V) (z : Q → ℂ) (v : V) : ℂ :=
  (∑ q, block (E q) (z q) v) + block E₀ (-(∑ q, z q)) v

theorem sum_block {A T : Finset V} (hA : A.Nonempty) (h : A ⊆ T) (x : ℂ) :
    ∑ v ∈ T, block A x v = x := by
  have hf : T.filter (fun v => v ∈ A) = A := by
    ext v
    exact mem_filter.trans ⟨fun hv => hv.2, fun hv => ⟨h hv, hv⟩⟩
  have hn : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hA).ne'
  simp only [block, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]

variable {S E : Q → Finset V} {E₀ : Finset V}
    (hsub : ∀ q, E q ⊆ S q)
    (hex : ∀ q r, q ≠ r → Disjoint (E q) (S r))
    (hout : ∀ q, Disjoint E₀ (S q))
    (hE : ∀ q, (E q).Nonempty) (h₀ : E₀.Nonempty) (z : Q → ℂ)

include hex hout in
theorem at_row (q : Q) {v : V} (hv : v ∈ S q) :
    w E E₀ z v = block (E q) (z q) v := by
  unfold w
  rw [sum_eq_single q]
  · simp [block, disjoint_left.mp (hout q).symm hv]
  · intro r _ hr
    have hn : v ∉ E r := fun h => disjoint_left.mp (hex r q hr) h hv
    simp [block, hn]
  · simp

include hsub hex hout hE in
/-- Each prescribed row sum is recovered exactly. -/
theorem row (q : Q) : ∑ v ∈ S q, w E E₀ z v = z q := by
  exact (sum_congr rfl fun _ hv => at_row hex hout z q hv).trans (sum_block (hE q) (hsub q) _)

variable [Fintype V]

include hE h₀ in
/-- The auxiliary block cancels the total of the prescribed row sums. -/
theorem total : ∑ v, w E E₀ z v = 0 := by
  unfold w
  rw [sum_add_distrib, sum_comm, sum_block h₀ (subset_univ _) _]
  simp only [sum_block (hE _) (subset_univ _) _, add_neg_cancel]

theorem block_energy {A : Finset V} (hA : A.Nonempty) (x : ℂ) :
    (∑ v, ‖block A x v‖ ^ 2) = ‖x‖ ^ 2 / (A.card : ℝ) := by
  have hn : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hA).ne'
  have hf : univ.filter (fun v => v ∈ A) = A := by ext; simp
  simp only [block, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← sum_filter, hf, sum_const, nsmul_eq_mul, norm_div, Complex.norm_natCast, div_pow]
  rw [sq (A.card : ℝ), ← div_div, mul_div_cancel₀ _ hn]

include hsub hex hout in
omit [Fintype V] in
theorem point_energy (v : V) : ‖w E E₀ z v‖ ^ 2 =
    (∑ q, ‖block (E q) (z q) v‖ ^ 2) + ‖block E₀ (-(∑ q, z q)) v‖ ^ 2 := by
  by_cases h : ∃ q, v ∈ E q
  · obtain ⟨q,hq⟩ := h
    have hv := hsub q hq
    have hn : v ∉ E₀ := fun hm => disjoint_left.mp (hout q) hm hv
    rw [at_row hex hout z q hv, sum_eq_single q]
    · simp [block, hn]
    · intro r _ hr
      have hr' : v ∉ E r := fun hm => disjoint_left.mp (hex r q hr) hm hv
      simp [block, hr']
    · simp
  · push Not at h
    simp [w, block, h]

include hsub hex hout hE h₀ in
/-- The disjoint blocks yield an exact reconstruction cost. -/
theorem energy : (∑ v, ‖w E E₀ z v‖ ^ 2) =
    (∑ q, ‖z q‖ ^ 2 / ((E q).card : ℝ)) + ‖∑ q, z q‖ ^ 2 / (E₀.card : ℝ) := by
  simp only [point_energy hsub hex hout z, sum_add_distrib]
  rw [sum_comm, block_energy h₀, norm_neg]
  simp only [block_energy (hE _)]

end
end ExclusiveSupport

/-! An approximate right inverse on a finite-dimensional target yields exact
lifts in the same range. No continuity assumption on the forward map is needed. -/
namespace RightInverse

variable {𝕜 X Y : Type*} [DivisionRing 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] (T : X →ₗ[𝕜] Y) (J : Y →ₗ[𝕜] X) {δ : ℝ}

theorem lower (herr : ∀ y, ‖T (J y) - y‖ ≤ δ * ‖y‖) (y : Y) :
    (1 - δ) * ‖y‖ ≤ ‖T (J y)‖ := by
  rw [sub_mul, one_mul, sub_le_comm]
  exact (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans (herr y))

/-- Correct a contracting approximate right inverse on a finite-dimensional target. -/
theorem exists_lift [FiniteDimensional 𝕜 Y] (hδ : δ < 1)
    (hj : ∀ y, ‖J y‖ ≤ ‖y‖) (herr : ∀ y, ‖T (J y) - y‖ ≤ δ * ‖y‖) (z : Y) :
    ∃ y, T (J y) = z ∧ (1 - δ) * ‖J y‖ ≤ ‖z‖ := by
  have hp := sub_pos.mpr hδ
  have hinj : Function.Injective (T.comp J) := by
    intro a b hab
    change T (J a) = T (J b) at hab
    have h := lower T J herr (a - b)
    rw [map_sub, map_sub, hab, sub_self, norm_zero] at h
    by_contra hne
    exact (mul_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge h
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj z
  change T (J y) = z at hy
  refine ⟨y, hy, ?_⟩
  rw [← hy]
  exact (mul_le_mul_of_nonneg_left (hj y) hp.le).trans (lower T J herr y)

end RightInverse

/-! Thresholding a finite price profile, with a separate hypothesis on zero prices. -/
namespace PriceCut
open Finset

variable {I : Type*} [Fintype I] {p : I → ℝ} {R : I → ℂ} {D B t : ℝ}

theorem discarded (hp : ∀ i, 0 ≤ p i) (hd : ∑ i, p i ≤ D) :
    ((univ.filter fun i => t < p i).card : ℝ) * t ≤ D := by
  let S := univ.filter fun i => t < p i
  calc
    _ = ∑ _i ∈ S, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, p i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i, p i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hp i
    _ ≤ D := hd

theorem retained (hp : ∀ i, 0 ≤ p i) (ht : 0 < t)
    (hz : ∀ i, p i = 0 → R i = 0) (hb : ∑ i, ‖R i‖ ^ 2 / p i ≤ B) :
    (∑ i ∈ univ.filter (fun i => p i ≤ t), ‖R i‖ ^ 2) ≤ t * B := by
  let S := univ.filter fun i => p i ≤ t
  have hn (i : I) : 0 ≤ ‖R i‖ ^ 2 / p i := div_nonneg (sq_nonneg _) (hp i)
  calc
    _ ≤ ∑ i ∈ S, t * (‖R i‖ ^ 2 / p i) := by
      refine sum_le_sum fun i hi => ?_
      by_cases h : p i = 0
      · simp [hz i h]
      · exact (mul_div_cancel₀ (‖R i‖ ^ 2) h).symm.le.trans
          (mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (hn i))
    _ = t * ∑ i ∈ S, ‖R i‖ ^ 2 / p i := (mul_sum _ _ _).symm
    _ ≤ t * B := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i).trans hb) ht.le

end PriceCut

/-! Output prices obtained from the first factor of a weighted bilinear bound. -/
namespace PriceSplit
open Finset

variable {K I E : Type*} [Fintype K] [NormedAddCommGroup E]
    {w : K → ℝ} {A B : K → I → ℝ} {R : I → E} {L D : ℝ}

noncomputable def price (w : K → ℝ) (A : K → I → ℝ) (i : I) : ℝ :=
  ∑ k, w k * (A k i) ^ 2

theorem price_nonneg (hw : ∀ k, 0 ≤ w k) (A : K → I → ℝ) (i : I) :
    0 ≤ price w A i :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

theorem price_sum [Fintype I] (hw : ∀ k, 0 ≤ w k) (hL : ∑ k, w k ≤ L)
    (hD : 0 ≤ D) (hA : ∀ k, ∑ i, (A k i) ^ 2 ≤ D) :
    ∑ i, price w A i ≤ L * D := by
  unfold price
  rw [sum_comm]
  calc
    _ ≤ ∑ k, w k * D := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hA k) (hw k)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hL hD

theorem pointwise (hw : ∀ k, 0 ≤ w k)
    (hR : ∀ i, ‖R i‖ ≤ ∑ k, w k * A k i * B k i) (i : I) :
    ‖R i‖ ^ 2 ≤ price w A i * price w B i := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hR i) 2).trans ?_
  unfold price
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun k _ => mul_nonneg (hw k) (sq_nonneg _))
    (fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (fun k _ => by apply le_of_eq; ring)

/-- The price is determined by A alone. No sign condition on A or B is needed.
The explicit nonnegativity of D also covers the empty family of weights. -/
theorem price_split [Fintype I] (hw : ∀ k, 0 ≤ w k) (hL : ∑ k, w k ≤ L)
    (hD : 0 ≤ D) (hA : ∀ k, ∑ i, (A k i) ^ 2 ≤ 1)
    (hB : ∀ k, ∑ i, (B k i) ^ 2 ≤ D)
    (hR : ∀ i, ‖R i‖ ≤ ∑ k, w k * A k i * B k i) :
    (∑ i, price w A i) ≤ L ∧
    (∀ i, price w A i = 0 → R i = 0) ∧
    (∑ i, ‖R i‖ ^ 2 / price w A i) ≤ L * D := by
  refine ⟨by simpa only [mul_one] using price_sum hw hL zero_le_one hA, ?_, ?_⟩
  · intro i hi
    have h := pointwise hw hR i
    rw [hi, zero_mul] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  · refine le_trans (sum_le_sum fun i _ => ?_) (price_sum hw hL hD hB)
    rcases (price_nonneg hw A i).eq_or_lt with hi | hi
    · rw [← hi, div_zero]
      exact price_nonneg hw B i
    · rw [div_le_iff₀ hi, mul_comm (price w B i)]
      exact pointwise hw hR i

end PriceSplit

/-! A uniform estimate after arbitrary deletions controls the energy
with a harmonic loss. Erase a minimum at each induction step. -/
namespace SubsetTests
open Finset

variable {I : Type*}

/-- The subset test is needed only for nonempty subsets of the prescribed support. -/
theorem energy_on_le (s : Finset I) (a : I → ℝ) (t : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (ht : ∀ u ⊆ s, u.Nonempty → (∑ i ∈ u, a i) ^ 2 ≤ t * (u.card : ℝ)) :
    (∑ i ∈ s, a i ^ 2) ≤ t * ∑ k ∈ range s.card, 1 / ((k : ℝ) + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x, hx, hm⟩ := s.exists_min_image a h
    have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    have hl : (s.card : ℝ) * a x ≤ ∑ i ∈ s, a i := by
      simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hm)
    have hx2 : a x ^ 2 ≤ t * (1 / (s.card : ℝ)) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hc]
      apply le_of_mul_le_mul_right _ hc
      calc
        _ = ((s.card : ℝ) * a x) ^ 2 := by ring
        _ ≤ (∑ i ∈ s, a i) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc.le (ha x hx)) hl 2
        _ ≤ _ := ht s (Subset.refl s) h
    have he := ih (s.erase x) (erase_ssubset hx)
      (fun i hi => ha i (mem_of_mem_erase hi))
      (fun u hu => ht u (hu.trans (erase_subset x s)))
    have hcard := card_erase_add_one hx
    have hsum : (∑ k ∈ range s.card, 1 / ((k : ℝ) + 1)) =
        (∑ k ∈ range (s.erase x).card, 1 / ((k : ℝ) + 1)) + 1 / (s.card : ℝ) := by
      rw [← hcard, sum_range_succ, Nat.cast_add, Nat.cast_one]
    rw [← sum_erase_add _ _ hx, hsum, mul_add]
    exact add_le_add he hx2

/-- Whole finite family version. -/
theorem energy_le [Fintype I] (a : I → ℝ) (t : ℝ) (ha : ∀ i, 0 ≤ a i)
    (ht : ∀ s : Finset I, s.Nonempty → (∑ i ∈ s, a i) ^ 2 ≤ t * (s.card : ℝ)) :
    (∑ i, a i ^ 2) ≤ t * ∑ k ∈ range (Fintype.card I), 1 / ((k : ℝ) + 1) := by
  simpa only [card_univ] using
    energy_on_le univ a t (fun i _ => ha i) (fun s _ => ht s)

end SubsetTests

/-! Sum over scales using a single shared input budget on labelled conductors. -/
namespace Slices
open Finset

variable {N F : Type*} [Fintype N] [Fintype F] {X : F → Type*}
    {C : ∀ f, Finset (X f)} {U : ∀ f, X f → ℂ} {W : N → ∀ f, X f → ℂ}
    {Y : N → F → ℂ} {L A : ℝ} {B : N → ℝ}

theorem total_sq (hL : 0 ≤ L) (hB : ∀ n, 0 ≤ B n)
    (h : ∀ n f, ‖Y n f‖ ≤ L * ∑ χ ∈ C f, ‖U f χ‖ * ‖W n f χ‖)
    (hu : ∑ f, ∑ χ ∈ C f, ‖U f χ‖ ^ 2 ≤ A)
    (hw : ∀ n, ∑ f, ∑ χ ∈ C f, ‖W n f χ‖ ^ 2 ≤ B n ^ 2) :
    (∑ n, ∑ f, ‖Y n f‖) ^ 2 ≤ L ^ 2 * A * (∑ n, B n) ^ 2 := by
  have hA : 0 ≤ A := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hu
  have row (n : N) : ∑ f, ‖Y n f‖ ≤ L * Real.sqrt A * B n := by
    have cs := sum_mul_sq_le_sq_mul_sq (univ.sigma C)
      (fun p => ‖U p.1 p.2‖) (fun p => ‖W n p.1 p.2‖)
    simp only [sum_sigma] at cs
    calc
      _ ≤ ∑ f, L * ∑ χ ∈ C f, ‖U f χ‖ * ‖W n f χ‖ := sum_le_sum fun f _ => h n f
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hB n))
        rw [mul_pow, Real.sq_sqrt hA]
        exact cs.trans (mul_le_mul hu (hw n)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hA)
  have ht := sum_le_sum (s := univ) fun n _ => row n
  rw [← mul_sum] at ht
  simpa only [mul_pow, Real.sq_sqrt hA] using pow_le_pow_left₀
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) ht 2

/-- Arbitrary per-label budgets. A constant budget gives the counting version. -/
theorem exists_shared (hL : 0 ≤ L)
    (h : ∀ n f, ‖Y n f‖ ≤ L * ∑ χ ∈ C f, ‖U f χ‖ * ‖W n f χ‖)
    (d : ∀ f, X f → ℝ)
    (ht : L * (∑ f, ∑ χ ∈ C f, d f χ) < ∑ n, ∑ f, ‖Y n f‖) :
    ∃ f, ∃ χ ∈ C f, d f χ < ‖U f χ‖ * ∑ n, ‖W n f χ‖ := by
  by_contra! hsmall
  apply ht.not_ge
  calc
    _ ≤ ∑ n, ∑ f, L * ∑ χ ∈ C f, ‖U f χ‖ * ‖W n f χ‖ :=
      sum_le_sum fun n _ => sum_le_sum fun f _ => h n f
    _ ≤ _ := by
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      rw [sum_comm]
      refine sum_le_sum fun f _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun χ hχ => ?_
      rw [← mul_sum]
      exact hsmall f χ hχ

end Slices

namespace Tests
open Finset Centering
noncomputable section

variable {I : Type*} [Fintype I] {d : I → ℕ} [∀ i, NeZero (d i)]
    (a : ∀ i, (ZMod (d i))ˣ) (s : Finset ℕ) (w : ℕ → ℂ)
    (U : ∀ i, ZMod (d i) → ℂ) (c : I → ℂ)

def output (i : I) : ℂ :=
  ∑ r ∈ univ.erase (0 : ZMod (d i)), U i r * K (a i) s w r

def model (i : I) : ℂ :=
  (∑ r ∈ univ.erase (0 : ZMod (d i)), U i r) * bias (d i) s w

def front (i : I) : ℝ :=
  ∑ r ∈ univ.erase (0 : ZMod (d i)), ‖U i r - c i‖ ^ 2

def back (i : I) : ℝ :=
  ∑ r ∈ univ.erase (0 : ZMod (d i)), ‖K (a i) s w r - bias (d i) s w‖ ^ 2

variable (hd : ∀ i, 1 < d i) {A B : ℝ}
    (hu : ∑ i, front U c i ≤ A) (hw : ∑ i, back a s w i ≤ B)

include hd in
omit [Fintype I] in
theorem row_error (i : I) : ‖output a s w U i - model s w U i‖ ≤
    Real.sqrt (front U c i) * Real.sqrt (back a s w i) := by
  have hf : 0 ≤ front U c i := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hf]
  exact Real.le_sqrt_of_sq_le (error_sq (a i) s w (hd i) (U i) (c i))

include hd hu hw in
/-- Sum the absolute model errors before squaring, using the two global energy budgets. -/
theorem residual_sq : (∑ i, ‖output a s w U i - model s w U i‖) ^ 2 ≤ A * B := by
  refine RowErrors.sum_norm_sq (row_error a s w U c hd) ?_ ?_
  · have hf : ∀ i, 0 ≤ front U c i := fun _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.sq_sqrt (hf _)] using hu
  · have hb : ∀ i, 0 ≤ back a s w i := fun _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.sq_sqrt (hb _)] using hw

include hd hu hw in
/-- Bound the number of rows where observations and predictions fall on opposite sides of a gap. -/
theorem exceptional_sq {lo hi : ℝ} (hlt : lo < hi) :
    (((univ.filter fun i => hi ≤ ‖output a s w U i‖ ∧ ‖model s w U i‖ ≤ lo).card : ℝ) *
      (hi - lo)) ^ 2 ≤ A * B := by
  refine RowErrors.card_sq hlt (row_error a s w U c hd) ?_ ?_
  · have hf : ∀ i, 0 ≤ front U c i := fun _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.sq_sqrt (hf _)] using hu
  · have hb : ∀ i, 0 ≤ back a s w i := fun _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.sq_sqrt (hb _)] using hw

end

open PriceSplit in
/-- Select the good set using only the front factors. All tests may then use that set. -/
theorem uniform_trim {K I W : Type*} [Fintype K] [Fintype I]
    (t : K → ℝ) (A : K → I → ℝ) (B : W → K → I → ℝ) (R : W → I → ℂ)
    (L b : ℝ) (D : W → ℝ) (ht : ∀ k, 0 ≤ t k) (hL : ∑ k, t k ≤ L)
    (hb : 0 < b) (hD : ∀ w, 0 ≤ D w) (hA : ∀ k, ∑ i, (A k i) ^ 2 ≤ 1)
    (hB : ∀ w k, ∑ i, (B w k i) ^ 2 ≤ D w)
    (hR : ∀ w i, ‖R w i‖ ≤ ∑ k, t k * A k i * B w k i) :
    ((univ.filter fun i => b < price t A i).card : ℝ) * b ≤ L ∧
      ∀ w, (∑ i ∈ univ.filter (fun i => price t A i ≤ b), ‖R w i‖ ^ 2) ≤ b * (L * D w) := by
  have hp : ∑ i, price t A i ≤ L := by
    simpa only [mul_one] using price_sum ht hL zero_le_one hA
  refine ⟨PriceCut.discarded (price_nonneg ht A) hp, fun w => ?_⟩
  obtain ⟨_, hz, he⟩ := price_split ht hL (hD w) hA (hB w) (hR w)
  exact PriceCut.retained (price_nonneg ht A) hb hz he
end Tests

end GoldbachCircleToolkit.NonzeroResidueBias
