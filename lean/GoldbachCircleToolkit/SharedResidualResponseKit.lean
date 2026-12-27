/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Count labels simultaneously surviving rowwise exclusions and energy losses. Fold signed kernels before taking absolute values and separate diagonal from off-diagonal lag contributions. -/
namespace GoldbachCircleToolkit.SharedResidualResponse

/-! Even response moments and the diagonal contribution in a finite shift expansion. -/
namespace DigitalMoment
open Finset

variable {I : Type*} {s : Finset I} {f E d : I → ℝ} {t : ℝ}

/-- No sign restriction is needed on the response outside the retained support. -/
theorem moment (k : ℕ) (ht : 0 < t) (hf : ∀ b ∈ s, 0 ≤ f b)
    (he : ∀ b ∈ s, f b ≤ E b) (hd : ∀ b ∈ s, 0 < f b → t ≤ d b) :
    t ^ (2 * k) * (∑ b ∈ s, f b) ≤ ∑ b ∈ s, E b * d b ^ (2 * k) := by
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  rcases (hf b hb).eq_or_lt with h | h
  · rw [← h, mul_zero, pow_mul (d b)]
    exact mul_nonneg ((hf b hb).trans (he b hb)) (pow_nonneg (sq_nonneg _) _)
  rw [mul_comm]
  exact mul_le_mul (he b hb) (pow_le_pow_left₀ ht.le (hd b hb h) _)
    (pow_nonneg ht.le _) (h.le.trans (he b hb))

variable {H : Type*} [Zero H] {u : Finset H} {p C : H → ℝ} {A B : ℝ}

theorem diagonal (h0 : (0 : H) ∈ u) (hp : ∀ h ∈ u, 0 ≤ p h)
    (hm : ∑ h ∈ u, p h = 1) (ha : C 0 ≤ A) (hb : ∀ h ∈ u, h ≠ 0 → C h ≤ B) :
    (∑ h ∈ u, p h * C h) ≤ p 0 * A + (1 - p 0) * B := by
  classical
  have hsum := eq_sub_of_add_eq ((sum_erase_add u p h0).trans hm)
  rw [← sum_erase_add u (fun h => p h * C h) h0, add_comm, ← hsum, sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ha (hp 0 h0)) (sum_le_sum fun h hh => ?_)
  obtain ⟨hn, hu⟩ := mem_erase.mp hh
  exact mul_le_mul_of_nonneg_left (hb h hu hn) (hp h hu)

/-- Estimate mass above a response threshold using a supplied even-moment expansion. -/
theorem bound {k : ℕ} (ht : 0 < t) (hf : ∀ b ∈ s, 0 ≤ f b)
    (he : ∀ b ∈ s, f b ≤ E b) (hd : ∀ b ∈ s, 0 < f b → t ≤ d b)
    (hexp : (∑ b ∈ s, E b * d b ^ (2 * k)) = ∑ h ∈ u, p h * C h)
    (h0 : (0 : H) ∈ u) (hp : ∀ h ∈ u, 0 ≤ p h)
    (hm : ∑ h ∈ u, p h = 1) (ha : C 0 ≤ A) (hb : ∀ h ∈ u, h ≠ 0 → C h ≤ B)
    (hB : 0 ≤ B) :
    t ^ (2 * k) * (∑ b ∈ s, f b) ≤ p 0 * A + B := by
  refine (moment k ht hf he hd).trans ?_
  rw [hexp]
  exact (diagonal h0 hp hm ha hb).trans
    (add_le_add le_rfl (mul_le_of_le_one_left hB (sub_le_self _ (hp 0 h0))))

end DigitalMoment

/-! Weighted lower bounds for a high-pass multiplier and signed inputs. -/
namespace HighPass
open Finset
variable {I : Type*} {s : Finset I} {x y a w : I → ℝ} {ε c δ : ℝ}

/-- Transfer an even power lower bound through a multiplier between δ and two. -/
theorem even_bound {n : ℕ} (hn : Even n)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (he : 0 ≤ ε) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (hy : ∀ i ∈ s, δ ≤ y i ∧ y i ≤ 2)
    (hx : ∀ i ∈ s, c * a i ^ n - ε ≤ x i) :
    c * δ * (∑ i ∈ s, w i * a i) ^ n - 2 * ε ≤ ∑ i ∈ s, w i * x i * y i := by
  have hj : (∑ i ∈ s, w i * a i) ^ n ≤ ∑ i ∈ s, w i * a i ^ n := by
    simpa only [smul_eq_mul] using
      (hn.convexOn_pow (𝕜 := ℝ)).map_sum_le (p := a) hw hm (fun _ _ => Set.mem_univ _)
  have hlocal (i : I) (hi : i ∈ s) : c * δ * a i ^ n - 2 * ε ≤ x i * y i := by
    obtain ⟨hl, hu⟩ := hy i hi
    calc
      _ = c * a i ^ n * δ - ε * 2 := by ring
      _ ≤ c * a i ^ n * y i - ε * y i := sub_le_sub
        (mul_le_mul_of_nonneg_left hl (mul_nonneg hc (hn.pow_nonneg _)))
        (mul_le_mul_of_nonneg_left hu he)
      _ ≤ _ := by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (hx i hi) (hd.trans hl)
  calc
    _ ≤ c * δ * (∑ i ∈ s, w i * a i ^ n) - 2 * ε :=
      sub_le_sub (mul_le_mul_of_nonneg_left hj (mul_nonneg hc hd)) le_rfl
    _ = ∑ i ∈ s, w i * (c * δ * a i ^ n - 2 * ε) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul (f := w), hm, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun i hi => by
      rw [mul_assoc (w i) (x i)]
      exact mul_le_mul_of_nonneg_left (hlocal i hi) (hw i hi)

end HighPass

/-! Centering a signed symmetric matrix by its row sums. -/
namespace GraphCenter
open Finset
variable {I : Type*} [Fintype I]

/-- Bilinear form of a signed weight matrix on a finite vertex set. -/
noncomputable def bilinearForm (W : I → I → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * u i * v j

noncomputable def rowSum (W : I → I → ℝ) (i : I) : ℝ := ∑ j, W i j

variable {W : I → I → ℝ}

theorem center (hs : ∀ i j, W i j = W j i) (u : I → ℝ) :
    bilinearForm W u u = (∑ i, rowSum W i * u i ^ 2) -
      1 / 2 * ∑ i, ∑ j, W i j * (u i - u j) ^ 2 := by
  have hrow : (∑ i, ∑ j, W i j * u i ^ 2) = ∑ i, rowSum W i * u i ^ 2 := by
    simp only [rowSum, sum_mul]
  have hcol : (∑ i, ∑ j, W i j * u j ^ 2) = ∑ i, rowSum W i * u i ^ 2 := by
    rw [sum_comm, ← hrow]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have h (i j : I) : W i j * (u i - u j) ^ 2 =
      W i j * u i ^ 2 + W i j * u j ^ 2 - 2 * (W i j * u i * u j) := by ring
  simp only [bilinearForm, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hrow, hcol]
  ring

/-- For bounded inputs the row sums control the error in the squared-difference formula. -/
theorem error (hs : ∀ i j, W i j = W j i) {u : I → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    |bilinearForm W u u + 1 / 2 * ∑ i, ∑ j, W i j * (u i - u j) ^ 2| ≤ ∑ i, |rowSum W i| := by
  rw [center hs, sub_add_cancel]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hu i))

end GraphCenter

/-! Correlation budget for a weighted family of lag vectors. -/
namespace LagMix
open Finset
open scoped RealInnerProductSpace

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Finset I} {w : I → ℝ} {X : I → H} {D E : ℝ}
  (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
  (hd : ∀ i ∈ s, ⟪X i, X i⟫ ≤ D)
  (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪X i, X j⟫ ≤ E)
include hw hs hd he

/-- Keep the exact off-diagonal mass. E may be negative. -/
theorem sharp :
    ‖∑ i ∈ s, w i • X i‖ ^ 2 ≤
      D * (∑ i ∈ s, w i ^ 2) + E * (1 - ∑ i ∈ s, w i ^ 2) := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ i ∈ s, (w i * E + (D - E) * w i ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      rw [inner_sum]
      calc
        _ ≤ ∑ j ∈ s, (w i * E * w j + if i = j then (D - E) * w i ^ 2 else 0) := by
          refine sum_le_sum fun j hj => ?_
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
          by_cases hij : i = j
          · subst j
            rw [ite_eq_left rfl]
            refine (mul_le_mul_of_nonneg_left (hd i hi) (mul_nonneg (hw i hi) (hw i hi))).trans_eq ?_
            ring
          · rw [ite_eq_right hij, add_zero]
            refine (mul_le_mul_of_nonneg_left (he i hi j hj hij)
              (mul_nonneg (hw i hi) (hw j hj))).trans_eq ?_
            ring
        _ = _ := by simp [sum_add_distrib, ← mul_sum, hs, hi]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs]
      ring

end LagMix

/-! Schur bound after summing the signed kernel contributions over the sample. -/
namespace FoldedSchur
open Finset
variable {D I : Type*}

noncomputable def kernel (t : Finset D) (p : D → ℝ) (f : D → I → ℝ) (i j : I) : ℝ :=
  ∑ d ∈ t, p d * f d i * f d j

private theorem expand (t : Finset D) (s : Finset I) (p : D → ℝ) (f : D → I → ℝ) (m c : I → ℝ) :
    (∑ d ∈ t, p d * (∑ i ∈ s, m i * c i * f d i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, m i * m j * (kernel t p f i j * (c i * c j)) := by
  simp only [kernel, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun d _ => by ac_rfl

theorem schur {s : Finset I} {K : I → I → ℝ} {m : I → ℝ} {A : ℝ}
    (hs : ∀ i j, K i j = K j i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hr : ∀ i ∈ s, (∑ j ∈ s, m j * |K i j|) ≤ A) (c : I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, m i * m j * (K i j * (c i * c j))) ≤
      A * ∑ i ∈ s, m i * c i ^ 2 := by
  let R := fun i j => m i * c i ^ 2 * (m j * |K i j|)
  have hrow : (∑ i ∈ s, ∑ j ∈ s, R i j) ≤ A * ∑ i ∈ s, m i * c i ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold R
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i hi) (mul_nonneg (hm i hi) (sq_nonneg _))
  have pair (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      2 * (m i * m j * (K i j * (c i * c j))) ≤ R i j + R j i := by
    have h := le_abs_self (K i j * (c i * c j))
    rw [abs_mul, abs_mul] at h
    have hv := mul_nonneg (abs_nonneg (K i j)) (sq_nonneg (|c i| - |c j|))
    rw [sub_sq, sq_abs, sq_abs] at hv
    have haux : 2 * (K i j * (c i * c j)) ≤ |K i j| * (c i ^ 2 + c j ^ 2) := by
      linarith only [h, hv]
    unfold R
    rw [hs j i]
    linarith only [mul_le_mul_of_nonneg_left haux (mul_nonneg (hm i hi) (hm j hj))]
  have hsum := sum_le_sum fun i hi => sum_le_sum (pair i hi)
  have hflip : (∑ i ∈ s, ∑ j ∈ s, R j i) = ∑ i ∈ s, ∑ j ∈ s, R i j := sum_comm
  simp only [← mul_sum, sum_add_distrib, hflip] at hsum
  linarith only [hsum, hrow]

/-- Use a weighted absolute row bound on the kernel after summing over samples. -/
theorem folded {t : Finset D} {s : Finset I} {p : D → ℝ} {f : D → I → ℝ}
    {m : I → ℝ} {A : ℝ} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hr : ∀ i ∈ s, (∑ j ∈ s, m j * |kernel t p f i j|) ≤ A) (c : I → ℝ) :
    (∑ d ∈ t, p d * (∑ i ∈ s, m i * c i * f d i) ^ 2) ≤
      A * ∑ i ∈ s, m i * c i ^ 2 := by
  rw [expand]
  exact schur (fun i j => sum_congr rfl fun d _ => by ac_rfl) hm hr c

end FoldedSchur

/-! Dual and Gram bounds for a weighted residual family. -/
namespace ResidualFrame
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset I} {p : I → ℝ} {r : I → E} {ε : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ x : E, (∑ i ∈ s, p i * ⟪x, r i⟫ ^ 2) ≤ ε * ‖x‖ ^ 2)
include hp hf

/-- Convert a uniform directional estimate to a bound for every weighted linear combination. -/
theorem synthesis (c : I → ℝ) (hε : 0 ≤ ε) :
    ‖∑ i ∈ s, (p i * c i) • r i‖ ^ 2 ≤ ε * ∑ i ∈ s, p i * c i ^ 2 := by
  let y := ∑ i ∈ s, (p i * c i) • r i
  let C := ∑ i ∈ s, p i * c i ^ 2
  have hC : 0 ≤ C := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have he : ‖y‖ ^ 2 = ∑ i ∈ s, p i * c i * ⟪y, r i⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_sum _ _ _).trans (sum_congr rfl fun i _ => real_inner_smul_right _ _ _)
  have hsq : (‖y‖ ^ 2) ^ 2 ≤ C * (ε * ‖y‖ ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf y) hC)
    rw [he]
    unfold C
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
      (fun i _ => by apply le_of_eq; ring)
  change ‖y‖ ^ 2 ≤ ε * C
  rcases (sq_nonneg ‖y‖).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hε hC
  apply le_of_mul_le_mul_right _ h
  rw [sq (‖y‖ ^ 2), ← mul_assoc, mul_comm C ε] at hsq
  exact hsq

/-- Bound the weighted square sum of the residual Gram entries. -/
theorem gram :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ⟪r i, r j⟫ ^ 2) ≤
      ε * ∑ i ∈ s, p i * ‖r i‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hf (r i)) (hp i hi)

end ResidualFrame

/-! Energy of grouped vectors and the exact loss from centering the group sums. -/
namespace OrbitEnergy
open Finset
open scoped RealInnerProductSpace

variable {I R E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem centered (t : Finset R) (Y : R → E) (μ : E)
    (hm : ∑ r ∈ t, Y r = (t.card : ℝ) • μ) :
    (∑ r ∈ t, ‖Y r - μ‖ ^ 2) =
      (∑ r ∈ t, ‖Y r‖ ^ 2) - (t.card : ℝ) * ‖μ‖ ^ 2 := by
  have term (r : R) : ‖Y r - μ‖ ^ 2 = ‖Y r‖ ^ 2 - 2 * ⟪Y r, μ⟫ + ‖μ‖ ^ 2 := by
    rw [norm_sub_sq_real]
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hm,
    real_inner_smul_left, real_inner_self_eq_norm_sq, sum_const, nsmul_eq_mul]
  ring

variable [DecidableEq R] {s : Finset I} {t : Finset R} {f : I → R}

omit [InnerProductSpace ℝ E] in
theorem energy (Z : I → E) (cover : ∀ i ∈ s, f i ∈ t) {K : ℕ} (hk : t.card ≤ K) :
    ‖∑ i ∈ s, Z i‖ ^ 2 ≤ (K : ℝ) * ∑ r ∈ t, ‖∑ i ∈ s with f i = r, Z i‖ ^ 2 := by
  rw [← sum_fiberwise_of_maps_to cover Z]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (sum_nonneg fun _ _ => sq_nonneg _))
  simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ))
    (fun r => ‖∑ i ∈ s with f i = r, Z i‖)

/-- Identify the precise energy lost by subtracting the mean of the group sums. -/
theorem centered_groups (Z : I → E) (cover : ∀ i ∈ s, f i ∈ t) :
    let μ := (t.card : ℝ)⁻¹ • (∑ i ∈ s, Z i)
    (∑ r ∈ t, ‖(∑ i ∈ s with f i = r, Z i) - μ‖ ^ 2) =
      (∑ r ∈ t, ‖∑ i ∈ s with f i = r, Z i‖ ^ 2) - (t.card : ℝ) * ‖μ‖ ^ 2 := by
  intro μ
  apply centered t (fun r => ∑ i ∈ s with f i = r, Z i) μ
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  have hn : (t.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast card_pos.mpr ht)
  unfold μ
  rw [sum_fiberwise_of_maps_to cover Z, smul_smul, mul_inv_cancel₀ hn, one_smul]

end OrbitEnergy

/-! Weighted coverage of a union selected by a different mass. -/
namespace TubeBudget
open Finset

variable {I J : Type*} (s : Finset I) (t : Finset J) (R : I → J → Prop)
  [∀ i j, Decidable (R i j)]

noncomputable def heavy (E : I → ℝ) (threshold : ℝ) : Finset J :=
  t.filter fun j => threshold < ∑ i ∈ s with R i j, E i

theorem incidence (f : I → ℝ) :
    (∑ j ∈ t, ∑ i ∈ s with R i j, f i) =
      ∑ i ∈ s, ((t.filter (R i)).card : ℝ) * f i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem heavy_count (E : I → ℝ) (threshold : ℝ) {k : ℕ}
    (hE : ∀ i ∈ s, 0 ≤ E i) (hk : ∀ i ∈ s, (t.filter (R i)).card ≤ k) :
    threshold * (heavy s t R E threshold).card ≤ (k : ℝ) * ∑ i ∈ s, E i := by
  let T := heavy s t R E threshold
  calc
    _ = ∑ _j ∈ T, threshold := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ T, ∑ i ∈ s with R i j, E i :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
    _ ≤ _ := by
      rw [incidence, mul_sum]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hE i hi)
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter (R i)
        (filter_subset _ _))).trans (hk i hi))

variable [DecidableEq I]

theorem coverage (f : I → ℝ) {cap : ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hcap : ∀ j ∈ t, (∑ i ∈ s with R i j, f i) ≤ cap) :
    (∑ i ∈ t.biUnion (fun j => s.filter (fun i => R i j)), f i) ≤ t.card * cap := by
  let U := t.biUnion (fun j => s.filter (fun i => R i j))
  have hs : U ⊆ s := biUnion_subset_iff_forall_subset.mpr fun _ _ => filter_subset _ _
  calc
    _ ≤ ∑ i ∈ U, ((t.filter (R i)).card : ℝ) * f i := by
      refine sum_le_sum fun i hi => le_mul_of_one_le_left (hf i (hs hi)) ?_
      obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
      exact_mod_cast (card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, (mem_filter.mp hij).2⟩⟩ :
        0 < (t.filter (R i)).card)
    _ ≤ ∑ i ∈ s, ((t.filter (R i)).card : ℝ) * f i :=
      sum_le_sum_of_subset_of_nonneg hs fun i hi _ => mul_nonneg (Nat.cast_nonneg _) (hf i hi)
    _ ≤ _ := by
      rw [← incidence, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hcap

/-- Bound the mass covered by cells selected with a different nonnegative weight. -/
theorem budget (E f : I → ℝ) {threshold cap : ℝ} {k : ℕ}
    (hE : ∀ i ∈ s, 0 ≤ E i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hk : ∀ i ∈ s, (t.filter (R i)).card ≤ k)
    (hcap : ∀ j ∈ t, (∑ i ∈ s with R i j, f i) ≤ cap)
    (hth : 0 ≤ threshold) (hc : 0 ≤ cap) :
    threshold * (∑ i ∈ (heavy s t R E threshold).biUnion
      (fun j => s.filter (fun i => R i j)), f i) ≤ cap * k * ∑ i ∈ s, E i := by
  have h := coverage s (heavy s t R E threshold) R f hf
    (fun j hj => hcap j (mem_filter.mp hj).1)
  refine (mul_le_mul_of_nonneg_left h hth).trans ?_
  rw [← mul_assoc, mul_comm _ cap, mul_assoc cap]
  exact mul_le_mul_of_nonneg_left (heavy_count s t R E threshold hE hk) hc

end TubeBudget

/-! Counting surviving indices using only scalar energy identities. -/
namespace TwistEscape
open Finset

variable {I : Type*} [DecidableEq I] (s E : Finset I)

noncomputable def good (r : I → ℝ) (τ : ℝ) : Finset I :=
  (s \ E).filter fun i => τ ≤ r i

variable (y r p : I → ℝ) {B C D τ : ℝ}
    (hE : E ⊆ s) (hB : B ≤ ∑ i ∈ s, y i)
    (hC : ∀ i ∈ s, y i ≤ C) (hD : ∑ i ∈ s, p i ≤ D)
    (hp : ∀ i ∈ s, 0 ≤ p i) (he : ∀ i ∈ s, y i = r i + p i)

include hE hB hC hD hp he

/-- Count survivors while charging the threshold only on retained failures. -/
theorem sharp (τ : ℝ) :
    B ≤ D + (E.card : ℝ) * C +
      (((s \ E) \ good s E r τ).card : ℝ) * τ + ((good s E r τ).card : ℝ) * C := by
  let g := good s E r τ
  have hg : g ⊆ s \ E := filter_subset _ _
  have hs : s \ E ⊆ s := sdiff_subset
  have hr (i : I) (hi : i ∈ s) : r i ≤ C := by
    linarith only [he i hi, hp i hi, hC i hi]
  have ht : B ≤ (∑ i ∈ s, r i) + D := by
    refine hB.trans (le_trans ?_ (add_le_add le_rfl hD))
    rw [← sum_add_distrib]
    exact le_of_eq (sum_congr rfl he)
  have hb : ∑ i ∈ E, r i ≤ (E.card : ℝ) * C := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum
      (s := E) (f := r) (g := fun _ => C) (fun i hi => hr i (hE hi))
  have hu : ∑ i ∈ g, r i ≤ (g.card : ℝ) * C := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum
      (s := g) (f := r) (g := fun _ => C) (fun i hi => hr i (hs (hg hi)))
  have hl : ∑ i ∈ (s \ E) \ g, r i ≤ (((s \ E) \ g).card : ℝ) * τ := by
    suffices h : (∑ i ∈ (s \ E) \ g, r i) ≤ ∑ _i ∈ (s \ E) \ g, τ by
      simpa only [sum_const, nsmul_eq_mul] using h
    refine sum_le_sum fun i hi => ?_
    obtain ⟨his, hn⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun hk => hn (mem_filter.mpr ⟨his, hk⟩)
  rw [← sum_sdiff hE, ← sum_sdiff hg] at ht
  change B ≤ D + (E.card : ℝ) * C + (((s \ E) \ g).card : ℝ) * τ + (g.card : ℝ) * C
  linarith only [ht, hb, hu, hl]

theorem bound (hτ : 0 ≤ τ) :
    B ≤ D + (E.card : ℝ) * C + (s.card : ℝ) * τ + ((good s E r τ).card : ℝ) * C := by
  refine (sharp s E y r p hE hB hC hD hp he τ).trans ?_
  have hs : (s \ E) \ good s E r τ ⊆ s := sdiff_subset.trans sdiff_subset
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hτ)) le_rfl

end TwistEscape

/-! Double counting good row-label pairs. -/
namespace ManyLabels
open Finset
open scoped Classical
variable {I J : Type*}

private theorem card_as_sum (u : Finset I) (P : I → Prop) :
    ((u.filter P).card : ℝ) = ∑ i ∈ u, if P i then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem count (s : Finset I) (t : Finset J) (Good : I → J → Prop) :
    (∑ i ∈ s, ((t.filter (Good i)).card : ℝ)) =
      ∑ j ∈ t, ((s.filter (fun i => Good i j)).card : ℝ) := by
  simp only [card_as_sum]
  rw [sum_comm]

/-- Turn a density lower bound in every row into a count of labels present in many rows. -/
theorem many {s : Finset I} {t : Finset J} {Good : I → J → Prop} {δ : ℝ}
    (hs : s.Nonempty) (hd : 0 ≤ δ)
    (h : ∀ i ∈ s, 2 * δ * (t.card : ℝ) ≤ ((t.filter (Good i)).card : ℝ)) :
    δ * (t.card : ℝ) ≤
      ((t.filter (fun j => δ * (s.card : ℝ) ≤ ((s.filter (fun i => Good i j)).card : ℝ))).card : ℝ) := by
  let n := fun j => ((s.filter (fun i => Good i j)).card : ℝ)
  let P := fun j => δ * (s.card : ℝ) ≤ n j
  have hl : (s.card : ℝ) * (2 * δ * t.card) ≤ ∑ j ∈ t, n j := by
    have hsum := sum_le_sum h
    rw [sum_const, nsmul_eq_mul, count] at hsum
    exact hsum
  have hu : (∑ j ∈ t, n j) ≤ (t.card : ℝ) * (δ * s.card) +
      ((t.filter P).card : ℝ) * s.card := by
    calc
      _ ≤ ∑ j ∈ t, (δ * (s.card : ℝ) + if P j then (s.card : ℝ) else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : P j
        · rw [ite_eq_left hj]
          exact (Nat.cast_le.mpr (card_filter_le s (fun i => Good i j))).trans
            (le_add_of_nonneg_left (mul_nonneg hd (Nat.cast_nonneg _)))
        rw [ite_eq_right hj, add_zero]
        exact le_of_not_ge hj
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
  have hs0 : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  change δ * (t.card : ℝ) ≤ ((t.filter P).card : ℝ)
  apply le_of_mul_le_mul_right _ hs0
  linarith only [hl, hu]

end ManyLabels

end GoldbachCircleToolkit.SharedResidualResponse
