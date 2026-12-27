/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
Transport complex product defects along paths and over the Boolean lattice. A change of local weights costs an explicit product, even for vanishing factors.
-/
namespace GoldbachCircleToolkit.SubsetDefectTransport

/-! Propagation of multiplicative defects along finite paths. No division is used. -/
namespace PathDefect
open Finset

/-- The suffix starts after the defective edge. Factors may vanish. -/
theorem telescope (n : ℕ) (f u : ℕ → ℂ) :
    f n - f 0 * (∏ k ∈ range n, u k) =
      ∑ k ∈ range n, (f (k + 1) - f k * u k) * ∏ j ∈ Ico (k + 1) n, u j := by
  let v (k : ℕ) := f k * ∏ j ∈ Ico k n, u j
  calc
    _ = v n - v 0 := by simp [v]
    _ = ∑ k ∈ range n, (v (k + 1) - v k) := (sum_range_sub v n).symm
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      unfold v
      rw [prod_eq_prod_Ico_succ_bot (mem_range.mp hk) u, sub_mul, mul_assoc]

theorem norm_le (n : ℕ) (f u : ℕ → ℂ) (hu : ∀ k < n, ‖u k‖ ≤ 1) :
    ‖f n - f 0 * (∏ k ∈ range n, u k)‖ ≤
      ∑ k ∈ range n, ‖f (k + 1) - f k * u k‖ := by
  rw [telescope]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hu j (mem_Ico.mp hj).2)

/-- For contractive increments, bound the squared endpoint error by path length times the sum of squared local errors. -/
theorem norm_sq_le (n : ℕ) (f u : ℕ → ℂ) (hu : ∀ k < n, ‖u k‖ ≤ 1) :
    ‖f n - f 0 * (∏ k ∈ range n, u k)‖ ^ 2 ≤
      n * ∑ k ∈ range n, ‖f (k + 1) - f k * u k‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le n f u hu) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ))
    (fun k => ‖f (k + 1) - f k * u k‖)

/-- Each path keeps its own length, including paths of length zero. -/
theorem weighted_sq {I : Type*} [Fintype I] (n : I → ℕ) (f u : I → ℕ → ℂ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ∀ k < n i, ‖u i k‖ ≤ 1) :
    (∑ i, w i * ‖f i (n i) - f i 0 * (∏ k ∈ range (n i), u i k)‖ ^ 2) ≤
      ∑ i, w i * n i * ∑ k ∈ range (n i), ‖f i (k + 1) - f i k * u i k‖ ^ 2 := by
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sq_le (n i) (f i) (u i) (hu i)) (hw i)

end PathDefect

/-! Path products of measured unit transports and exact additive labels. -/
namespace CycleLift
open Finset
open scoped ComplexConjugate

/-- Only values on the path are constrained. To test fourth powers of
calibrations, use those powers as c. The path may revisit a vertex. -/
theorem path_bound (n : ℕ) (c u : ℕ → ℂ) (h : ℕ → ℝ)
    (hc : ∀ k ≤ n, ‖c k‖ = 1) (hu : ∀ k < n, ‖u k‖ = 1)
    (he : ∀ k < n, ‖u k - c k * conj (c (k + 1))‖ ≤ h k) :
    ‖(∏ k ∈ range n, u k) - c 0 * conj (c n)‖ ≤ ∑ k ∈ range n, h k := by
  induction n with
  | zero => simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc 0 le_rfl]
  | succ n ih =>
    have hn := hc n (Nat.le_succ n)
    have h0 := hc 0 (Nat.zero_le _)
    have hprev := ih (fun k hk => hc k (hk.trans (Nat.le_succ _)))
      (fun k hk => hu k (Nat.lt_succ_of_lt hk)) (fun k hk => he k (Nat.lt_succ_of_lt hk))
    have hcancel : conj (c n) * c n = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    have hstep : c 0 * conj (c n) * (c n * conj (c (n + 1))) =
        c 0 * conj (c (n + 1)) := by
      rw [← mul_assoc, mul_assoc (c 0), hcancel, mul_one]
    rw [prod_range_succ, sum_range_succ]
    have hid : (∏ k ∈ range n, u k) * u n - c 0 * conj (c (n + 1)) =
        ((∏ k ∈ range n, u k) - c 0 * conj (c n)) * u n +
        c 0 * conj (c n) * (u n - c n * conj (c (n + 1))) := by
      rw [sub_mul, mul_sub, hstep, sub_add_sub_cancel]
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hu n (Nat.lt_succ_self _), mul_one]
      exact hprev
    · rw [norm_mul, norm_mul, Complex.norm_conj, h0, hn, one_mul, one_mul]
      exact he n (Nat.lt_succ_self _)

/-- On a closed path the product must be within the sum of local errors of one. -/
theorem cycle_bound (n : ℕ) (c u : ℕ → ℂ) (h : ℕ → ℝ)
    (hc : ∀ k ≤ n, ‖c k‖ = 1) (hu : ∀ k < n, ‖u k‖ = 1)
    (he : ∀ k < n, ‖u k - c k * conj (c (k + 1))‖ ≤ h k) (hclosed : c n = c 0) :
    ‖1 - ∏ k ∈ range n, u k‖ ≤ ∑ k ∈ range n, h k := by
  have hp := path_bound n c u h hc hu he
  rw [hclosed, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc 0 (Nat.zero_le _),
    one_pow, Complex.ofReal_one, norm_sub_rev] at hp
  exact hp

/-- A common choice of oriented labels on the edges is required.
The root spokes are given for all vertices, even when the tested edge
set is sparse. Taking G = ZMod 4 gives the four-valued potential. -/
theorem root_triangles {I G : Type*} [AddCommGroup G] (o : I)
    (edge : I → I → Prop) (E : I → I → G)
    (hrev : ∀ i, E o i = -E i o)
    (htri : ∀ i j, edge i j → E i j + E j o + E o i = 0) :
    ∃ p : I → G, p o = 0 ∧ ∀ i j, edge i j → E i j = p i - p j := by
  refine ⟨fun i => E i o - E o o, sub_self _, ?_⟩
  intro i j hij
  have he := htri i j hij
  rw [hrev, ← sub_eq_add_neg, sub_eq_zero] at he
  calc
    _ = E i o - E j o := eq_sub_of_add_eq he
    _ = _ := (sub_sub_sub_cancel_right _ _ _).symm

end CycleLift

/-! Subset convolution on distinct positions, with exact change of base weight. -/
namespace SubsetDefect
open Finset

variable {ι : Type*} [DecidableEq ι] (f g : ι → ℂ) (H : Finset ι → ℂ)

noncomputable def shift (S : Finset ι) : ℂ :=
  ∑ T ∈ S.powerset, H T * ∏ p ∈ S \ T, f p

noncomputable def defect (S : Finset ι) : ℂ := shift (-f) H S

theorem shift_insert {p : ι} {S : Finset ι} (hp : p ∉ S) :
    shift f H (insert p S) = f p * shift f H S + shift f (fun T => H (insert p T)) S := by
  unfold shift
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have ht : p ∉ T := fun h => hp (mem_powerset.mp hT h)
    rw [insert_sdiff_of_notMem S ht, prod_insert (fun h => hp (mem_sdiff.mp h).1)]
    ac_rfl
  · exact sum_congr rfl fun T _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem hp]

/-- Adding two base weights composes the corresponding subset convolution operators. -/
theorem shift_comp (S : Finset ι) :
    shift g (shift f H) S = shift (f + g) H S := by
  induction S using Finset.induction_on generalizing H with
  | empty => simp [shift]
  | @insert p S hp ih =>
    have he : shift g (fun T => shift f H (insert p T)) S =
        f p * shift g (shift f H) S +
          shift g (shift f (fun U => H (insert p U))) S := by
      unfold shift
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have ht : p ∉ T := fun h => hp (mem_powerset.mp hT h)
      have hh := shift_insert f H ht
      unfold shift at hh
      dsimp only
      rw [hh, add_mul, mul_assoc]
    rw [shift_insert g _ hp, he, ih, ih, shift_insert (f + g) _ hp, Pi.add_apply]
    ring

theorem shift_zero (S : Finset ι) : shift 0 H S = H S := by
  induction S using Finset.induction_on generalizing H with
  | empty => simp [shift]
  | @insert p S hp ih => rw [shift_insert _ _ hp, Pi.zero_apply, zero_mul, zero_add, ih]

/-- Reconstruct a profile from its defects and the reference weights on the complementary coordinates. -/
theorem inversion (S : Finset ι) :
    H S = ∑ T ∈ S.powerset, defect f H T * ∏ p ∈ S \ T, f p := by
  change H S = shift f (shift (-f) H) S
  rw [shift_comp, neg_add_cancel, shift_zero]

/-- Transport all mixed defects to a new reference weight by convolution with the pointwise difference. -/
theorem change_weight (S : Finset ι) :
    defect g H S = ∑ T ∈ S.powerset, defect f H T * ∏ p ∈ S \ T, (f p - g p) := by
  change shift (-g) H S = shift (f - g) (shift (-f) H) S
  rw [shift_comp, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]

/-- Absorb a perturbation of the reference into each coordinate of a product majorant. -/
theorem change_bound (S : Finset ι) (ε : ι → ℝ) (C : ℝ)
    (h : ∀ T ⊆ S, ‖defect f H T‖ ≤ C * ∏ p ∈ T, ε p) :
    ‖defect g H S‖ ≤ C * ∏ p ∈ S, (ε p + ‖f p - g p‖) := by
  rw [change_weight f g H, Finset.prod_add ε (fun p => ‖f p - g p‖), mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun T hT => ?_)
  rw [norm_mul, norm_prod, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h T (mem_powerset.mp hT))
    (prod_nonneg fun _ _ => norm_nonneg _)

end SubsetDefect

/-! Finite subset transforms with complex local weights. -/
namespace SubsetTransform
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Reindex a nested subset sum by its inner set and the remaining free labels. -/
theorem swap (P : Finset ι) (F : Finset ι → Finset ι → ℂ) :
    (∑ S ∈ P.powerset, ∑ T ∈ S.powerset, F S T) =
      ∑ T ∈ P.powerset, ∑ U ∈ (P \ T).powerset, F (U ∪ T) T := by
  calc
    _ = ∑ S ∈ P.powerset, ∑ T ∈ P.powerset with T ⊆ S, F S T := by
      refine sum_congr rfl fun S hS => ?_
      have he : P.powerset.filter (fun T => T ⊆ S) = S.powerset := by
        ext T
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun ht => ⟨ht.trans (mem_powerset.mp hS), ht⟩⟩
      rw [he]
    _ = ∑ T ∈ P.powerset, ∑ S ∈ P.powerset with T ⊆ S, F S T := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun T hT => ?_
      symm
      refine sum_nbij' (fun U => U ∪ T) (fun S => S \ T) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro U hU
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
          ((mem_powerset.mp hU).trans sdiff_subset) (mem_powerset.mp hT)), subset_union_right⟩
      · intro S hS
        exact mem_powerset.mpr fun i hi => mem_sdiff.mpr
          ⟨(mem_powerset.mp (mem_filter.mp hS).1) (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
      · intro U hU
        exact union_sdiff_cancel_right (Disjoint.mono_left (mem_powerset.mp hU) sdiff_disjoint)
      · intro S hS
        exact sdiff_union_of_subset (mem_filter.mp hS).2

/-- No division by local factors, even when some of them vanish. -/
theorem transform (P : Finset ι) (w a : ι → ℂ) (C : Finset ι → ℂ) :
    (∑ S ∈ P.powerset, (∏ p ∈ S, w p) *
      ∑ T ∈ S.powerset, C T * ∏ p ∈ S \ T, a p) =
      ∑ T ∈ P.powerset, C T * (∏ p ∈ T, w p) * ∏ p ∈ P \ T, (1 + w p * a p) := by
  simp only [mul_sum]
  rw [swap P (fun S T => (∏ p ∈ S, w p) * (C T * ∏ p ∈ S \ T, a p))]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_one_add, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have hd : Disjoint U T := Disjoint.mono_left (mem_powerset.mp hU) sdiff_disjoint
  rw [prod_union hd, union_sdiff_cancel_right hd, prod_mul_distrib]
  ac_rfl

/-- The absolute estimate keeps the phase cancellation inside each local factor. -/
theorem norm_le (P : Finset ι) (w a : ι → ℂ) (C : Finset ι → ℂ) :
    ‖∑ S ∈ P.powerset, (∏ p ∈ S, w p) *
      ∑ T ∈ S.powerset, C T * ∏ p ∈ S \ T, a p‖ ≤
      ∑ T ∈ P.powerset, ‖C T‖ * (∏ p ∈ T, ‖w p‖) * ∏ p ∈ P \ T, ‖1 + w p * a p‖ := by
  rw [transform]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_prod]

end SubsetTransform

/-! Mixed defects vanish at isolated positions of a conflict relation. -/
namespace ConflictDefect
open Finset SubsetDefect

variable {ι : Type*} [DecidableEq ι] (f : ι → ℂ) {S : Finset ι} {i : ι}

/-- An exact multiplicative factor kills the mixed defect on every set where it splits off. -/
theorem factor_zero (H : Finset ι → ℂ) (hi : i ∈ S)
    (h : ∀ T ⊆ S.erase i, H (insert i T) = f i * H T) :
    defect f H S = 0 := by
  have he : shift (-f) (fun T => H (insert i T)) (S.erase i) =
      f i * shift (-f) H (S.erase i) := by
    unfold shift
    rw [mul_sum]
    exact sum_congr rfl fun T ht => by dsimp only; rw [h T (mem_powerset.mp ht), mul_assoc]
  unfold defect
  rw [← insert_erase hi, shift_insert _ _ (notMem_erase i S), he, Pi.neg_apply,
    neg_mul, neg_add_cancel]

variable (R : ι → ι → Prop)

omit [DecidableEq ι] in
def admissible (S : Finset ι) : Prop :=
  (S : Set ι).Pairwise (fun i j => ¬ R i j)

open scoped Classical in
noncomputable def masked (S : Finset ι) : ℂ :=
  if admissible R S then ∏ j ∈ S, f j else 0

theorem isolated_factor (h : ∀ j ∈ S.erase i, ¬ R i j ∧ ¬ R j i)
    (T : Finset ι) (ht : T ⊆ S.erase i) :
    masked f R (insert i T) = f i * masked f R T := by
  have hn : i ∉ T := fun he => notMem_erase i S (ht he)
  have he : admissible R (insert i T) ↔ admissible R T := by
    unfold admissible
    rw [coe_insert, Set.pairwise_insert_of_notMem (show i ∉ (T : Set ι) from hn)]
    exact ⟨And.left, fun ht' => ⟨ht', fun j hj => h j (ht hj)⟩⟩
  unfold masked
  rw [prod_insert hn]
  by_cases ha : admissible R T
  · rw [ite_eq_left (he.mpr ha), ite_eq_left ha]
  · rw [ite_eq_right (mt he.mp ha), ite_eq_right ha, mul_zero]

/-- A vertex with no incident conflict in either direction forces a zero defect. -/
theorem isolated_zero (hi : i ∈ S) (h : ∀ j ∈ S.erase i, ¬ R i j ∧ ¬ R j i) :
    defect f (masked f R) S = 0 :=
  factor_zero f _ hi (isolated_factor f R h)

/-- A contractive local weight gives the crude power-of-two bound on a conflict mask. -/
theorem defect_bound (S : Finset ι) (hf : ∀ j ∈ S, ‖f j‖ ≤ 1) :
    ‖defect f (masked f R) S‖ ≤ (2 : ℝ) ^ S.card := by
  have ht : ∀ T ⊆ S, ‖defect 0 (masked f R) T‖ ≤ 1 * ∏ _j ∈ T, (1 : ℝ) := by
    intro T hT
    rw [defect, neg_zero, shift_zero, prod_const_one, one_mul]
    unfold masked
    split
    · rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hf j (hT hj))
    · simp
  refine (change_bound 0 f (masked f R) S (fun _ => 1) 1 ht).trans ?_
  simp only [Pi.zero_apply, zero_sub, norm_neg, one_mul]
  rw [← prod_const]
  exact prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (norm_nonneg _))
    (fun j hj => (add_le_add le_rfl (hf j hj)).trans (by norm_num))

end ConflictDefect

/-! Exact transport of an arbitrary subset profile and weighted defect cost. -/
namespace TransportCost
open Finset SubsetDefect
variable {ι : Type*} [DecidableEq ι]

/-- Evaluate a weighted subset sum by charging defects and multiplying out all unused coordinates. -/
theorem transport (P : Finset ι) (w f : ι → ℂ) (H : Finset ι → ℂ) :
    (∑ S ∈ P.powerset, (∏ i ∈ S, w i) * H S) =
      ∑ T ∈ P.powerset, defect f H T * (∏ i ∈ T, w i) * ∏ i ∈ P \ T, (1 + w i * f i) := by
  rw [← SubsetTransform.transform]
  exact sum_congr rfl fun S _ => congrArg _ (inversion f H S)

noncomputable def cost (P : Finset ι) (x : ι → ℝ) (f : ι → ℂ) (H : Finset ι → ℂ) : ℝ :=
  ∑ T ∈ P.powerset, ‖defect f H T‖ * ∏ i ∈ T, x i

private theorem real_transform (P : Finset ι) (x a : ι → ℝ) (C : Finset ι → ℝ) :
    (∑ S ∈ P.powerset, (∏ p ∈ S, x p) *
      ∑ T ∈ S.powerset, C T * ∏ p ∈ S \ T, a p) =
      ∑ T ∈ P.powerset, C T * (∏ p ∈ T, x p) * ∏ p ∈ P \ T, (1 + x p * a p) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_add, Complex.ofReal_one]
  exact SubsetTransform.transform P (fun i => x i) (fun i => a i) (fun S => C S)

/-- Retain only the factors on the complement of each defect set. -/
theorem cost_complement (P : Finset ι) (x : ι → ℝ) (f g : ι → ℂ) (H : Finset ι → ℂ)
    (hx : ∀ i ∈ P, 0 ≤ x i) :
    cost P x g H ≤ ∑ T ∈ P.powerset, ‖defect f H T‖ * (∏ i ∈ T, x i) *
      ∏ i ∈ P \ T, (1 + x i * ‖f i - g i‖) := by
  rw [← real_transform P x (fun i => ‖f i - g i‖) (fun T => ‖defect f H T‖)]
  unfold cost
  refine sum_le_sum fun S hS => ?_
  rw [change_weight f g H S, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => hx i (mem_powerset.mp hS hi))
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_prod]

/-- For nonnegative prices, changing the reference increases the weighted sum of absolute defects by at most this product. -/
theorem cost_le (P : Finset ι) (x : ι → ℝ) (f g : ι → ℂ) (H : Finset ι → ℂ)
    (hx : ∀ i ∈ P, 0 ≤ x i) :
    cost P x g H ≤ cost P x f H * ∏ i ∈ P, (1 + x i * ‖f i - g i‖) := by
  refine (cost_complement P x f g H hx).trans ?_
  unfold cost
  rw [sum_mul]
  refine sum_le_sum fun T hT => ?_
  have h1 (i : ι) (hi : i ∈ P) : 1 ≤ 1 + x i * ‖f i - g i‖ :=
    le_add_of_nonneg_right (mul_nonneg (hx i hi) (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
    (prod_nonneg fun i hi => hx i (mem_powerset.mp hT hi)))
  exact prod_le_prod_of_subset_of_one_le₀ sdiff_subset
    (fun i hi => zero_le_one.trans (h1 i (mem_sdiff.mp hi).1)) (fun i hi _ => h1 i hi)

end TransportCost

end GoldbachCircleToolkit.SubsetDefectTransport
