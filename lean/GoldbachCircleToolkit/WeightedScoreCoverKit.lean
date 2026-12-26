/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Convert local correlation and subset budgets into simultaneous weighted covers and finite nets.
ExcessBudget.excess and ScoreGreedy.exists_cover produce a single cover.
CommonPacking.packing and OrbitNet.exists_net give a separate separation criterion.
-/

namespace GoldbachCircleToolkit.WeightedScoreCover

/-! A Bessel bound allowing a one-sided off-diagonal error. -/
namespace ScoreBudget
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Retain exactly the number of ordered off-diagonal terms. -/
theorem score_quadratic (s : Finset I) (A : E) (T : I → E) {δ : ℝ}
    (hA : ‖A‖ ≤ 1) (hT : ∀ i ∈ s, ‖T i‖ ^ 2 ≤ ⟪A, T i⟫)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪T i, T j⟫ ≤ δ) :
    (∑ i ∈ s, ⟪A, T i⟫) ^ 2 ≤ (∑ i ∈ s, ⟪A, T i⟫) +
      (s.card : ℝ) * (s.card - 1 : ℝ) * δ := by
  classical
  have hn : 0 ≤ ∑ i ∈ s, ⟪A, T i⟫ :=
    sum_nonneg fun i hi => (sq_nonneg _).trans (hT i hi)
  have hlo : ∑ i ∈ s, ⟪A, T i⟫ ≤ ‖∑ i ∈ s, T i‖ := by
    rw [← inner_sum]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  refine (pow_le_pow_left₀ hn hlo 2).trans ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ i ∈ s, (⟪A, T i⟫ + ((s.card : ℝ) - 1) * δ) := by
      refine sum_le_sum fun i hi => ?_
      rw [inner_sum]
      calc
        _ ≤ ∑ j ∈ s, (δ + if i = j then ⟪A, T i⟫ - δ else 0) := by
          refine sum_le_sum fun j hj => ?_
          by_cases hij : i = j
          · subst j
            rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
            linarith only [hT i hi]
          · rw [ite_eq_right hij, add_zero]
            exact hpair i hi j hj hij
        _ = _ := by
          simp [sum_add_distrib, hi]
          ring
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_assoc]

/-- Convert a one-sided pair bound into an additive error in the total score. -/
theorem score_budget (s : Finset I) (A : E) (T : I → E) {ε : ℝ}
    (hε : 0 ≤ ε) (hA : ‖A‖ ≤ 1) (hT : ∀ i ∈ s, ‖T i‖ ^ 2 ≤ ⟪A, T i⟫)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪T i, T j⟫ ≤ ε ^ 2) :
    ∑ i ∈ s, ⟪A, T i⟫ ≤ 1 + (s.card : ℝ) * ε := by
  have hn : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have h := score_quadratic s A T hA hT hpair
  by_contra! hc
  have hd : (s.card : ℝ) * ε < (∑ i ∈ s, ⟪A, T i⟫) - 1 := by linarith only [hc]
  have ht := pow_lt_pow_left₀ hd (mul_nonneg hn hε) (by decide : 2 ≠ 0)
  linarith only [ht, h, hd, mul_nonneg hn hε, mul_nonneg hn (sq_nonneg ε)]

end ScoreBudget

/-! A local Bessel bound from the off-diagonal squared Gram mass. -/
namespace LocalGram
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset I} {v : I → E} {D : ℝ}
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (hD : 0 ≤ D)
    (hg : (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else ⟪v i, v j⟫ ^ 2) ≤ D ^ 2)

include hv hD hg

theorem synthesis (a : I → ℝ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (1 + D) * ∑ i ∈ s, a i ^ 2 := by
  let g := fun p : I × I => if p.1 = p.2 then 0 else ⟪v p.1, v p.2⟫
  let b := fun p : I × I => a p.1 * a p.2
  let A := ∑ i ∈ s, a i ^ 2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hgg : ∑ p ∈ s ×ˢ s, g p ^ 2 ≤ D ^ 2 := by
    rw [sum_product]
    simpa only [g, ite_pow, zero_pow (by decide : 2 ≠ 0)] using hg
  have hbb : ∑ p ∈ s ×ˢ s, b p ^ 2 = A ^ 2 := by
    rw [sum_product, sq A]
    simp only [b, mul_pow, A, sum_mul, mul_sum]
    rw [sum_comm]
  have hcross : ∑ p ∈ s ×ˢ s, g p * b p ≤ D * A := by
    have hcs := sum_mul_sq_le_sq_mul_sq (s ×ˢ s) g b
    rw [hbb] at hcs
    have hsq := hcs.trans (mul_le_mul_of_nonneg_right hgg (sq_nonneg A))
    rw [← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg hD hA)
  rw [sum_product] at hcross
  rw [← real_inner_self_eq_norm_sq, sum_inner, add_mul, one_mul]
  refine le_trans ?_ (add_le_add le_rfl hcross)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [inner_sum]
  calc
    _ ≤ ∑ j ∈ s, ((if i = j then a i ^ 2 else 0) + g (i,j) * b (i,j)) := by
      refine sum_le_sum fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hij : i = j
      · subst j
        simp only [g, ↓reduceIte, zero_mul, add_zero, real_inner_self_eq_norm_sq]
        rw [← mul_assoc, ← sq]
        exact mul_le_of_le_one_right (sq_nonneg _)
          ((pow_le_pow_left₀ (norm_nonneg _) (hv i hi) 2).trans (one_pow _).le)
      · simp only [g, b, hij, ↓reduceIte, zero_add]
        exact le_of_eq (by ring)
    _ = _ := by simp [sum_add_distrib, hi]

/-- Bound the sum of squared projection scores using only the off-diagonal Gram energy. -/
theorem projection (x : E) :
    (∑ i ∈ s, ⟪v i, x⟫ ^ 2) ≤ (1 + D) * ‖x‖ ^ 2 := by
  let a := fun i => ⟪v i, x⟫
  let A := ∑ i ∈ s, a i ^ 2
  let y := ∑ i ∈ s, a i • v i
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have he : A = ⟪y, x⟫ := by simp only [A, y, sum_inner, real_inner_smul_left, a, sq]
  have hle : A ≤ ‖y‖ * ‖x‖ := he.le.trans (real_inner_le_norm _ _)
  have hsq := pow_le_pow_left₀ hA hle 2
  rw [mul_pow] at hsq
  have h : A ^ 2 ≤ (1 + D) * A * ‖x‖ ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_right (synthesis hv hD hg a) (sq_nonneg _))
  change A ≤ _
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (add_nonneg zero_le_one hD) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ h0
  linarith only [h]

end LocalGram

/-! Uniform subset bounds pay only for positive excess above the common threshold. -/
namespace ExcessBudget
open Finset

variable {I P : Type*}

/-- Uniform affine subset bounds pay for the full positive excess above the linear rate. -/
theorem excess (U : Finset I) (s : I → ℝ) {a e : ℝ}
    (h : ∀ t ⊆ U, ∑ i ∈ t, s i ≤ a + (t.card : ℝ) * e) :
    ∑ i ∈ U, max (s i - e) 0 ≤ a := by
  let T := U.filter fun i => e < s i
  have hT : T ⊆ U := filter_subset _ _
  calc
    _ = ∑ i ∈ T, max (s i - e) 0 := by
      refine (sum_subset hT ?_).symm
      intro i hi hn
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun he =>
        hn (mem_filter.mpr ⟨hi, he⟩)))
    _ = ∑ i ∈ T, (s i - e) :=
      sum_congr rfl fun _ hi => max_eq_left (sub_nonneg.mpr (mem_filter.mp hi).2.le)
    _ ≤ a := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_le_iff_le_add]
      exact h T hT

theorem selected (V : Finset P) (U : P → Finset I) (s : P → I → ℝ)
    (e : P → ℝ) (j : P → I) (hj : ∀ p ∈ V, j p ∈ U p) :
    (∑ p ∈ V, s p (j p)) ≤
      (∑ p ∈ V, ∑ i ∈ U p, max (s p i - e p) 0) + ∑ p ∈ V, e p := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => sub_le_iff_le_add.mp ?_
  exact (le_max_left _ _).trans
    (single_le_sum (f := fun i => max (s p i - e p) 0) (fun _ _ => le_max_right _ _) (hj p hp))

theorem selected_budget (V : Finset P) (U : P → Finset I) (s : P → I → ℝ)
    (a e : P → ℝ) (j : P → I) (hj : ∀ p ∈ V, j p ∈ U p)
    (h : ∀ p ∈ V, ∀ t ⊆ U p, ∑ i ∈ t, s p i ≤ a p + (t.card : ℝ) * e p) :
    (∑ p ∈ V, s p (j p)) ≤ (∑ p ∈ V, a p) + ∑ p ∈ V, e p :=
  (selected V U s e j hj).trans (add_le_add
    (sum_le_sum fun p hp => excess (U p) (s p) (h p hp)) le_rfl)

end ExcessBudget

/-! Greedy selection from an arbitrary family on a finite weighted domain. -/
namespace ScoreGreedy
open Finset

variable {U C : Type*} [DecidableEq U]

/-- Work on the part of each set inside the currently available domain. -/
theorem exists_restricted (D : Finset U) (E : C → Finset U) (w : U → ℝ)
    (hw : ∀ u ∈ D, 0 ≤ w u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset C, (s.card : ℝ) * δ ≤ ∑ u ∈ D, w u ∧
      ∀ c, (∑ u ∈ (D ∩ E c) \ s.biUnion E, w u) ≤ δ := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : ∀ c, (∑ u ∈ D ∩ E c, w u) ≤ δ
    · refine ⟨∅, ?_, ?_⟩
      · simpa using (sum_nonneg hw : 0 ≤ ∑ u ∈ D, w u)
      · simpa using h
    simp only [not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    have hpos := hδ.trans ha
    have hn : (D ∩ E a).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨v, hv⟩ := hn
    have hsub : D \ E a ⊂ D :=
      ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2⟩
    obtain ⟨s, hs, hr⟩ := ih _ hsub (fun u hu => hw u (mem_sdiff.mp hu).1)
    refine ⟨insert a s, ?_, ?_⟩
    · have hc : ((insert a s).card : ℝ) ≤ (s.card : ℝ) + 1 := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (card_insert_le a s)
      calc
        _ ≤ ((s.card : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hc hδ.le
        _ = δ + (s.card : ℝ) * δ := by rw [add_mul, one_mul, add_comm]
        _ ≤ (∑ u ∈ D ∩ E a, w u) + ∑ u ∈ D \ E a, w u := add_le_add ha.le hs
        _ = _ := sum_inter_add_sum_sdiff D (E a) w
    · intro c
      have he : (D ∩ E c) \ (insert a s).biUnion E = ((D \ E a) ∩ E c) \ s.biUnion E := by
        ext u
        simp only [biUnion_insert, mem_sdiff, mem_inter, mem_union, not_or]
        exact ⟨fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, h.2.2⟩,
          fun h => ⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2, h.2⟩⟩
      rw [he]
      exact hr c

/-- Each chosen index costs at least δ in previously uncovered weight. -/
theorem exists_cover (D : Finset U) (E : C → Finset U) (w : U → ℝ)
    (hw : ∀ u ∈ D, 0 ≤ w u) (hE : ∀ c, E c ⊆ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset C, (s.card : ℝ) * δ ≤ ∑ u ∈ D, w u ∧
      ∀ c, (∑ u ∈ E c \ s.biUnion E, w u) ≤ δ := by
  obtain ⟨s, hs, hr⟩ := exists_restricted D E w hw hδ
  exact ⟨s, hs, fun c => by simpa only [inter_eq_right.mpr (hE c)] using hr c⟩

end ScoreGreedy

/-! Packing real vectors with a common direction of large correlation. -/
namespace CommonPacking
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keep the diagonal correction for an arbitrary off-diagonal upper bound. -/
theorem packing_gap (s : Finset I) (A : E) (T : I → E) {η δ : ℝ}
    (hs : s.Nonempty) (hη : 0 ≤ η) (hA : ‖A‖ ≤ 1)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (hdir : ∀ i ∈ s, η ≤ ⟪A, T i⟫)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪T i, T j⟫ ≤ δ) :
    (s.card : ℝ) * (η ^ 2 - δ) ≤ 1 - δ := by
  classical
  have hn : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hlo : (s.card : ℝ) * η ≤ ‖∑ i ∈ s, T i‖ := by
    calc
      _ = ∑ _i ∈ s, η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ⟪A, ∑ i ∈ s, T i⟫ := by rw [inner_sum]; exact sum_le_sum hdir
      _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  have hhi : ‖∑ i ∈ s, T i‖ ^ 2 ≤ (s.card : ℝ) * (s.card * δ + (1 - δ)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [inner_sum]
    calc
      _ ≤ ∑ j ∈ s, (δ + if i = j then 1 - δ else 0) := by
        refine sum_le_sum fun j hj => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
          linarith only [pow_le_pow_left₀ (norm_nonneg _) (hT i hi) 2]
        · rw [ite_eq_right hij, add_zero]
          exact hpair i hi j hj hij
      _ = _ := by simp [sum_add_distrib, hi]
  apply le_of_mul_le_mul_left _ hn
  linarith only [(pow_le_pow_left₀ (mul_nonneg hn.le hη) hlo 2).trans hhi]

/-- The half-square threshold also covers an empty family. -/
theorem packing (s : Finset I) (A : E) (T : I → E) {η : ℝ}
    (hη : 0 < η) (hA : ‖A‖ ≤ 1)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (hdir : ∀ i ∈ s, η ≤ ⟪A, T i⟫)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪T i, T j⟫ ≤ η ^ 2 / 2) :
    (s.card : ℝ) * η ^ 2 ≤ 2 := by
  rcases s.eq_empty_or_nonempty with h | hs
  · simp [h]
  linarith only [packing_gap s A T hs hη.le hA hT hdir hpair, sq_nonneg η]

end CommonPacking

/-! A bound on finite packings gives a finite net even for an infinite ambient set. -/
namespace OrbitNet
open Finset

/-- Choose a largest separated set. Equality is allowed in the covering conclusion
so that no condition on the diagonal of the relation is needed. -/
theorem exists_net {X : Type*} {R : X → X → Prop} {N : ℕ}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hpack : ∀ s : Finset X, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) → s.card ≤ N) :
    ∃ t : Finset X, t.card ≤ N ∧ (∀ i ∈ t, ∀ j ∈ t, i ≠ j → R i j) ∧
      ∀ x : X, ∃ y ∈ t, x = y ∨ ¬ R x y := by
  classical
  let sep := fun s : Finset X => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j
  let P := fun k : ℕ => ∃ s : Finset X, sep s ∧ s.card = k
  have hzero : P 0 := ⟨∅, by simp [sep], card_empty⟩
  obtain ⟨t, ht, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hzero
  refine ⟨t, hpack t ht, ht, ?_⟩
  intro x
  by_contra h
  have hx : x ∉ t := fun hxt => h ⟨x, hxt, Or.inl rfl⟩
  have hrel : ∀ y ∈ t, R x y := fun y hy => by
    by_contra hn
    exact h ⟨y, hy, Or.inr hn⟩
  have hins : sep (insert x t) := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hit <;> rcases mem_insert.mp hj with rfl | hjt
    · exact (hij rfl).elim
    · exact hrel j hjt
    · exact hsymm (hrel i hit)
    · exact ht i hit j hjt hij
  have hmax : (insert x t).card ≤ Nat.findGreatest P N :=
    Nat.le_findGreatest (hpack _ hins) (show P _ from ⟨_, hins, rfl⟩)
  rw [card_insert_of_notMem hx, ← hcard] at hmax
  exact Nat.not_succ_le_self _ hmax

end OrbitNet

/-! Clipping at a multiple of the orbit weight, with a quadratic loss estimate. -/
namespace OrbitClip
open Finset

variable {K : Type*} {s : Finset K} {w a : K → ℝ} {L : ℝ}

/-- Completing the square gives a factor of four without sign restrictions. -/
theorem single_strong (w : K → ℝ) (L : ℝ) (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) :
    4 * L * (∑ i ∈ s, w i * (a i - min (a i) (L * w i))) ≤ 1 := by
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) ha
  intro i _
  rcases le_total (a i) (L * w i) with h | h
  · rw [min_eq_left h, sub_self, mul_zero, mul_zero]
    exact sq_nonneg _
  · rw [min_eq_right h]
    linarith only [sq_nonneg (a i - 2 * L * w i)]

theorem single (w : K → ℝ) (L : ℝ) (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) :
    L * (∑ i ∈ s, w i * (a i - min (a i) (L * w i))) ≤ 1 := by
  linarith only [single_strong w L ha]

/-- The pair loss is a difference of squares. Only the weights need a sign. -/
theorem pair_strong (hw : ∀ i ∈ s, 0 ≤ w i) (hL : 0 < L)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) (hw2 : ∑ i ∈ s, w i ^ 2 ≤ 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * a j -
      min (a i) (L * w i) * min (a j) (L * w j))) ≤ 1 / (2 * L) := by
  let c := fun i => min (a i) (L * w i)
  let A := ∑ i ∈ s, w i * a i
  let C := ∑ i ∈ s, w i * c i
  have hAC : C ≤ A :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi)
  have hA : A ≤ 1 := by
    have hsq : A ^ 2 ≤ 1 := (sum_mul_sq_le_sq_mul_sq s w a).trans
      ((mul_le_mul_of_nonneg_right hw2 (sum_nonneg fun _ _ => sq_nonneg _)).trans
        ((one_mul _).le.trans ha))
    linarith only [hsq, sq_nonneg (A - 1)]
  have hdist : 4 * L * (A - C) ≤ 1 := by
    simpa only [mul_sub, sum_sub_distrib] using single_strong w L ha
  have hsum (x : K → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i * x j)) = (∑ i ∈ s, w i * x i) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [mul_sub, sum_sub_distrib, hsum]
  change A ^ 2 - C ^ 2 ≤ _
  rw [sq_sub_sq]
  refine le_trans (mul_le_mul_of_nonneg_right (show A + C ≤ 2 by linarith only [hA, hAC])
    (sub_nonneg.mpr hAC)) ?_
  rw [le_div_iff₀ (mul_pos zero_lt_two hL)]
  linarith only [hdist]

theorem pair (hw : ∀ i ∈ s, 0 ≤ w i) (hL : 0 < L)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) (hw2 : ∑ i ∈ s, w i ^ 2 ≤ 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * a j -
      min (a i) (L * w i) * min (a j) (L * w j))) ≤ 2 / L := by
  refine (pair_strong hw hL ha hw2).trans ?_
  rw [div_le_div_iff₀ (mul_pos zero_lt_two hL) hL]
  linarith only [hL]

end OrbitClip

/-! A weighted star in a directed relation, with optional removal of loops. -/
namespace ExchangeGraph
open Finset

variable {I : Type*} [Fintype I] (π : I → ℝ) (a : I → I → ℝ)
    (good : I → I → Prop) [DecidableRel good] {κ : ℝ}
    (hp : ∀ i, 0 ≤ π i) (hn : ∑ i, π i = 1)
    (ha : ∀ i j, a i j ≤ π i * π j)

include hp hn ha in
theorem star :
    ∃ i, (∑ j, ∑ k with good j k, a j k) ≤ ∑ k with good i k, π k := by
  have hne : (univ : Finset I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hn
    exact zero_ne_one hn
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => ∑ k with good j k, π k) hne
  refine ⟨i, ?_⟩
  calc
    _ ≤ ∑ j, π j * ∑ k with good i k, π k := by
      refine sum_le_sum fun j hj => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi j hj) (hp j))
      rw [mul_sum]
      exact sum_le_sum fun k _ => ha j k
    _ = _ := by rw [← sum_mul, hn, one_mul]

include hp hn ha in
theorem star_of_bad (ht : κ ≤ ∑ i, ∑ j, a i j)
    (hb : ∑ i, ∑ j with ¬ good i j, a i j ≤ κ / 2) :
    ∃ i, κ / 2 ≤ ∑ j with good i j, π j := by
  obtain ⟨i, hi⟩ := star π a good hp hn ha
  have he : (∑ i, ∑ j with good i j, a i j) + (∑ i, ∑ j with ¬ good i j, a i j) =
      ∑ i, ∑ j, a i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_filter_add_sum_filter_not univ (good j) (a j)
  exact ⟨i, by linarith only [hi, he, ht, hb]⟩

include hp hn ha in
/-- Extract a weighted star after accounting separately for diagonal mass. -/
theorem star_off_diag [DecidableEq I] (ht : κ ≤ ∑ i, ∑ j, a i j)
    (hb : ∑ i, ∑ j with ¬ good i j, a i j ≤ κ / 2) :
    ∃ i, κ / 2 - (∑ j, π j ^ 2) ≤ ∑ j with good i j ∧ i ≠ j, π j := by
  obtain ⟨i, hi⟩ := star π a (fun j k => good j k ∧ j ≠ k) hp hn ha
  have he : (∑ j, ∑ k, a j k) ≤ (∑ j, ∑ k with good j k ∧ j ≠ k, a j k) +
      (∑ j, ∑ k with ¬ good j k, a j k) + ∑ j, π j ^ 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (good j) (a j)]
    have hr : (∑ k with good j k, a j k) ≤
        (∑ k with good j k ∧ j ≠ k, a j k) + π j ^ 2 := by
      rw [sum_filter, sum_filter]
      conv_rhs =>
        rhs
        rw [← sum_ite_eq_of_mem univ j (fun _ => π j ^ 2) (mem_univ j)]
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      by_cases h : j = k
      · subst k
        by_cases hg : good j j
        · simpa [hg, pow_two] using ha j j
        · simp [hg, sq_nonneg]
      · simp [h]
    linarith only [hr]
  exact ⟨i, by linarith only [hi, he, ht, hb]⟩

end ExchangeGraph

/-! Energy decrease along a finite sequence of residual updates. -/
namespace EnergyDecrement
open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem step (A T : E) {b : ℝ} (hb : ⟪A, T⟫ = b) (hT : ‖T‖ ^ 2 ≤ b) :
    ‖A - T‖ ^ 2 + b ≤ ‖A‖ ^ 2 := by
  rw [norm_sub_sq_real, hb]
  linarith only [hT]

/-- Sum the energy decreases along the sequence of residual updates. -/
theorem iterate (n : ℕ) (A T : ℕ → E) (b : ℕ → ℝ)
    (hA : ∀ k < n, A (k + 1) = A k - T k)
    (hb : ∀ k < n, ⟪A k, T k⟫ = b k)
    (hT : ∀ k < n, ‖T k‖ ^ 2 ≤ b k) :
    (∑ k ∈ range n, b k) + ‖A n‖ ^ 2 ≤ ‖A 0‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => hA k (Nat.lt_succ_of_lt hk))
      (fun k hk => hb k (Nat.lt_succ_of_lt hk))
      (fun k hk => hT k (Nat.lt_succ_of_lt hk))
    rw [sum_range_succ, hA n (Nat.lt_succ_self n), add_assoc, add_comm (b n)]
    exact (add_le_add le_rfl (step (A n) (T n) (hb n (Nat.lt_succ_self n))
      (hT n (Nat.lt_succ_self n)))).trans h

/-- This product bound does not require division by the threshold. -/
theorem threshold (n : ℕ) (A T : ℕ → E) (b : ℕ → ℝ) {δ : ℝ}
    (hA : ∀ k < n, A (k + 1) = A k - T k)
    (hb : ∀ k < n, ⟪A k, T k⟫ = b k)
    (hT : ∀ k < n, ‖T k‖ ^ 2 ≤ b k)
    (hδ : ∀ k < n, δ ≤ b k) :
    (n : ℝ) * δ ≤ ‖A 0‖ ^ 2 := by
  calc
    _ = ∑ _k ∈ range n, δ := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range n, b k := sum_le_sum fun k hk => hδ k (mem_range.mp hk)
    _ ≤ _ := (le_add_of_nonneg_right (sq_nonneg _)).trans (iterate n A T b hA hb hT)

end EnergyDecrement

/-! Weighted scatter and independent resampling of a whole vector. -/
namespace WeightedScatter
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalization alone suffices, including for signed real weights. -/
theorem parallel_axis (s : Finset I) (p : I → ℝ) (hp : ∑ i ∈ s, p i = 1)
    (x : I → E) (y : E) :
    (∑ i ∈ s, p i * ‖x i - y‖ ^ 2) =
      (∑ i ∈ s, p i * ‖x i - ∑ j ∈ s, p j • x j‖ ^ 2) +
        ‖(∑ j ∈ s, p j • x j) - y‖ ^ 2 := by
  have expand (z : E) :
      (∑ i ∈ s, p i * ‖x i - z‖ ^ 2) =
        (∑ i ∈ s, p i * ‖x i‖ ^ 2) - 2 * ⟪∑ i ∈ s, p i • x i, z⟫ + ‖z‖ ^ 2 := by
    have term (i : I) : p i * ‖x i - z‖ ^ 2 =
        p i * ‖x i‖ ^ 2 - 2 * ⟪p i • x i, z⟫ + p i * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp only [term, sum_add_distrib, sum_sub_distrib, ← sum_inner, ← mul_sum,
      ← sum_mul, hp, one_mul]
  rw [expand y, expand, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

/-- Ordered independent draws include the diagonal. -/
theorem scatter (s : Finset I) (p : I → ℝ) (hp : ∑ i ∈ s, p i = 1) (x : I → E) :
    (∑ i ∈ s, p i * ‖x i - ∑ j ∈ s, p j • x j‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, p i * p j * ‖x i - x j‖ ^ 2 := by
  let m := ∑ j ∈ s, p j • x j
  let V := ∑ i ∈ s, p i * ‖x i - m‖ ^ 2
  have pairs : (∑ i ∈ s, ∑ j ∈ s, p i * p j * ‖x i - x j‖ ^ 2) =
      ∑ j ∈ s, (V * p j + p j * ‖x j - m‖ ^ 2) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev (x j) m, mul_comm V, ← mul_add]
    change _ = p j * ((∑ i ∈ s, p i * ‖x i - m‖ ^ 2) + ‖m - x j‖ ^ 2)
    unfold m
    rw [← parallel_axis s p hp x (x j), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [pairs, sum_add_distrib, ← mul_sum, hp]
  change V = (1 / 2 : ℝ) * (V * 1 + V)
  ring

end WeightedScatter

/-! Exact weighted least squares along a common unit direction. -/
namespace CenteredCost
open Finset
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (p c : I → ℝ) (u : I → E) (v : E)

noncomputable def L : ℝ := ∑ i ∈ s, p i * c i * ⟪u i, v⟫
noncomputable def D : ℝ := ∑ i ∈ s, p i * c i ^ 2

theorem expand (hv : ‖v‖ = 1) (a : ℝ) :
    (∑ i ∈ s, p i * ‖u i - a • c i • v‖ ^ 2) =
      (∑ i ∈ s, p i * ‖u i‖ ^ 2) - 2 * a * L s p c u v + a ^ 2 * D s p c := by
  unfold L D
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq (a • c i • v), real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  ring

/-- Signed weights are allowed when the total quadratic coefficient is positive. -/
theorem complete_square (hv : ‖v‖ = 1) (hD : 0 < D s p c) (a : ℝ) :
    (∑ i ∈ s, p i * ‖u i - a • c i • v‖ ^ 2) =
      (∑ i ∈ s, p i * ‖u i‖ ^ 2) - L s p c u v ^ 2 / D s p c +
        D s p c * (a - L s p c u v / D s p c) ^ 2 := by
  rw [expand s p c u v hv]
  field_simp
  ring

/-- With nonnegative weights a vanishing coefficient makes the cost constant. -/
theorem zero_cost_change (hp : ∀ i ∈ s, 0 ≤ p i) (hD : D s p c = 0) (a : ℝ) :
    (∑ i ∈ s, p i * ‖u i - a • c i • v‖ ^ 2) = ∑ i ∈ s, p i * ‖u i‖ ^ 2 := by
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg (c i)))).mp hD
  refine sum_congr rfl fun i hi => ?_
  rcases mul_eq_zero.mp (hzero i hi) with h | h
  · simp [h]
  · simp [sq_eq_zero_iff.mp h]

end CenteredCost

end GoldbachCircleToolkit.WeightedScoreCover
