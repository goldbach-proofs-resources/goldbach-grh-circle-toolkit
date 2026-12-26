/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Control coordinate tails after independent or fixed-size deletion and bound lists of labels by support matchings.
Use RandomCut.fixed_tail for sampling without replacement and MatchTail.tail_exp
for independent matches. DisjointVotes.disjoint_votes yields the matching criterion.
-/

namespace GoldbachCircleToolkit.ProductCoordinateCuts

/-! Cutting axes at arbitrary independent rates. D denotes the deleted set. -/
namespace RandomCut
open Finset

variable {I : Type*} [DecidableEq I] (U : Finset I) (ρ : I → ℝ)

noncomputable def weight (D : Finset I) : ℝ :=
  (∏ i ∈ D, (1 - ρ i)) * ∏ i ∈ U \ D, ρ i

theorem total : ∑ D ∈ U.powerset, weight U ρ D = 1 := by
  unfold weight
  rw [← Finset.prod_add (fun i => 1 - ρ i) ρ U]
  simp

theorem nonneg (hρ : ∀ i ∈ U, 0 ≤ ρ i ∧ ρ i ≤ 1) {D : Finset I} (hD : D ⊆ U) :
    0 ≤ weight U ρ D :=
  mul_nonneg (prod_nonneg fun i hi => sub_nonneg.mpr (hρ i (hD hi)).2)
    (prod_nonneg fun i hi => (hρ i (mem_sdiff.mp hi).1).1)

/-- Sum the product measure over deletions avoiding every protected coordinate. -/
theorem survive {J : Finset I} (hJ : J ⊆ U) :
    ∑ D ∈ (U \ J).powerset, weight U ρ D = ∏ i ∈ J, ρ i := by
  calc
    _ = (∑ D ∈ (U \ J).powerset, weight (U \ J) ρ D) * ∏ i ∈ J, ρ i := by
      rw [sum_mul]
      refine sum_congr rfl fun D hD => ?_
      have hs : J ⊆ U \ D := by
        intro i hi
        exact mem_sdiff.mpr ⟨hJ hi, fun hd => (mem_sdiff.mp (mem_powerset.mp hD hd)).2 hi⟩
      have he : (U \ J) \ D = (U \ D) \ J := by ext; simp [and_assoc, and_comm, and_left_comm]
      unfold weight
      rw [mul_assoc, he, prod_sdiff hs]
    _ = _ := by rw [total, one_mul]

omit [DecidableEq I] in
theorem product_bound {r : ℝ} {k : ℕ} {J : Finset I}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hk : k ≤ J.card)
    (h : ∀ i ∈ J, 0 ≤ ρ i ∧ ρ i ≤ r) :
    (∏ i ∈ J, ρ i) ≤ r ^ k := by
  refine (prod_le_prod₀ (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)).trans ?_
  rw [prod_const]
  exact pow_le_pow_of_le_one hr hr1 hk

omit [DecidableEq I] in
theorem tail (a p : Finset I → ℝ) (k : ℕ) (q : ℝ)
    (ha : ∀ J ⊆ U, 0 ≤ a J) (hp : ∀ J ⊆ U, p J ≤ 1)
    (hq : ∀ J ⊆ U, k ≤ J.card → p J ≤ q) :
    (∑ J ∈ U.powerset with k ≤ J.card, a J) * (1 - q) ≤
      ∑ J ∈ U.powerset, a J * (1 - p J) := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J => k ≤ J.card)
    U.powerset) fun J hJ _ => mul_nonneg (ha J (mem_powerset.mp hJ))
      (sub_nonneg.mpr (hp J (mem_powerset.mp hJ))))
  refine sum_le_sum fun J hJ => ?_
  have h := mem_powerset.mp (mem_filter.mp hJ).1
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hq J h (mem_filter.mp hJ).2) _) (ha J h)

omit [DecidableEq I] in
/-- Control mass at degrees at least k by losses under independent deletions. -/
theorem independent (a : Finset I → ℝ) (k : ℕ) {r : ℝ}
    (ha : ∀ J ⊆ U, 0 ≤ a J) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hρ : ∀ i ∈ U, 0 ≤ ρ i ∧ ρ i ≤ r) :
    (∑ J ∈ U.powerset with k ≤ J.card, a J) * (1 - r ^ k) ≤
      ∑ J ∈ U.powerset, a J * (1 - ∏ i ∈ J, ρ i) :=
  tail U a (fun J => ∏ i ∈ J, ρ i) k (r ^ k) ha
    (fun _ hJ => prod_le_one₀ (fun i hi => (hρ i (hJ hi)).1)
      (fun i hi => (hρ i (hJ hi)).2.trans hr1))
    (fun _ hJ hk => product_bound ρ hr hr1 hk fun i hi => hρ i (hJ hi))




/-- Sampling exactly d deleted axes. Each additional protected axis
has retention ratio at most the original single-axis retention rate. -/
theorem choose_cut (n d j : ℕ) (hn : 0 < n) (hd : d ≤ n) (hj : j ≤ n) :
    ((n - j).choose d : ℝ) ≤ (n.choose d : ℝ) * (1 - (d : ℝ) / n) ^ j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ 1 - (d : ℝ) / n :=
    sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hd))
  induction j with
  | zero => simp
  | succ j ih =>
    let m := n - (j + 1)
    have he : n - j = m + 1 := by unfold m; omega
    have hm : (0 : ℝ) < ↑(m + 1) := by positivity
    have hs : (↑(m + 1 - d) : ℝ) ≤ (1 - (d : ℝ) / n) * ↑(m + 1) := by
      by_cases h : d ≤ m + 1
      · rw [Nat.cast_sub h, sub_mul, one_mul]
        refine sub_le_sub_left ?_ _
        rw [div_mul_eq_mul_div, div_le_iff₀ hn']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast show m + 1 ≤ n by omega)
          (Nat.cast_nonneg d)
      · rw [Nat.sub_eq_zero_of_le (by omega : m + 1 ≤ d), Nat.cast_zero]
        exact mul_nonneg hr hm.le
    have hstep : (m.choose d : ℝ) ≤ ((m+1).choose d : ℝ) * (1 - (d : ℝ) / n) := by
      apply le_of_mul_le_mul_right _ hm
      have heq : (m.choose d : ℝ) * ↑(m + 1) =
          ((m + 1).choose d : ℝ) * ↑(m + 1 - d) := by
        exact_mod_cast Nat.choose_mul_succ_eq m d
      rw [heq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    rw [pow_succ, ← mul_assoc]
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hr)
    simpa only [he] using ih (by omega)

theorem fixed {J : Finset I} (hJ : J ⊆ U) (hn : 0 < U.card)
    {d k : ℕ} (hd : d ≤ U.card) (hk : k ≤ J.card) :
    ((powersetCard d (U \ J)).card : ℝ) / (powersetCard d U).card ≤
      (1 - (d : ℝ) / U.card) ^ k := by
  rw [card_powersetCard, card_powersetCard, card_sdiff_of_subset hJ]
  have hpos : (0 : ℝ) < U.card.choose d := by exact_mod_cast Nat.choose_pos hd
  have hn' : (0 : ℝ) < U.card := by exact_mod_cast hn
  apply (div_le_iff₀ hpos).mpr
  rw [mul_comm]
  refine (choose_cut U.card d J.card hn hd (card_le_card hJ)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hd)))
      (sub_le_self _ (by positivity)) hk) hpos.le



/-- Use uniform deletions of fixed cardinality, with the same power loss as independent sampling. -/
theorem fixed_tail (a : Finset I → ℝ) (k : ℕ) {d : ℕ}
    (ha : ∀ J ⊆ U, 0 ≤ a J) (hn : 0 < U.card) (hd : d ≤ U.card) :
    (∑ J ∈ U.powerset with k ≤ J.card, a J) * (1 - (1 - (d : ℝ) / U.card) ^ k) ≤
      ∑ J ∈ U.powerset, a J *
        (1 - ((powersetCard d (U \ J)).card : ℝ) / (powersetCard d U).card) := by
  refine tail U a (fun J => ((powersetCard d (U \ J)).card : ℝ) / (powersetCard d U).card)
    k _ ha ?_ (fun _ hJ hk => fixed U hJ hn hd hk)
  intro J hJ
  simpa only [pow_zero] using fixed U hJ hn hd (Nat.zero_le J.card)

end RandomCut

/-! Independent coordinate thinning and the retained low-degree spectral mass. -/
namespace NoiseTail
open Finset
variable {K : Type*} [DecidableEq K] {b I : Finset K}

/-- Mandatory coordinates have zero exclusion weight. -/
theorem inclusion (hI : I ⊆ b) (p : ℝ) :
    (∑ S ∈ b.powerset with I ⊆ S, p ^ S.card * (1-p) ^ (b \ S).card) = p ^ I.card := by
  let g : K → ℝ := fun i => if i ∈ I then 0 else 1-p
  calc
    _ = ∏ i ∈ b, (p + g i) := by
      rw [prod_add, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_const]
      split
      · rename_i h
        have hg : ∀ i ∈ b \ S, g i = 1-p := by
          intro i hi
          exact ite_eq_right (fun h' => (mem_sdiff.mp hi).2 (h h'))
        rw [prod_congr rfl hg, prod_const]
      · rename_i h
        obtain ⟨i, hi, hn⟩ := not_subset.mp h
        rw [prod_eq_zero (mem_sdiff.mpr ⟨hI hi, hn⟩) (show g i = 0 from ite_eq_left hi), mul_zero]
    _ = p ^ I.card := by
      rw [← prod_sdiff hI]
      have ho : ∀ i ∈ b \ I, p + g i = 1 := by
        intro i hi
        simp [g, (mem_sdiff.mp hi).2]
      have hi : ∀ i ∈ I, p + g i = p := by
        intro i hi
        simp [g, hi]
      rw [prod_congr rfl ho, prod_congr rfl hi, prod_const, prod_const, one_pow, one_mul]

/-- The expectation identity holds even for signed spectra. -/
theorem thinning (b : Finset K) (p : ℝ) (e : Finset K → ℝ) :
    (∑ S ∈ b.powerset, p ^ S.card * (1-p) ^ (b \ S).card *
      ∑ I ∈ S.powerset, e I) = ∑ I ∈ b.powerset, p ^ I.card * e I := by
  let w := fun S : Finset K => p ^ S.card * (1-p) ^ (b \ S).card
  calc
    _ = ∑ S ∈ b.powerset, ∑ I ∈ b.powerset, if I ⊆ S then w S * e I else 0 := by
      refine sum_congr rfl fun S hS => ?_
      have heq : b.powerset.filter (· ⊆ S) = S.powerset := by
        ext I
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (mem_powerset.mp hS), h⟩⟩
      rw [← sum_filter, heq, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I hI => ?_
      rw [← sum_filter, ← sum_mul, ← inclusion (mem_powerset.mp hI) p]

omit [DecidableEq K] in
/-- A nonnegative spectrum retains at least this much of its low-degree mass. -/
theorem low_degree (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {e : Finset K → ℝ} (he : ∀ I ∈ b.powerset, 0 ≤ e I) :
    p ^ k * (∑ I ∈ b.powerset with I.card ≤ k, e I) ≤
      ∑ I ∈ b.powerset, p ^ I.card * e I := by
  rw [mul_sum]
  calc
    _ ≤ ∑ I ∈ b.powerset with I.card ≤ k, p ^ I.card * e I := by
      refine sum_le_sum fun I h => ?_
      obtain ⟨hi, hk⟩ := mem_filter.mp h
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' hk) (he I hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I hi _ =>
      mul_nonneg (pow_nonneg hp _) (he I hi)

end NoiseTail

/-! Bounding high-degree mass by the sum of squared coordinate influences. -/
namespace InfluenceTail
open Finset

variable {I : Type*} [DecidableEq I] {U : Finset I} {e : Finset I → ℝ} {d : I → ℝ}

/-- Each subset contributes once for every coordinate it contains. -/
theorem count (U : Finset I) (e : Finset I → ℝ) :
    (∑ T ∈ U.powerset, (T.card : ℝ) * e T) =
      ∑ b ∈ U, ∑ T ∈ U.powerset with b ∈ T, e T := by
  simp only [sum_filter]
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun T hT => ?_
  have h : U.filter (· ∈ T) = T := by
    ext b
    exact mem_filter.trans ⟨And.right, fun hb => ⟨mem_powerset.mp hT hb, hb⟩⟩
  rw [← sum_filter, h, sum_const, nsmul_eq_mul]

theorem first_moment (he : ∀ T ∈ U.powerset, 0 ≤ e T)
    (hd : ∀ b ∈ U, (∑ T ∈ U.powerset with b ∈ T, e T) ≤ d b) (s : ℕ) :
    ((s : ℝ) + 1) * (∑ T ∈ U.powerset with s < T.card, e T) ≤ ∑ b ∈ U, d b := by
  rw [mul_sum]
  calc
    _ ≤ ∑ T ∈ U.powerset with s < T.card, (T.card : ℝ) * e T := by
      refine sum_le_sum fun T h => ?_
      obtain ⟨hT, hs⟩ := mem_filter.mp h
      exact mul_le_mul_of_nonneg_right (by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hs)) (he T hT)
    _ ≤ ∑ T ∈ U.powerset, (T.card : ℝ) * e T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ =>
        mul_nonneg (Nat.cast_nonneg _) (he T hT)
    _ = _ := count U e
    _ ≤ _ := sum_le_sum hd

/-- Control high-degree mass through the sum of squares of the coordinate bounds. -/
theorem tail {C : ℝ} (he : ∀ T ∈ U.powerset, 0 ≤ e T)
    (hd : ∀ b ∈ U, (∑ T ∈ U.powerset with b ∈ T, e T) ≤ d b)
    (hC : (∑ b ∈ U, d b ^ 2) ≤ C) (s : ℕ) :
    (((s : ℝ) + 1) * (∑ T ∈ U.powerset with s < T.card, e T)) ^ 2 ≤
      (U.card : ℝ) * C := by
  calc
    _ ≤ (∑ b ∈ U, d b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (sum_nonneg fun T h => he T (mem_filter.mp h).1)) (first_moment he hd s) _
    _ ≤ (U.card : ℝ) * (∑ b ∈ U, d b ^ 2) := by
      simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) d
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)

end InfluenceTail

/-! Averaging block hit counts over a finite law on colourings. -/
namespace BlockTail
open Finset

variable {I Ω : Type*} {U : Finset I} {e : Finset I → ℝ}
    {w : Ω → ℝ} {h : Ω → Finset I → ℝ} {α M : ℝ} {s : ℕ}

/-- Only the expected hit count needs to be large on high-degree subsets.
The finite support may include colourings of zero probability. -/
theorem tail_on {A : Finset Ω} (hw : ∀ ω ∈ A, 0 ≤ w ω) (hm : ∑ ω ∈ A, w ω = 1)
    (he : ∀ T ∈ U.powerset, 0 ≤ e T)
    (hh : ∀ ω ∈ A, ∀ T ∈ U.powerset, 0 ≤ h ω T)
    (hl : ∀ T ∈ U.powerset, s < T.card → α ≤ ∑ ω ∈ A, w ω * h ω T)
    (hu : ∀ ω ∈ A, (∑ T ∈ U.powerset, h ω T * e T) ≤ M) :
    α * (∑ T ∈ U.powerset with s < T.card, e T) ≤ M := by
  rw [mul_sum]
  calc
    _ ≤ ∑ T ∈ U.powerset with s < T.card, (∑ ω ∈ A, w ω * h ω T) * e T := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hs⟩ := mem_filter.mp hT
      exact mul_le_mul_of_nonneg_right (hl T ht hs) (he T ht)
    _ ≤ ∑ T ∈ U.powerset, (∑ ω ∈ A, w ω * h ω T) * e T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T ht _ =>
        mul_nonneg (sum_nonneg fun ω hω => mul_nonneg (hw ω hω) (hh ω hω T ht)) (he T ht)
    _ = ∑ ω ∈ A, w ω * ∑ T ∈ U.powerset, h ω T * e T := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ ω ∈ A, w ω * M := sum_le_sum fun ω hω =>
      mul_le_mul_of_nonneg_left (hu ω hω) (hw ω hω)
    _ = M := by rw [← sum_mul, hm, one_mul]

theorem tail [Fintype Ω] (hw : ∀ ω, 0 ≤ w ω) (hm : ∑ ω, w ω = 1)
    (he : ∀ T ∈ U.powerset, 0 ≤ e T)
    (hh : ∀ ω, ∀ T ∈ U.powerset, 0 ≤ h ω T)
    (hl : ∀ T ∈ U.powerset, s < T.card → α ≤ ∑ ω, w ω * h ω T)
    (hu : ∀ ω, (∑ T ∈ U.powerset, h ω T * e T) ≤ M) :
    α * (∑ T ∈ U.powerset with s < T.card, e T) ≤ M :=
  tail_on (fun ω _ => hw ω) hm he (fun ω _ => hh ω) hl (fun ω _ => hu ω)

end BlockTail

/-! Generating functions and upper tails for independent nonidentical matches. -/
namespace MatchTail
open Finset

variable {I : Type*} [DecidableEq I] {s : Finset I} {a : I → ℝ} {z : ℝ}

theorem generating (s : Finset I) (a : I → ℝ) (z : ℝ) :
    (∑ J ∈ s.powerset, (∏ i ∈ J, a i) * (∏ i ∈ s \ J, (1 - a i)) * z ^ J.card) =
      ∏ i ∈ s, (1 + (z - 1) * a i) := by
  calc
    _ = ∏ i ∈ s, (a i * z + (1 - a i)) := by
      rw [prod_add]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_mul_distrib, prod_const]
      ac_rfl
    _ = _ := prod_congr rfl fun i _ => by ring

theorem tail (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hz : 1 ≤ z) (k : ℕ) :
    (∑ J ∈ s.powerset with k ≤ J.card,
      (∏ i ∈ J, a i) * (∏ i ∈ s \ J, (1 - a i))) * z ^ k ≤
        ∏ i ∈ s, (1 + (z - 1) * a i) := by
  have hn (J : Finset I) (hJ : J ∈ s.powerset) :
      0 ≤ (∏ i ∈ J, a i) * (∏ i ∈ s \ J, (1 - a i)) :=
    mul_nonneg (prod_nonneg fun i hi => (ha i (mem_powerset.mp hJ hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.mpr (ha i (mem_sdiff.mp hi).1).2)
  rw [← generating, sum_mul]
  calc
    _ ≤ ∑ J ∈ s.powerset with k ≤ J.card,
          (∏ i ∈ J, a i) * (∏ i ∈ s \ J, (1 - a i)) * z ^ J.card := by
      refine sum_le_sum fun J hJ => ?_
      obtain ⟨h, hk⟩ := mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk) (hn J h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J hJ _ =>
      mul_nonneg (hn J hJ) (pow_nonneg (zero_le_one.trans hz) _)

/-- Exponential upper tail for independent matches with heterogeneous probabilities. -/
theorem tail_exp (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hz : 1 ≤ z) (k : ℕ) :
    (∑ J ∈ s.powerset with k ≤ J.card,
      (∏ i ∈ J, a i) * (∏ i ∈ s \ J, (1 - a i))) * z ^ k ≤
        Real.exp ((z - 1) * ∑ i ∈ s, a i) := by
  refine (tail ha hz k).trans ?_
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
    (mul_nonneg (sub_nonneg.mpr hz) (ha i hi).1)) fun i _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

end MatchTail

/-! Removing the constant term from a finite subset generating function. -/
namespace RareUnion
open Finset

variable {I : Type*} {s : Finset I} {z : ℝ}

theorem exp_increment (r : ℝ) : Real.exp r - 1 ≤ r * Real.exp r := by
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg r) (Real.exp_pos r).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at h
  exact sub_le_comm.mp h

/-- This step uses only a normalized positive measure and a moment bound. -/
theorem centered_tail {w : Finset I → ℝ} {r : ℝ}
    (hw : ∀ J ∈ s.powerset, 0 ≤ w J) (hm : ∑ J ∈ s.powerset, w J = 1)
    (hg : (∑ J ∈ s.powerset, w J * z ^ J.card) ≤ Real.exp r)
    (hz : 1 ≤ z) (k : ℕ) :
    (∑ J ∈ s.powerset with k ≤ J.card, w J) * (z ^ k - 1) ≤ r * Real.exp r := by
  rw [sum_mul]
  calc
    _ ≤ ∑ J ∈ s.powerset with k ≤ J.card, w J * (z ^ J.card - 1) := by
      refine sum_le_sum fun J hJ => ?_
      obtain ⟨h, hk⟩ := mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_right₀ hz hk) le_rfl) (hw J h)
    _ ≤ ∑ J ∈ s.powerset, w J * (z ^ J.card - 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J hJ _ =>
        mul_nonneg (hw J hJ) (sub_nonneg.mpr (one_le_pow₀ hz))
    _ = (∑ J ∈ s.powerset, w J * z ^ J.card) - 1 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hm]
    _ ≤ Real.exp r - 1 := sub_le_sub hg le_rfl
    _ ≤ _ := exp_increment r

variable [DecidableEq I]

/-- Combine rare events after subtracting the constant term of each exponential moment. -/
theorem rare_union {x : I → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hz : 1 ≤ z) (k : ℕ) :
    (∑ J ∈ s.powerset with k ≤ J.card,
      (∏ i ∈ J, x i) * (∏ i ∈ s \ J, (1 - x i))) * (z ^ k - 1) ≤
        (z - 1) * (∑ i ∈ s, x i) * Real.exp ((z - 1) * ∑ i ∈ s, x i) := by
  refine centered_tail (s := s)
    (w := fun J => (∏ i ∈ J, x i) * (∏ i ∈ s \ J, (1 - x i))) ?_ ?_ ?_ hz k
  · intro J hJ
    exact mul_nonneg (prod_nonneg fun i hi => (hx i (mem_powerset.mp hJ hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.mpr (hx i (mem_sdiff.mp hi).1).2)
  · simpa using MatchTail.generating s x 1
  · rw [MatchTail.generating, mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
      (mul_nonneg (sub_nonneg.mpr hz) (hx i hi).1)) fun i _ => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _

end RareUnion

/-! Varying one Bernoulli coordinate of a strict upper tail. -/
namespace TailStep
open Finset

variable {ι : Type*}

noncomputable def tail (family : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ T ∈ family, w T * ((1 - x) * (if k < T.card then 1 else 0) +
    x * (if k ≤ T.card then 1 else 0))

/-- The affine identity does not require positivity or normalization. -/
theorem split_tail (family : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ) (x : ℝ) :
    tail family w k x = (∑ T ∈ family with k < T.card, w T) +
      x * ∑ T ∈ family with T.card = k, w T := by
  rw [tail, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rcases lt_trichotomy k T.card with h | h | h
  · simp only [h, h.le, h.ne', ite_true, ite_false]
    ring
  · simp [h, mul_comm]
  · simp [h.not_gt, h.not_ge, h.ne]

/-- Changing one Bernoulli parameter affects a strict tail only at its boundary level. -/
theorem increment (family : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ) (x y : ℝ) :
    tail family w k y - tail family w k x =
      (y - x) * ∑ T ∈ family with T.card = k, w T := by
  rw [split_tail, split_tail, add_sub_add_left_eq_sub, sub_mul]

theorem bounds {family : Finset (Finset ι)} {w : Finset ι → ℝ} {x y : ℝ}
    (hw : ∀ T ∈ family, 0 ≤ w T) (hm : ∑ T ∈ family, w T ≤ 1)
    (hxy : x ≤ y) (k : ℕ) :
    0 ≤ tail family w k y - tail family w k x ∧
      tail family w k y - tail family w k x ≤ y - x := by
  rw [increment]
  refine ⟨mul_nonneg (sub_nonneg.mpr hxy) (sum_nonneg fun T h => hw T (mem_filter.mp h).1),
    mul_le_of_le_one_right (sub_nonneg.mpr hxy) ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T h _ => hw T h).trans hm

end TailStep

/-! Heavy labels under axis-wise matching constraints. -/
namespace HeavyMatch
open Finset

variable {I B : Type*}

/-- A division-free list bound. No sign assumptions on the entries are needed. -/
theorem list_bound (s : Finset I) (t : Finset B) (a : B → I → ℝ)
    (D e : B → ℝ) {ρ : ℝ}
    (haxis : ∀ b ∈ t, ∑ j ∈ s, a b j ≤ D b + s.card * e b)
    (hheavy : ∀ j ∈ s, ρ * t.card ≤ ∑ b ∈ t, a b j) :
    (s.card : ℝ) * (ρ * t.card - ∑ b ∈ t, e b) ≤ ∑ b ∈ t, D b := by
  have hlo := sum_le_sum hheavy
  rw [sum_const, nsmul_eq_mul, sum_comm] at hlo
  have hhi := hlo.trans (sum_le_sum haxis)
  rw [sum_add_distrib, ← mul_sum] at hhi
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr hhi

/-- Two fixed labels cannot simultaneously meet the threshold when their
combined score is capped on every axis and the aggregate gap is strict. -/
theorem not_both_heavy (t : Finset B) (a : B → I → ℝ) (e : B → ℝ)
    (i j : I) {ρ : ℝ}
    (hpair : ∀ b ∈ t, a b i + a b j ≤ 1 + e b)
    (hgap : (t.card : ℝ) + (∑ b ∈ t, e b) < 2 * ρ * t.card) :
    ¬ ((ρ * t.card ≤ ∑ b ∈ t, a b i) ∧ (ρ * t.card ≤ ∑ b ∈ t, a b j)) := by
  rintro ⟨hi, hj⟩
  have h := sum_le_sum hpair
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  linarith only [hi, hj, h, hgap]

end HeavyMatch

/-! Strictly super-threshold votes with a same-axis product cap. -/
namespace DisjointVotes
open Finset

variable {C I : Type*} (U : Finset I) (s : Finset C) (B : C → Finset I)
  (score : C → I → ℝ) {τ : ℝ}
  (hτ : 0 ≤ τ) (hU : ∀ c ∈ s, B c ⊆ U)
  (hvote : ∀ c ∈ s, ∀ i ∈ B c, τ < score c i)
  (hcap : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ∀ i ∈ U, score c i * score d i ≤ τ ^ 2)

include hτ hU hvote hcap

/-- Strictly above-threshold votes have disjoint supports under the pairwise product cap. -/
theorem disjoint_votes :
    (s : Set C).Pairwise (fun c d => Disjoint (B c) (B d)) := by
  intro c hc d hd hcd
  refine disjoint_left.mpr fun {i} hi hj => ?_
  have hx := hvote c hc i hi
  have hy := hvote d hd i hj
  have h := hcap c hc d hd hcd i (hU c hc hi)
  rw [sq] at h
  exact (not_lt_of_ge h) ((mul_le_mul_of_nonneg_right hx.le hτ).trans_lt
    (mul_lt_mul_of_pos_left hy (hτ.trans_lt hx)))

theorem capacity {k : ℕ} (hk : ∀ c ∈ s, k ≤ (B c).card) :
    s.card * k ≤ U.card := by
  classical
  have hd := disjoint_votes U s B score hτ hU hvote hcap
  calc
    _ = ∑ _c ∈ s, k := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ s, (B c).card := sum_le_sum hk
    _ = (s.biUnion B).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset_iff_forall_subset.mpr hU)

end DisjointVotes

/-! The matching number of a finite family of omitted-axis sets. -/
namespace Packing
open Finset

variable {I C : Type*}

noncomputable def packings (family : Finset (Finset I)) : Finset (Finset (Finset I)) := by
  classical
  exact family.powerset.filter fun D => (D : Set (Finset I)).PairwiseDisjoint id

noncomputable def packingNumber (family : Finset (Finset I)) : ℕ :=
  (packings family).sup Finset.card

theorem mem_packings {family D : Finset (Finset I)} :
    D ∈ packings family ↔ D ⊆ family ∧ (D : Set (Finset I)).PairwiseDisjoint id := by
  classical
  simp only [packings, mem_filter, mem_powerset]

theorem card_le (family : Finset (Finset I)) (s : Finset C) (B : C → Finset I)
    (hf : ∀ c ∈ s, B c ∈ family) (hne : ∀ c ∈ s, (B c).Nonempty)
    (hd : (s : Set C).Pairwise (fun c d => Disjoint (B c) (B d))) :
    s.card ≤ packingNumber family := by
  classical
  have hinj : Set.InjOn B (s : Set C) := by
    intro c hc d hd' he
    by_contra h
    obtain ⟨i, hi⟩ := hne c hc
    exact disjoint_left.mp (hd hc hd' h) hi (he ▸ hi)
  have hm : s.image B ∈ packings family := by
    apply mem_packings.mpr
    constructor
    · intro F hF
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hF
      exact hf c hc
    · intro F hF G hG h
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hF
      obtain ⟨d, hd', rfl⟩ := mem_image.mp hG
      exact hd hc hd' (fun e => h (congrArg B e))
  rw [← card_image_of_injOn hinj]
  exact Finset.le_sup (f := Finset.card) hm

/-- A maximum subfamily exists even when the original family is empty. -/
theorem maximum (family : Finset (Finset I)) :
    ∃ D : Finset (Finset I), D ⊆ family ∧
      (D : Set (Finset I)).PairwiseDisjoint id ∧ D.card = packingNumber family := by
  have h : (packings family).Nonempty := by
    refine ⟨∅, mem_packings.mpr ⟨empty_subset _, ?_⟩⟩
    intro F hF
    exact (notMem_empty F hF).elim
  obtain ⟨D, hm, he⟩ := exists_mem_eq_sup _ h Finset.card
  exact ⟨D, (mem_packings.mp hm).1, (mem_packings.mp hm).2, he.symm⟩

/-- Each label can use its own set as witness when the empty set is excluded. -/
theorem attained (family : Finset (Finset I)) (h : ∅ ∉ family) :
    ∃ D : Finset (Finset I), (∀ c ∈ D, c ∈ family ∧ c.Nonempty) ∧
      (D : Set (Finset I)).Pairwise (fun c d => Disjoint c d) ∧
      D.card = packingNumber family := by
  obtain ⟨D, hs, hd, he⟩ := maximum family
  refine ⟨D, fun c hc => ⟨hs hc, nonempty_iff_ne_empty.mpr ?_⟩, hd, he⟩
  intro hz
  exact h (hz ▸ hs hc)

end Packing

/-! Pairwise scatter tested against the signed weighted rank. -/
namespace MonotoneRank
open Finset
variable {X : Type*} [LinearOrder X]

noncomputable def sign (x y : X) : ℝ := if y < x then 1 else if x < y then -1 else 0

noncomputable def rank (s : Finset X) (w : X → ℝ) (x : X) : ℝ :=
  ∑ y ∈ s, w y * sign x y

theorem antisymm (x y : X) : sign y x = -sign x y := by
  rcases lt_trichotomy x y with h | h | h
  · simp [sign, h, h.not_gt]
  · subst y; simp [sign]
  · simp [sign, h, h.not_gt]

theorem symmetrize (s : Finset X) (w g : X → ℝ) :
    (∑ x ∈ s, w x * g x * rank s w x) =
      (1 / 2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, w x * w y * ((g x - g y) * sign x y) := by
  let t := fun x y => w x * g x * (w y * sign x y)
  have ht : ∀ x y, w x * w y * ((g x - g y) * sign x y) = t x y + t y x := by
    intro x y
    unfold t
    rw [antisymm x y]
    ring
  have he : (∑ x ∈ s, ∑ y ∈ s, t y x) = ∑ x ∈ s, ∑ y ∈ s, t x y := sum_comm
  simp only [ht, sum_add_distrib, he]
  simp only [rank, mul_sum, t]
  ring

theorem rank_mean_zero (s : Finset X) (w : X → ℝ) :
    ∑ x ∈ s, w x * rank s w x = 0 := by
  simpa using symmetrize s w (fun _ => 1)

/-- Control squared scatter by pairing with the signed rank, allowing ties. -/
theorem rank_bound (s : Finset X) (w g : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hg : MonotoneOn g (s : Set X)) (hr : ∀ x ∈ s, g x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (∑ x ∈ s, ∑ y ∈ s, w x * w y * (g x - g y) ^ 2) ≤
      ∑ x ∈ s, w x * g x * rank s w x := by
  rw [symmetrize]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx =>
    sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw x hx) (hw y hy)))
    (by positivity)
  rcases lt_trichotomy x y with h | h | h
  · simp only [sign, h.not_gt, h, ↓reduceIte]
    have ht := mul_nonneg (sub_nonneg.mpr (hg hx hy h.le))
      (show 0 ≤ 1 - (g y - g x) by linarith only [(hr y hy).2, (hr x hx).1])
    linarith only [ht]
  · subst y; simp
  · simp only [sign, h, ↓reduceIte]
    have ht := mul_nonneg (sub_nonneg.mpr (hg hy hx h.le))
      (show 0 ≤ 1 - (g x - g y) by linarith only [(hr x hx).2, (hr y hy).1])
    linarith only [ht]

end MonotoneRank

end GoldbachCircleToolkit.ProductCoordinateCuts
