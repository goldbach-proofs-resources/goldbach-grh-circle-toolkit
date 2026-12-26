/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Bound products of approximate operators by comparing with a commuting family that annihilates the input.
FewDefects.few gives an exact vanishing criterion. Telescoping.annihilated uses only
errors at the original input. LocalRepair.norm_bound controls finite-rank corrections.
-/

namespace GoldbachCircleToolkit.OperatorProductRepair

/-! Products of commuting complex linear maps annihilate sums whose summands
each have few exceptional axes. No projection or norm hypothesis is needed. -/
namespace FewDefects
open Finset

variable {I A E : Type*} [AddCommGroup E] [Module ℂ E] (P : I → E →ₗ[ℂ] E)

noncomputable def chain : List I → E →ₗ[ℂ] E
  | [] => LinearMap.id
  | b :: l => (P b).comp (chain l)

theorem commute (l : List I) (b : I) (x : E)
    (hc : ∀ i ∈ l, ∀ y, P b (P i y) = P i (P b y)) :
    P b (chain P l x) = chain P l (P b x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [chain, LinearMap.comp_apply, LinearMap.comp_apply, hc i List.mem_cons_self,
      ih (fun j hj => hc j (List.mem_cons_of_mem i hj))]

theorem cancel (l : List I) {b : I} {x : E}
    (hc : ∀ i ∈ l, ∀ y, P b (P i y) = P i (P b y))
    (hb : b ∈ l) (hx : P b x = 0) : chain P l x = 0 := by
  induction l with
  | nil => simp at hb
  | cons i l ih =>
    have ht := fun j (hj : j ∈ l) => hc j (List.mem_cons_of_mem i hj)
    rw [chain, LinearMap.comp_apply]
    rcases List.mem_cons.mp hb with h | h
    · subst i
      rw [commute P l b x ht, hx, map_zero]
    · rw [ih ht h, map_zero]

theorem linear (l : List I) (s : Finset A) (w : A → ℂ) (x : A → E)
    (hc : ∀ b ∈ l, ∀ i ∈ l, ∀ y, P b (P i y) = P i (P b y))
    (hx : ∀ a ∈ s, ∃ b ∈ l, P b (x a) = 0) :
    chain P l (∑ a ∈ s, w a • x a) = 0 := by
  rw [map_sum]
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨b, hb, he⟩ := hx a ha
  rw [map_smul, cancel P l (hc b hb) hb he, smul_zero]

/-- Only distinct axes count toward the threshold, but repeated factors
are permitted in the operator product. -/
theorem few [DecidableEq I] (U : Finset I) (l : List I) (s : Finset A)
    (w : A → ℂ) (x : A → E) (bad : A → Finset I) {k : ℕ}
    (hc : ∀ b ∈ U, ∀ i ∈ U, ∀ y, P b (P i y) = P i (P b y))
    (hl : ∀ i ∈ l, i ∈ U) (hk : k < l.toFinset.card)
    (hbad : ∀ a ∈ s, (bad a).card ≤ k)
    (hx : ∀ a ∈ s, ∀ b ∈ U, b ∉ bad a → P b (x a) = 0) :
    chain P l (∑ a ∈ s, w a • x a) = 0 := by
  refine linear P l s w x (fun b hb i hi => hc b (hl b hb) i (hl i hi)) ?_
  intro a ha
  have hn : ¬ l.toFinset ⊆ bad a :=
    fun h => hk.not_ge ((card_le_card h).trans (hbad a ha))
  obtain ⟨b, hb, he⟩ := not_subset.mp hn
  have h := List.mem_toFinset.mp hb
  exact ⟨b, h, hx a ha b (hl b h) he⟩

end FewDefects

/-! A top alternating difference kills sums of terms missing individual axes. -/
namespace TopDifference
open Finset

variable {I A : Type*} [DecidableEq I] (s : Finset I)

theorem cancel (f : Finset I → ℂ) {b : I} (hb : b ∈ s)
    (hf : ∀ t ⊆ s, f (insert b t) = f t) :
    ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * f t = 0 := by
  rw [← insert_erase hb, sum_powerset_insert (notMem_erase b s), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have hs := mem_powerset.mp ht
  have hn : b ∉ t := fun h => notMem_erase b s (hs h)
  rw [hf t (hs.trans (erase_subset b s)), card_insert_of_notMem hn, pow_succ]
  simp

/-- Alternating differences annihilate finite combinations even when the missing axis varies. -/
theorem linear (u : Finset A) (w : A → ℂ) (f : A → Finset I → ℂ)
    (hf : ∀ a ∈ u, ∃ b ∈ s, ∀ t ⊆ s, f a (insert b t) = f a t) :
    ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∑ a ∈ u, w a * f a t) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨b, hb, he⟩ := hf a ha
  exact cancel s (fun t => w a * f a t) hb (fun t ht => congrArg (w a * ·) (he t ht))

end TopDifference

/-! Finite-rank correction of a contraction on a specified subspace. -/
namespace LocalRepair
open Finset

variable {𝕜 X Y I : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def repair (D : Finset I) (Q : X →ₗ[𝕜] Y) (u : I → Y) (L : I → X →ₗ[𝕜] 𝕜) :
    X →ₗ[𝕜] Y := Q - ∑ i ∈ D, (L i).smulRight (u i)

variable {D : Finset I} {Q : X →ₗ[𝕜] Y} {u : I → Y} {L : I → X →ₗ[𝕜] 𝕜}
    {V : Submodule 𝕜 X} {C : ℝ} {g : X → ℝ}

theorem repair_apply (x : X) :
    repair D Q u L x = Q x - ∑ i ∈ D, L i x • u i := by
  simp only [repair, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]

/-- A finite-rank correction kills the subspace where the supplied reconstruction is exact. -/
theorem vanish (hv : ∀ x ∈ V, Q x = ∑ i ∈ D, L i x • u i) (x : X) (hx : x ∈ V) :
    repair D Q u L x = 0 := by
  rw [repair_apply, hv x hx, sub_self]

theorem local_error (Q : X →ₗ[𝕜] Y) (hu : ∀ i ∈ D, ‖u i‖ ≤ C)
    (hL : ∀ i ∈ D, ∀ x, ‖L i x‖ ≤ g x) (x : X) :
    ‖Q x - repair D Q u L x‖ ≤ (D.card : ℝ) * C * g x := by
  rw [repair_apply, sub_sub_cancel]
  calc
    _ ≤ ∑ i ∈ D, ‖L i x • u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ D, C * g x := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul (hu i hi) (hL i hi x) (norm_nonneg _) ((norm_nonneg _).trans (hu i hi))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- Charge the norm increase of the repaired map to the number and size of the correction terms. -/
theorem norm_bound (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (hu : ∀ i ∈ D, ‖u i‖ ≤ C)
    (hL : ∀ i ∈ D, ∀ x, ‖L i x‖ ≤ g x) (hg : ∀ x, g x ≤ ‖x‖) (x : X) :
    ‖repair D Q u L x‖ ≤ (1 + (D.card : ℝ) * C) * ‖x‖ := by
  have hb := local_error (g := fun y => ‖y‖) Q hu
    (fun i hi y => (hL i hi y).trans (hg y)) x
  calc
    _ = ‖Q x - (Q x - repair D Q u L x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Q x‖ + ‖Q x - repair D Q u L x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + (D.card : ℝ) * C * ‖x‖ := add_le_add (hQ x) hb
    _ = _ := by rw [add_mul, one_mul]

end LocalRepair

/-! Products with pointwise errors at a single input. List order is outermost first. -/
namespace Telescoping

variable {I E F : Type*} [NormedAddCommGroup E] [FunLike F E E]

def chain (P : I → F) (l : List I) (x : E) : E :=
  l.foldr (fun i y => P i y) x

/-- Only the difference of the two maps needs to commute with the inner factors. -/
theorem move_error (R : I → F) (D : E → E) (l : List I) (x : E) {B : ℝ}
    (hB : 0 ≤ B) (hR : ∀ i y, ‖R i y‖ ≤ B * ‖y‖)
    (hc : ∀ j, Function.Commute D (R j)) :
    ‖D (chain R l x)‖ ≤ B ^ l.length * ‖D x‖ := by
  induction l with
  | nil => simp [chain]
  | cons i l ih =>
    change ‖D (R i (chain R l x))‖ ≤ _
    rw [hc i _, List.length_cons, pow_succ', mul_assoc]
    exact (hR i _).trans (mul_le_mul_of_nonneg_left ih hB)

variable [AddMonoidHomClass F E E]

/-- The error is tested at x, never at an intermediate iterate. -/
theorem difference (Q R : I → F) (l : List I) (x : E) (δ : I → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hQ : ∀ i y, ‖Q i y‖ ≤ B * ‖y‖) (hR : ∀ i y, ‖R i y‖ ≤ B * ‖y‖)
    (hc : ∀ i j, Function.Commute (fun y => Q i y - R i y) (R j))
    (hδ : ∀ i ∈ l, ‖Q i x - R i x‖ ≤ δ i) :
    ‖chain Q l x - chain R l x‖ ≤ B ^ l.length * (l.map δ).sum := by
  have h0 := zero_le_one.trans hB
  induction l with
  | nil => simp [chain]
  | cons i l ih =>
    have hi := hδ i (List.mem_cons_self ..)
    have ht := ih (fun j hj => hδ j (List.mem_cons_of_mem _ hj))
    have he := move_error R (fun y => Q i y - R i y) l x h0 hR (hc i)
    have hp : B ^ l.length * δ i ≤ B ^ (l.length + 1) * δ i := by
      apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans hi)
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg h0 _) hB
    change ‖Q i (chain Q l x) - R i (chain R l x)‖ ≤ _
    rw [← sub_add_sub_cancel _ (Q i (chain R l x)) _, ← map_sub]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((hQ i _).trans (mul_le_mul_of_nonneg_left ht h0))
      (he.trans ((mul_le_mul_of_nonneg_left hi (pow_nonneg h0 _)).trans hp))).trans_eq ?_
    rw [List.length_cons, List.map_cons, List.sum_cons, pow_succ']
    ring

/-- If the comparison product vanishes, bound the observed product using errors at the original input. -/
theorem annihilated (Q R : I → F) (l : List I) (x : E) (δ : I → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hQ : ∀ i y, ‖Q i y‖ ≤ B * ‖y‖) (hR : ∀ i y, ‖R i y‖ ≤ B * ‖y‖)
    (hQR : ∀ i j, Function.Commute (Q i) (R j))
    (hRR : ∀ i j, Function.Commute (R i) (R j))
    (hδ : ∀ i ∈ l, ‖Q i x - R i x‖ ≤ δ i) (hz : chain R l x = 0) :
    ‖chain Q l x‖ ≤ B ^ l.length * (l.map δ).sum := by
  have hc (i j : I) : Function.Commute (fun y => Q i y - R i y) (R j) := by
    intro y
    dsimp
    rw [hQR i j y, hRR i j y, map_sub]
  simpa only [hz, sub_zero] using difference Q R l x δ hB hQ hR hc hδ

end Telescoping

/-! A common lower bound on column heights controls an approximate dependence. -/
namespace Volume
open Finset

variable {I 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Finset I} {h : I → E} {c : I → 𝕜} {t M δ : ℝ}

/-- A unit-modulus pivot normalizes the dependence without changing its norm. -/
theorem height [DecidableEq I]
    (ht : ∀ i ∈ s, ∀ a : I → 𝕜, t ≤ ‖h i + ∑ j ∈ s.erase i, a j • h j‖)
    (hp : ∃ i ∈ s, ‖c i‖ = 1) (hm : ‖∑ i ∈ s, c i • h i‖ ≤ M) : t ≤ M := by
  obtain ⟨i, hi, hu⟩ := hp
  have hn : c i ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have he : (c i)⁻¹ • (∑ j ∈ s, c j • h j) =
      h i + ∑ j ∈ s.erase i, ((c i)⁻¹ * c j) • h j := by
    rw [← add_sum_erase _ _ hi, smul_add, smul_sum]
    simp only [smul_smul, inv_mul_cancel₀ hn, one_smul]
  refine (ht i hi (fun j => (c i)⁻¹ * c j)).trans ?_
  rw [← he, norm_smul, norm_inv, hu, inv_one, one_mul]
  exact hm

/-- Two linear pieces need only reconstruct the columns in this finite family. -/
theorem bad_mass (G B : E →ₗ[𝕜] E) (hs : ∀ i ∈ s, G (h i) + B (h i) = h i)
    (hg : G (∑ i ∈ s, c i • h i) = 0)
    (hb : ∀ i ∈ s, ‖B (h i)‖ ≤ δ) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ s, c i • h i‖ ≤ s.card * δ := by
  have he : (∑ i ∈ s, c i • h i) = ∑ i ∈ s, c i • B (h i) := by
    calc
      _ = ∑ i ∈ s, c i • (G (h i) + B (h i)) :=
        sum_congr rfl fun i hi => by rw [hs i hi]
      _ = _ := by
        simp only [map_sum, map_smul] at hg
        simp only [smul_add, sum_add_distrib, hg, zero_add]
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc i hi)).trans (hb i hi)

theorem height_of_bad_mass [DecidableEq I]
    (ht : ∀ i ∈ s, ∀ a : I → 𝕜, t ≤ ‖h i + ∑ j ∈ s.erase i, a j • h j‖)
    (hp : ∃ i ∈ s, ‖c i‖ = 1)
    (G B : E →ₗ[𝕜] E) (hs : ∀ i ∈ s, G (h i) + B (h i) = h i)
    (hg : G (∑ i ∈ s, c i • h i) = 0)
    (hb : ∀ i ∈ s, ‖B (h i)‖ ≤ δ) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    t ≤ s.card * δ :=
  height ht hp (bad_mass G B hs hg hb hc)

end Volume

/-! Scalar rank and energy estimates for thresholding a sampled spectrum. -/
namespace SampleRank
open Finset

variable {I : Type*} (s : Finset I) (lam : I → ℝ)

/-- A strict threshold gap rules out one more retained direction. -/
theorem rank (d : ℕ) {τ : ℝ} (hs : ∑ i ∈ s, lam i ^ 2 ≤ (d : ℝ))
    (hτ : 0 < τ) (hgap : (d : ℝ) < ((d : ℝ) + 1) * τ ^ 2) :
    (s.filter fun i => τ ≤ lam i).card ≤ d := by
  let t := s.filter fun i => τ ≤ lam i
  by_contra! h
  have hc : (d : ℝ) + 1 ≤ (t.card : ℝ) := by
    exact_mod_cast (show d + 1 ≤ t.card from h)
  apply hgap.not_ge
  calc
    _ ≤ (t.card : ℝ) * τ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = ∑ _i ∈ t, τ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ t, lam i ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ hτ.le (mem_filter.mp hi).2 2
    _ ≤ ∑ i ∈ s, lam i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := hs

/-- Bound the energy outside the retained spectrum by the weighted spectral deficit. -/
theorem outside (e : I → ℝ) (τ : ℝ)
    (hl : ∀ i ∈ s, lam i ≤ 1) (he : ∀ i ∈ s, 0 ≤ e i) :
    (1 - τ) * (∑ i ∈ s with lam i < τ, e i) ≤ ∑ i ∈ s, (1 - lam i) * e i := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => lam i < τ) s)
    fun i hi _ => mul_nonneg (sub_nonneg.mpr (hl i hi)) (he i hi))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨his, hlt⟩ := mem_filter.mp hi
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hlt.le _) (he i his)

end SampleRank

/-! Signed finite differences with inclusive tails, including the zeroth level. -/
namespace PrimeTelescoping
open Finset

theorem telescoping (A g E : ℕ → ℂ) (n : ℕ) (hend : A (n + 1) = 0)
    (hd : ∀ j ≤ n, g j = A j - A (j + 1)) :
    (∑ j ∈ range (n + 1), g j * E j) =
      A 0 * E 0 + ∑ j ∈ range n, A (j + 1) * (E (j + 1) - E j) := by
  calc
    _ = ∑ j ∈ range (n + 1), (A j * E j - A (j + 1) * E j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hd j (Nat.le_of_lt_succ (mem_range.mp hj)), sub_mul]
    _ = _ := by
      rw [sum_sub_distrib, sum_range_succ' (fun j => A j * E j),
        sum_range_succ (fun j => A (j + 1) * E j), hend, zero_mul]
      simp only [mul_sub, sum_sub_distrib]
      ring

noncomputable def tail (g : ℕ → ℂ) (n j : ℕ) : ℂ :=
  ∑ k ∈ Ico j (n + 1), g k

theorem tail_end (g : ℕ → ℂ) (n : ℕ) : tail g n (n + 1) = 0 := by
  simp [tail]

theorem tail_difference (g : ℕ → ℂ) (n j : ℕ) (hj : j ≤ n) :
    g j = tail g n j - tail g n (j + 1) := by
  unfold tail
  rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hj)]
  ring

/-- Pair signed coefficients against successive jumps with the initial boundary term explicit. -/
theorem sum_by_tails (g E : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range (n + 1), g j * E j) =
      tail g n 0 * E 0 + ∑ j ∈ range n, tail g n (j + 1) * (E (j + 1) - E j) :=
  telescoping (tail g n) g E n (tail_end g n) (tail_difference g n)

end PrimeTelescoping

/-! Weighted restriction to a common good set, with no independence assumption. -/
namespace ProductLeak
open Finset
open scoped Classical

variable {α I : Type*} {s : Finset α} {v : Finset I} {E : I → α → Prop}
    {p F G : α → ℝ} {δ : I → ℝ} {ε : ℝ}

def good (v : Finset I) (E : I → α → Prop) (x : α) : Prop := ∀ i ∈ v, ¬ E i x

theorem bad_mass (hp : ∀ x ∈ s, 0 ≤ p x)
    (hl : ∀ i ∈ v, (∑ x ∈ s with E i x, p x * F x ^ 2) ≤
      δ i * ∑ x ∈ s, p x * F x ^ 2) (hd : ∑ i ∈ v, δ i ≤ ε) :
    (∑ x ∈ s with ¬ good v E x, p x * F x ^ 2) ≤ ε * ∑ x ∈ s, p x * F x ^ 2 := by
  have hn (x : α) (hx : x ∈ s) := mul_nonneg (hp x hx) (sq_nonneg (F x))
  calc
    _ ≤ ∑ i ∈ v, ∑ x ∈ s with E i x, p x * F x ^ 2 := by
      simp only [sum_filter]
      rw [sum_comm (s := v)]
      refine sum_le_sum fun x hx => ?_
      have h0 (i : I) (_ : i ∈ v) : 0 ≤ if E i x then p x * F x ^ 2 else 0 :=
        by split <;> first | exact hn x hx | exact le_rfl
      by_cases h : good v E x
      · rw [ite_eq_right (not_not.mpr h)]
        exact sum_nonneg h0
      rw [ite_eq_left h]
      simp only [good, not_forall, not_not] at h
      obtain ⟨i, hi, he⟩ := h
      simpa only [ite_eq_left he] using single_le_sum h0 hi
    _ ≤ ∑ i ∈ v, δ i * ∑ x ∈ s, p x * F x ^ 2 := sum_le_sum hl
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hd (sum_nonneg hn)

theorem total_mass (hp : ∀ x ∈ s, 0 ≤ p x)
    (hl : ∀ i ∈ v, (∑ x ∈ s with E i x, p x * F x ^ 2) ≤
      δ i * ∑ x ∈ s, p x * F x ^ 2) (hd : ∑ i ∈ v, δ i ≤ ε) (he : ε < 1) :
    (∑ x ∈ s, p x * F x ^ 2) ≤ (∑ x ∈ s with good v E x, p x * F x ^ 2) / (1 - ε) := by
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  have h := sum_filter_add_sum_filter_not s (good v E) (fun x => p x * F x ^ 2)
  linarith only [h, bad_mass hp hl hd]

/-- Estimate the change caused by restricting all factors to one common good set. -/
theorem difference (hp : ∀ x ∈ s, 0 ≤ p x)
    (hl : ∀ i ∈ v, (∑ x ∈ s with E i x, p x * F x ^ 2) ≤
      δ i * ∑ x ∈ s, p x * F x ^ 2) (hd : ∑ i ∈ v, δ i ≤ ε) (he : ε < 1)
    (hg : ∀ x ∈ s, good v E x → F x = G x) :
    (∑ x ∈ s, p x * (F x - G x) ^ 2) ≤ 2 *
      ((∑ x ∈ s with ¬ good v E x, p x * G x ^ 2) +
        ε / (1 - ε) * ∑ x ∈ s with good v E x, p x * G x ^ 2) := by
  have hsame : (∑ x ∈ s with good v E x, p x * F x ^ 2) =
      ∑ x ∈ s with good v E x, p x * G x ^ 2 := by
    refine sum_congr rfl fun x hx => ?_
    rw [hg x (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have hb : (∑ x ∈ s with ¬ good v E x, p x * F x ^ 2) ≤
      ε / (1 - ε) * ∑ x ∈ s with good v E x, p x * G x ^ 2 := by
    rw [← hsame, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr he)]
    have h := bad_mass hp hl hd
    rw [← sum_filter_add_sum_filter_not s (good v E) (fun x => p x * F x ^ 2)] at h
    linarith only [h]
  have hz : (∑ x ∈ s with good v E x, p x * (F x - G x) ^ 2) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp [hg x (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  rw [← sum_filter_add_sum_filter_not s (good v E) (fun x => p x * (F x - G x) ^ 2),
    hz, zero_add]
  calc
    _ ≤ ∑ x ∈ s with ¬ good v E x, 2 * (p x * G x ^ 2 + p x * F x ^ 2) := by
      refine sum_le_sum fun x hx => ?_
      have h := mul_nonneg (hp x (mem_filter.mp hx).1) (sq_nonneg (F x + G x))
      linarith only [h]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num)

end ProductLeak

/-! Centering a complex phase with a contractive normalization. -/
namespace PhaseCenter
open Finset

noncomputable def centered (z q : ℂ) : ℂ := (z - q) / ↑(1 + ‖q‖ : ℝ)

theorem contractive {z : ℂ} (hz : ‖z‖ ≤ 1) (q : ℂ) : ‖centered z q‖ ≤ 1 := by
  have hp : 0 < 1 + ‖q‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  rw [centered, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    div_le_iff₀ hp, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add hz le_rfl)

theorem error {z : ℂ} (hz : ‖z‖ ≤ 1) (q : ℂ) : ‖centered z q - z‖ ≤ 2 * ‖q‖ := by
  have hp : 0 < 1 + ‖q‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  have h : centered z q * ↑(1 + ‖q‖ : ℝ) = z - q :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  have he : centered z q - z = -q - centered z q * (‖q‖ : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one] at h
    calc
      _ = centered z q - (centered z q * (1 + (‖q‖ : ℂ)) + q) := by rw [h, sub_add_cancel]
      _ = _ := by ring
  rw [he, two_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (contractive hz q))

variable {K : Type*}

/-- Normalization alone suffices, even for signed real weights. -/
theorem mean_zero (s : Finset K) (w : K → ℝ) (z : K → ℂ) (q : ℂ)
    (hw : ∑ i ∈ s, w i = 1) (hq : ∑ i ∈ s, (w i : ℂ) * z i = q) :
    ∑ i ∈ s, (w i : ℂ) * centered (z i) q = 0 := by
  simp only [centered, ← mul_div_assoc, mul_sub]
  simp only [div_eq_mul_inv, sum_sub_distrib, hq,
    ← sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul, sub_self, zero_mul]

theorem product_error (s : Finset K) (z q : K → ℂ) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖(∏ i ∈ s, centered (z i) (q i)) - ∏ i ∈ s, z i‖ ≤ 2 * ∑ i ∈ s, ‖q i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : ∀ j ∈ s, ‖z j‖ ≤ 1 := fun j hj => hz j (mem_insert_of_mem hj)
    have hu := hz i (mem_insert_self _ _)
    have hc : ‖∏ j ∈ s, centered (z j) (q j)‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => contractive (ht j hj) _
    rw [prod_insert hi, prod_insert hi, sum_insert hi, mul_add]
    let P := ∏ j ∈ s, centered (z j) (q j)
    let Z := ∏ j ∈ s, z j
    rw [show centered (z i) (q i) * P - z i * Z =
      (centered (z i) (q i) - z i) * P + z i * (P - Z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hc).trans (error hu _))
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (ih ht))

/-- Control the squared change of a product after contractive centering. -/
theorem product_error_sq (s : Finset K) (z q : K → ℂ) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖(∏ i ∈ s, centered (z i) (q i)) - ∏ i ∈ s, z i‖ ^ 2 ≤
      4 * s.card * ∑ i ∈ s, ‖q i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (product_error s z q hz) 2).trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖q i‖)

end PhaseCenter

/-! Reflection formula for a commuting phase contraction and a single projection. -/
namespace PhaseReflect

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def reflect (P : E →L[ℂ] E) : E →L[ℂ] E :=
  P + P - ContinuousLinearMap.id ℂ E

theorem reflect_apply (P : E →L[ℂ] E) (x : E) : reflect P x = (2 : ℂ) • P x - x := by
  rw [two_smul]
  rfl

variable (P : E →L[ℂ] E) (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hPP : ∀ x, P (P x) = P x)

include hP hPP

theorem reflect_inner (x y : E) : inner ℂ (reflect P x) (reflect P y) = inner ℂ x y := by
  change inner ℂ (P x + P x - x) (P y + P y - y) = _
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hP, hPP]
  abel

theorem reflect_norm (x : E) : ‖reflect P x‖ = ‖x‖ := by
  have hs : ‖reflect P x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, reflect_inner P hP hPP]
  exact le_antisymm (le_of_sq_le_sq hs.le (norm_nonneg _)) (le_of_sq_le_sq hs.ge (norm_nonneg _))

variable (M : E →L[ℂ] E) (hM : ∀ x, ‖M x‖ ≤ ‖x‖) (hc : ∀ x, P (M x) = M (P x))

include hc in
theorem formula (x y : E) :
    2 * inner ℂ (P x) (M (P y)) = inner ℂ x (M y) + inner ℂ x (M (reflect P y)) := by
  change _ = inner ℂ x (M y) + inner ℂ x (M (P y + P y - y))
  rw [hP, hc, hPP, map_sub, map_add, inner_sub_right, inner_add_right, two_mul]
  abel

include hM in
theorem bound (x y : E) : ‖inner ℂ x (M (reflect P y))‖ ≤ ‖x‖ * ‖y‖ := by
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (hM _).trans_eq (reflect_norm P hP hPP y)

include hc hM in
/-- Split a projected test into two correlations and bound the reflected term after an isometry. -/
theorem embedded (J : F →L[ℂ] E) (hJ : ∀ x, ‖J x‖ = ‖x‖) (x y : F) :
    2 * inner ℂ (P (J x)) (M (P (J y))) =
      inner ℂ (J x) (M (J y)) + inner ℂ (J x) (M (reflect P (J y))) ∧
      ‖inner ℂ (J x) (M (reflect P (J y)))‖ ≤ ‖x‖ * ‖y‖ := by
  refine ⟨formula P hP hPP M hc _ _, ?_⟩
  simpa only [hJ] using bound P hP hPP M hM (J x) (J y)

end PhaseReflect

end GoldbachCircleToolkit.OperatorProductRepair
