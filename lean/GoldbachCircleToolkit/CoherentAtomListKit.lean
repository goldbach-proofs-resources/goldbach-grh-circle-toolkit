/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.HermitianFormKit
import GoldbachCircleToolkit.CyclicSupportEnergyKit

/-! Choose one list of labels before testing any of a family of complex arrays against a common input. -/

namespace GoldbachCircleToolkit.CoherentAtomList

open GoldbachCircleToolkit.CyclicSupportEnergy

/-! Bounds on the number of large responses to a single finite input. -/
namespace ListBound
open Finset ColumnGram

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Uniform row control of the absolute Gram matrix bounds the size of a list.
The explicit sign condition on D also covers the empty list. -/
theorem card_mul_sq_le (f : I → V → ℂ) (w : V → ℂ) (B D t : ℝ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ B) (hD : 0 ≤ D)
    (hrow : ∀ i, (∑ k, ‖gram (fun v j => f j v) i k‖) ≤ D)
    (ht : 0 ≤ t) (hlarge : ∀ i, t ≤ ‖∑ v, f i v * w v‖) :
    (Fintype.card I : ℝ) * t ^ 2 ≤ B * D := by
  have hs : (∑ i, ‖∑ v, f i v * w v‖ ^ 2) ≤ D * ∑ v, ‖w v‖ ^ 2 := by
    simpa only [mul_comm] using HermitianForm.finite_finset_duality univ univ f hD
      (fun x => by
        simpa only [mul_comm] using WeightedGram.energy_le (fun v i => f i v) x
          (fun _ => 1) D (fun _ => zero_lt_one) (fun i => by simpa only [mul_one] using hrow i)) w
  calc
    _ = ∑ _i : I, t ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, ‖∑ v, f i v * w v‖ ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ ht (hlarge i) _
    _ ≤ _ := hs.trans ((mul_le_mul_of_nonneg_left hw hD).trans_eq (mul_comm D B))

/-- Unit energy and bounded pairwise coherence yield a list bound whenever
the squared detection threshold exceeds the coherence. -/
theorem card_mul_sub_le (f : I → V → ℂ) (w : V → ℂ) (η t : ℝ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1) (hη : 0 ≤ η)
    (hd : ∀ i, ‖gram (fun v j => f j v) i i‖ ≤ 1)
    (hoff : ∀ i k, i ≠ k → ‖gram (fun v j => f j v) i k‖ ≤ η)
    (ht : 0 ≤ t) (hlarge : ∀ i, t ≤ ‖∑ v, f i v * w v‖) :
    (Fintype.card I : ℝ) * (t ^ 2 - η) ≤ 1 := by
  classical
  have hr (i : I) : (∑ k, ‖gram (fun v j => f j v) i k‖) ≤
      1 + (Fintype.card I : ℝ) * η := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    refine add_le_add (hd i) ?_
    calc
      _ ≤ ∑ _k ∈ univ.erase i, η :=
        sum_le_sum fun k hk => hoff i k (mem_erase.mp hk).1.symm
      _ ≤ ∑ _k : I, η := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hη)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h := card_mul_sq_le f w 1 _ t hw
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hη)) hr ht hlarge
  rw [one_mul, add_comm] at h
  rw [mul_sub, sub_le_iff_le_add, add_comm]
  exact h

end ListBound

/-! A sum bound for positive excesses over the common coherence level. -/
namespace ExcessList
open Finset ColumnGram
open scoped ComplexConjugate

variable {L V : Type*} [Fintype L] [Fintype V]

/-- Squared responses can have different sizes. Only their positive excesses
over the coherence are charged against the unit budget. -/
theorem sum_excess_le (f : L → V → ℂ) (w : V → ℂ) (η : ℝ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1) (hη : 0 ≤ η)
    (hd : ∀ l, ‖∑ v, f l v * conj (f l v)‖ ≤ 1)
    (hoff : ∀ l k, l ≠ k → ‖∑ v, f l v * conj (f k v)‖ ≤ η) :
    (∑ l, max (‖∑ v, f l v * w v‖ ^ 2 - η) 0) ≤ 1 := by
  classical
  let E (l : L) := ‖∑ v, f l v * w v‖ ^ 2
  let S := univ.filter (fun l => η < E l)
  let A (v : V) (i : S) := f i v
  let D := 1 + (Fintype.card S : ℝ) * η
  have hD : 0 ≤ D := add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hη)
  have hr (i : S) : (∑ k, ‖gram A i k‖) ≤ D := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    refine add_le_add (hd i) ?_
    calc
      _ ≤ ∑ _k ∈ univ.erase i, η :=
        sum_le_sum fun k hk => hoff i k (fun he => (mem_erase.mp hk).1 (Subtype.ext he.symm))
      _ ≤ ∑ _k : S, η := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hη)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have he : (∑ i : S, E i) ≤ D := by
    refine le_trans ?_ (mul_le_of_le_one_right hD hw)
    simpa only [E, A, mul_comm] using HermitianForm.finite_finset_duality univ univ
      (fun i v => A v i) hD (fun x => by
        simpa only [mul_comm] using WeightedGram.energy_le A x (fun _ => 1) D
          (fun _ => zero_lt_one) (fun i => by simpa only [mul_one] using hr i)) w
  calc
    _ = ∑ l ∈ S, max (E l - η) 0 := by
      refine (sum_subset (subset_univ S) ?_).symm
      intro l hl h
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun he' => h (mem_filter.mpr ⟨hl, he'⟩)))
    _ = ∑ l ∈ S, (E l - η) :=
      sum_congr rfl fun _ hl => max_eq_left (sub_nonneg.mpr (mem_filter.mp hl).2.le)
    _ = ∑ i : S, (E i - η) := sum_subtype S (fun _ => Iff.rfl) (fun l => E l - η)
    _ ≤ 1 := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_le_iff_le_add]
      exact he

end ExcessList

/-! A uniform exceptional list for arbitrary families of atoms with finite labels. -/
namespace UniformList
open Finset
open scoped ComplexConjugate

variable {L V : Type*} [Fintype L] [Fintype V]

/-- Select one strict witness per bad label. No coherence within a label,
attainment of suprema, or finiteness of the atom sets is required. -/
theorem exists_list (atom : L → Set (V → ℂ)) (w : V → ℂ) (η t : ℝ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1) (hη : 0 ≤ η)
    (hd : ∀ l, ∀ f ∈ atom l, ‖∑ v, f v * conj (f v)‖ ≤ 1)
    (hoff : ∀ l k, l ≠ k → ∀ f ∈ atom l, ∀ g ∈ atom k,
      ‖∑ v, f v * conj (g v)‖ ≤ η)
    (ht : 0 ≤ t) :
    ∃ S : Finset L, (S.card : ℝ) * (t ^ 2 - η) ≤ 1 ∧
      (∀ l ∉ S, ∀ f ∈ atom l, ‖∑ v, f v * w v‖ ≤ t) ∧
      (∀ l ∈ S, ∃ f ∈ atom l, t < ‖∑ v, f v * w v‖) := by
  classical
  let S := univ.filter (fun l => ∃ f ∈ atom l, t < ‖∑ v, f v * w v‖)
  have hex (l : L) (hl : l ∈ S) : ∃ f ∈ atom l, t < ‖∑ v, f v * w v‖ :=
    (mem_filter.mp hl).2
  refine ⟨S, ?_, ?_, hex⟩
  · let F (i : S) := Classical.choose (hex i i.property)
    have hf (i : S) : F i ∈ atom i ∧ t < ‖∑ v, F i v * w v‖ :=
      Classical.choose_spec (hex i i.property)
    have hb := ListBound.card_mul_sub_le F w η t hw hη
      (fun i => hd i (F i) (hf i).1)
      (fun i k hik => hoff i k (fun he => hik (Subtype.ext he)) (F i) (hf i).1 (F k) (hf k).1)
      ht (fun i => (hf i).2.le)
    simpa only [Fintype.card_coe] using hb
  · intro l hl f hf
    exact le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_univ l, f, hf, h⟩)

end UniformList

/-! Average the label incidences against a single common distribution. -/
namespace IncidenceBound
open Finset

variable {I L : Type*} [Fintype I] [Fintype L]
    {p Y : I → ℝ} {R : I → L → ℝ} {h : L → ℝ} {B m e : ℝ}

/-- The incidence array itself may be signed. Only its column averages
are bounded above, and the label weights are fixed across windows. -/
theorem incidence (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hR : ∀ l, ∑ i, p i * R i l ≤ m)
    (hh : ∀ l, 0 ≤ h l) (hh1 : ∑ l, h l ≤ 1)
    (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hY : ∀ i, Y i ^ 2 ≤ B * (e + ∑ l, R i l * h l)) :
    (∑ i, p i * Y i ^ 2) ≤ B * (e + m) ∧
      (∑ i, p i * Y i) ^ 2 ≤ B * (e + m) := by
  have havg : ∑ i, p i * (∑ l, R i l * h l) ≤ m := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    calc
      _ ≤ ∑ l, m * h l := by
        refine sum_le_sum fun l _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hR l) (hh l)
      _ ≤ m := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left hh1 hm).trans_eq (mul_one m)
  have hs : ∑ i, p i * Y i ^ 2 ≤ B * (e + m) := by
    calc
      _ ≤ ∑ i, B * (p i * e + p i * (∑ l, R i l * h l)) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_add, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hY i) (hp i)
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, hp1, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_right havg e) hB
  refine ⟨hs, le_trans ?_ hs⟩
  calc
    _ ≤ (∑ i, p i) * ∑ i, p i * Y i ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hp i)
        (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => by apply le_of_eq; ring)
    _ = _ := by rw [hp1, one_mul]

end IncidenceBound

/-! Use the pointwise window cap on one part and its row energy on the other. -/
namespace RowTransfer
open Finset

variable {J : Type*} [Fintype J] {X : J → Type*} [∀ j, Fintype (X j)]
    {N R M W : ∀ j, X j → ℝ} {E : ∀ j, X j → ℂ} {s A B D : ℝ}

/-- The nonnegative budget D also handles an empty outer family.
No sign assumptions on the remainder R or the majorant M are required. -/
theorem row_transfer (hN : ∀ j χ, 0 ≤ N j χ) (hW : ∀ j χ, 0 ≤ W j χ)
    (hE : ∀ j χ, ‖E j χ‖ ≤ M j χ * W j χ)
    (hM : ∀ j χ, M j χ ≤ N j χ + R j χ) (hs : ∀ j χ, W j χ ≤ s)
    (hD : 0 ≤ D) (hrow : ∀ j, ∑ χ, W j χ ^ 2 ≤ D)
    (hA : ∑ j, (∑ χ, N j χ) ^ 2 ≤ A) (hB : ∑ j, ∑ χ, R j χ ^ 2 ≤ B) :
    ∑ j, (∑ χ, ‖E j χ‖) ^ 2 ≤ 2 * s ^ 2 * A + 2 * D * B := by
  have hsq (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    calc
      _ ≤ (x + y) ^ 2 + (x - y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ j, (2 * s ^ 2 * (∑ χ, N j χ) ^ 2 + 2 * D * ∑ χ, R j χ ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      have hsum : ∑ χ, ‖E j χ‖ ≤ s * ∑ χ, N j χ + ∑ χ, W j χ * R j χ := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun χ _ => (hE j χ).trans ?_
        refine (mul_le_mul_of_nonneg_right (hM j χ) (hW j χ)).trans ?_
        rw [mul_comm, mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (hs j χ) (hN j χ)) _
      have hcs : (∑ χ, W j χ * R j χ) ^ 2 ≤ D * ∑ χ, R j χ ^ 2 :=
        (sum_mul_sq_le_sq_mul_sq univ (W j) (R j)).trans
          (mul_le_mul_of_nonneg_right (hrow j) (sum_nonneg fun _ _ => sq_nonneg _))
      refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hsum 2).trans ?_
      refine (hsq _ _).trans ?_
      rw [mul_pow, ← mul_assoc 2, mul_assoc 2 D]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hcs zero_le_two) _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (mul_nonneg zero_le_two (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two hD))

end RowTransfer

/-! A single character across all windows, with signed contributions. -/
namespace CommonWitness
open Finset

variable {I X : Type*} [Fintype I] {p y e : I → ℝ} {u : I → X → ℝ}
    {S : Finset X} {t ε B s d : ℝ}

/-- The first step works even for unnormalised prices. The positive gap
forces the common table to be nonempty. -/
theorem exists_global (hp : ∀ i, 0 ≤ p i)
    (hrow : ∀ i, y i ≤ e i + ∑ χ ∈ S, u i χ)
    (hy : t ≤ ∑ i, p i * y i) (he : ∑ i, p i * e i ≤ ε) (ht : ε < t) :
    ∃ χ ∈ S, t - ε ≤ (S.card : ℝ) * ∑ i, p i * u i χ := by
  let f (χ : X) := ∑ i, p i * u i χ
  have h : t - ε ≤ ∑ χ ∈ S, f χ := by
    apply sub_le_iff_le_add'.mpr
    refine hy.trans ?_
    calc
      _ ≤ ∑ i, p i * (e i + ∑ χ ∈ S, u i χ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i)
      _ = (∑ i, p i * e i) + ∑ χ ∈ S, f χ := by
        simp only [mul_add, mul_sum, sum_add_distrib]
        rw [sum_comm (s := univ) (t := S)]
      _ ≤ _ := add_le_add_left he _
  have hS : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at h
    exact (sub_pos.mpr ht).not_ge h
  obtain ⟨χ, hχ, hm⟩ := S.exists_max_image f hS
  refine ⟨χ, hχ, h.trans ?_⟩
  simpa only [sum_const, nsmul_eq_mul, f] using
    (sum_le_sum hm : ∑ ψ ∈ S, f ψ ≤ ∑ _ψ ∈ S, f χ)

/-- A lower bound on the mean forces weight on the strict superlevel set
when the threshold is below the cap. The displayed inequality needs no
ordering hypothesis on the threshold and cap. -/
theorem mean_le_tail {v : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hB : ∀ i, v i ≤ B) (hd : d ≤ ∑ i, p i * v i) (s : ℝ) :
    d ≤ s + (B - s) * ∑ i with s < v i, p i := by
  refine hd.trans ?_
  calc
    _ ≤ ∑ i, (s * p i + (B - s) * (if s < v i then p i else 0)) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact (mul_le_mul_of_nonneg_left (hB i) (hp i)).trans_eq (by ring)
      · rename_i hi
        exact (mul_le_mul_of_nonneg_left (le_of_not_gt hi) (hp i)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp1, mul_one, sum_filter]

end CommonWitness

/-! Greedy approximation against an arbitrary set in the unit ball. -/
namespace GreedyFit
variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- One update spends at least the squared correlation, even for a short atom. -/
theorem step (u w : E) (hu : ‖u‖ ≤ 1) :
    ‖w - inner 𝕜 u w • u‖ ^ 2 + ‖inner 𝕜 u w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hm : ‖inner 𝕜 u w • u‖ ≤ ‖inner 𝕜 u w‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  rw [@norm_sub_sq 𝕜, inner_smul_right, ← inner_conj_symm w u, RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2]

/-- The atom subtype enforces membership even for an infinite dictionary.
No compactness or maximizer is needed. -/
theorem approx (S : Set E) (hS : ∀ u ∈ S, ‖u‖ ≤ 1) (t : ℝ) (ht : 0 < t)
    (n : ℕ) (w : E) (hw : ‖w‖ ^ 2 ≤ (n : ℝ) * t ^ 2) :
    ∃ L : List (𝕜 × S), L.length ≤ n ∧
      (L.map (fun p => ‖p.1‖)).sum ≤ ‖w‖ ^ 2 / t ∧
      ‖w - (L.map (fun p => p.1 • (p.2 : E))).sum‖ ≤ ‖w‖ ∧
      ∀ u ∈ S, ‖inner 𝕜 u (w - (L.map (fun p => p.1 • (p.2 : E))).sum)‖ ≤ t := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hw
    have hz : w = 0 := norm_eq_zero.mp (le_antisymm
      (le_of_sq_le_sq (by simpa using hw) le_rfl) (norm_nonneg _))
    exact ⟨[], by simp [hz, ht.le]⟩
  | succ n ih =>
    by_cases h : ∀ u ∈ S, ‖inner 𝕜 u w‖ ≤ t
    · exact ⟨[], by simpa [div_nonneg (sq_nonneg ‖w‖) ht.le] using h⟩
    simp only [not_forall, not_le] at h
    obtain ⟨u, hu, hl⟩ := h
    let c := inner 𝕜 u w
    let r := w - c • u
    have hs : ‖r‖ ^ 2 + ‖c‖ ^ 2 ≤ ‖w‖ ^ 2 := step 𝕜 u w (hS u hu)
    have hr : ‖r‖ ^ 2 ≤ (n : ℝ) * t ^ 2 := by
      rw [Nat.cast_succ, add_mul, one_mul] at hw
      have hc : t ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ ht.le hl.le _
      linarith only [hc, hs, hw]
    obtain ⟨L, hn, ha, hb, hd⟩ := ih r hr
    refine ⟨(c, ⟨u, hu⟩) :: L, Nat.succ_le_succ hn, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, le_div_iff₀ ht, add_mul]
      have hc : ‖c‖ * t ≤ ‖c‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hl.le (norm_nonneg _)
      exact (add_le_add hc ((le_div_iff₀ ht).mp ha)).trans (by rw [add_comm]; exact hs)
    · rw [List.map_cons, List.sum_cons, ← sub_sub]
      exact hb.trans (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hs)
        (norm_nonneg _))
    · rw [List.map_cons, List.sum_cons, ← sub_sub]
      exact hd

end GreedyFit

/-! Splitting a finite complex sum into packets by label. -/
namespace PacketSplit
open Finset ColumnGram
open scoped ComplexConjugate

variable {I V L : Type*} [Fintype I] [Fintype V] [Fintype L] [DecidableEq L]

/-- Only interactions between distinct labels contribute to the error.
No normalisation or orthogonality within a packet is needed. -/
theorem energy_error (label : I → L) (f : I → V → ℂ) (a : I → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i j, label i ≠ label j → ‖∑ v, f i v * conj (f j v)‖ ≤ η) :
    |(∑ l, ∑ v, ‖∑ i with label i = l, a i * f i v‖ ^ 2) -
      ∑ v, ‖∑ i, a i * f i v‖ ^ 2| ≤ η * (∑ i, ‖a i‖) ^ 2 := by
  let A (x : L × V) (i : I) := if label i = x.1 then f i x.2 else 0
  let B (v : V) (i : I) := f i v
  have hA : (∑ l, ∑ v, ‖∑ i with label i = l, a i * f i v‖ ^ 2) =
      ∑ x, ‖∑ i, A x i * a i‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [A, sum_filter, ite_mul, zero_mul]
    simp only [mul_comm]
  have hB : (∑ v, ‖∑ i, a i * f i v‖ ^ 2) = ∑ v, ‖∑ i, B v i * a i‖ ^ 2 := by
    simp only [B, mul_comm]
  have hg (i j : I) : ‖gram A i j - gram B i j‖ ≤ η := by
    have heq : gram A i j = if label j = label i then gram B i j else 0 := by
      unfold gram LargeSieveDispersion.gramEntry
      rw [Fintype.sum_prod_type, sum_eq_single (label i)]
      · by_cases hij : label j = label i <;> simp [A, B, hij]
      · intro l _ hl
        simp [A, Ne.symm hl]
      · simp
    rw [heq]
    split
    · simpa using hη
    · rename_i hij
      simpa [gram, LargeSieveDispersion.gramEntry, Complex.star_def, B] using h i j (Ne.symm hij)
  rw [hA, hB, energy_sub]
  calc
    _ ≤ ∑ i, ∑ j, η * (‖a i‖ * ‖a j‖) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hg i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp only [sq, mul_sum, sum_mul]
      rw [sum_comm]

end PacketSplit

/-! A single choice of signs for a family of complex output coordinates. -/
namespace SignChoice
open Finset

variable {B I : Type*} [Fintype B]

theorem choose_step (y z : B → ℂ) :
    ∃ a : Bool, (∑ b, ‖y b‖ ^ 2) + (∑ b, ‖z b‖ ^ 2) ≤
      ∑ b, ‖y b + (if a then z b else -z b)‖ ^ 2 := by
  have h : (∑ b, ‖y b + z b‖ ^ 2) + (∑ b, ‖y b - z b‖ ^ 2) =
      2 * ((∑ b, ‖y b‖ ^ 2) + ∑ b, ‖z b‖ ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
    ring
  by_cases hp : (∑ b, ‖y b‖ ^ 2) + (∑ b, ‖z b‖ ^ 2) ≤ ∑ b, ‖y b + z b‖ ^ 2
  · exact ⟨true, hp⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
    linarith only [h, hp]

theorem exists_signs_on (s : Finset I) (x : B → ℂ) (h : I → B → ℂ) :
    ∃ σ : I → Bool, (∑ b, ‖x b‖ ^ 2) + (∑ i ∈ s, ∑ b, ‖h i b‖ ^ 2) ≤
      ∑ b, ‖x b + ∑ i ∈ s, (if σ i then h i b else -h i b)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, hs⟩ := ih
    let y (b : B) := x b + ∑ k ∈ s, (if σ k then h k b else -h k b)
    obtain ⟨a, ha⟩ := choose_step y (h i)
    let ρ (k : I) := if k = i then a else σ k
    refine ⟨ρ, ?_⟩
    have he (b : B) : (∑ k ∈ s, (if ρ k then h k b else -h k b)) =
        ∑ k ∈ s, (if σ k then h k b else -h k b) := by
      refine sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      simp only [ρ, hki, ite_false]
    have hei : ρ i = a := by simp [ρ]
    simp only [sum_insert hi, hei, he]
    rw [add_comm (∑ b, ‖h i b‖ ^ 2), ← add_assoc]
    refine le_trans (add_le_add hs (le_refl _)) (ha.trans_eq ?_)
    exact sum_congr rfl fun b _ => by unfold y; rw [add_assoc, add_comm (∑ k ∈ s, _)]

variable [Fintype I]

theorem exists_signs (x : B → ℂ) (h : I → B → ℂ) :
    ∃ σ : I → Bool, (∑ b, ‖x b‖ ^ 2) + (∑ i, ∑ b, ‖h i b‖ ^ 2) ≤
      ∑ b, ‖x b + ∑ i, (if σ i then h i b else -h i b)‖ ^ 2 :=
  exists_signs_on univ x h

/-- Choose one subset giving at least a quarter of the input energy for all outputs together. -/
theorem exists_subset (x : B → ℂ) (h : I → B → ℂ) :
    ∃ σ : I → Bool, (1 / 4 : ℝ) * (∑ i, ∑ b, ‖h i b‖ ^ 2) ≤
      ∑ b, ‖x b + ∑ i, (if σ i then h i b else 0)‖ ^ 2 := by
  obtain ⟨σ, hs⟩ := exists_signs (fun b => 2 * x b + ∑ i, h i b) h
  refine ⟨σ, ?_⟩
  have he (b : B) : 2 * x b + (∑ i, h i b) + (∑ i, (if σ i then h i b else -h i b)) =
      2 * (x b + ∑ i, (if σ i then h i b else 0)) := by
    rw [add_assoc, ← sum_add_distrib, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by cases σ i <;> simp [two_mul]
  have h0 : 0 ≤ ∑ b, ‖2 * x b + ∑ i, h i b‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [he, norm_mul, mul_pow, Complex.norm_ofNat, ← mul_sum] at hs
  linarith only [hs, h0]

end SignChoice

namespace Families
open Finset
open scoped ComplexConjugate

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V]

/-- The list is uniform in all row tables satisfying the two spectral budgets.
Only atoms on the complement of the list are tested in the resulting estimate. -/
theorem joint_list (atom : L → Set (V → ℂ)) (w : V → ℂ) (η t : ℝ)
    (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1) (hη : 0 ≤ η)
    (hd : ∀ l, ∀ f ∈ atom l, ‖∑ v, f v * conj (f v)‖ ≤ 1)
    (hoff : ∀ l k, l ≠ k → ∀ f ∈ atom l, ∀ g ∈ atom k,
      ‖∑ v, f v * conj (g v)‖ ≤ η) (ht : 0 ≤ t) :
    ∃ S : Finset L, (S.card : ℝ) * (t ^ 2 - η) ≤ 1 ∧
      (∀ l ∈ S, ∃ f ∈ atom l, t < ‖∑ v, f v * w v‖) ∧
      ∀ (J : Type) [Fintype J] (X : J → Type) [∀ j, Fintype (X j)]
        (tag : ∀ j, X j → L) (E : ∀ j, X j → ℂ)
        (N R W : ∀ j, X j → ℝ) (A B D : ℝ),
        (∀ j k, 0 ≤ N j k) → (∀ j k, 0 ≤ W j k) →
        (∀ j k, ‖E j k‖ ≤ (N j k + R j k) * W j k) →
        (∀ j k, ∃ f ∈ atom (tag j k), W j k ≤ ‖∑ v, f v * w v‖) →
        0 ≤ D → (∀ j, ∑ k, W j k ^ 2 ≤ D) →
        (∑ j, (∑ k, N j k) ^ 2 ≤ A) → (∑ j, ∑ k, R j k ^ 2 ≤ B) →
        ∑ j, (∑ k with tag j k ∉ S, ‖E j k‖) ^ 2 ≤ 2 * t ^ 2 * A + 2 * D * B := by
  obtain ⟨S, hsize, hsmall, hlarge⟩ :=
    UniformList.exists_list atom w η t hw hη hd hoff ht
  refine ⟨S, hsize, hlarge, ?_⟩
  intro J _ X _ tag E N R W A B D hn hw' he hatom hD hrow hA hB
  let W' : ∀ j, X j → ℝ := fun j k => if tag j k ∉ S then W j k else 0
  let E' : ∀ j, X j → ℂ := fun j k => if tag j k ∉ S then E j k else 0
  have hn' : ∀ j k, 0 ≤ W' j k := fun j k => by
    dsimp only [W']; split
    · exact hw' j k
    · exact le_rfl
  have he' : ∀ j k, ‖E' j k‖ ≤ (N j k + R j k) * W' j k := by
    intro j k
    by_cases hh : tag j k ∈ S
    · simp [E', W', hh]
    · simpa [E', W', hh] using he j k
  have hcap : ∀ j k, W' j k ≤ t := by
    intro j k
    obtain ⟨f, hf, hle⟩ := hatom j k
    dsimp only [W']; split
    · exact hle.trans (hsmall _ ‹_› f hf)
    · exact ht
  have hr : ∀ j, ∑ k, W' j k ^ 2 ≤ D := by
    intro j
    refine le_trans (sum_le_sum fun k _ => ?_) (hrow j)
    dsimp only [W']; split
    · exact le_rfl
    · simpa using sq_nonneg (W j k)
  have h := RowTransfer.row_transfer hn hn' he' (fun _ _ => le_rfl) hcap hD hr hA hB
  have hx (j : J) : ∑ k, ‖E' j k‖ = ∑ k with tag j k ∉ S, ‖E j k‖ := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases hmem : tag j k ∈ S <;> simp [E', hmem]
  simp only [hx] at h
  exact h

omit [Fintype L] [DecidableEq L] in
/-- The same signed witness works across windows with a positive price tail. -/
theorem signed_witness {I : Type*} [Fintype I] (S : Finset L) (p y e : I → ℝ)
    (u : I → L → ℝ) (t ε B s : ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hrow : ∀ i, y i ≤ e i + ∑ l ∈ S, u i l)
    (hy : t ≤ ∑ i, p i * y i) (he : ∑ i, p i * e i ≤ ε) (ht : ε < t)
    (hc : ∀ i l, u i l ≤ B) :
    ∃ l ∈ S, t - ε ≤ (S.card : ℝ) *
      (s + (B - s) * ∑ i with s < u i l, p i) := by
  obtain ⟨l, hl, hd⟩ := CommonWitness.exists_global hp hrow hy he ht
  refine ⟨l, hl, hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact CommonWitness.mean_le_tail hp hp1 (fun i => hc i l) le_rfl s

omit [DecidableEq L] in
/-- Once one representative per label bounds the local tests, the maximum
weighted incidence controls both the energy and the signed average. -/
theorem joint_incidence {I : Type*} [Fintype I] (f : L → V → ℂ) (w : V → ℂ)
    (η : ℝ) (hw : (∑ v, ‖w v‖ ^ 2) ≤ 1) (hη : 0 ≤ η)
    (hd : ∀ l, ‖∑ v, f l v * conj (f l v)‖ ≤ 1)
    (hoff : ∀ l k, l ≠ k → ‖∑ v, f l v * conj (f k v)‖ ≤ η)
    (p Y : I → ℝ) (R : I → L → ℝ) (B m e : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hR : ∀ l, ∑ i, p i * R i l ≤ m) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hY : ∀ i, Y i ^ 2 ≤ B * (e + ∑ l, R i l * max (‖∑ v, f l v * w v‖ ^ 2 - η) 0)) :
    (∑ i, p i * Y i ^ 2) ≤ B * (e + m) ∧ (∑ i, p i * Y i) ^ 2 ≤ B * (e + m) :=
  IncidenceBound.incidence hp hp1 hR (fun _ => le_max_right _ _)
    (ExcessList.sum_excess_le f w η hw hη hd hoff) hB hm hY
end Families

end GoldbachCircleToolkit.CoherentAtomList
