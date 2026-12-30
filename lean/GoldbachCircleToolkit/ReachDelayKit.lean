import Mathlib

/-!
# Second moments of directed reach times

At each vertex one may either hit a target directly or take an internal step.
Assume that the vertices missing each fixed target induce an acyclic graph,
expressed by the existence of sinks in all nonempty subsets. Then the total
squared delay over targets is controlled by the number of vertices and the
per-vertex budgets for missed targets. The budgets can vary by vertex, and
the targets can have arbitrary nonnegative weights.

The method selects a sink from each nonempty level of the search. Its entire
out-neighborhood lies in a single layer of the search. Cauchy–Schwarz charges
the square of the number of selected sinks to their reciprocal degrees.

Author: allezgavin. Inspired by the sink argument in the author's published
Goldbach Proofs commit 257ddeb9a912850969361609ae2aa1786244c039.
-/

namespace GoldbachCircleToolkit.ReachDelayKit

open Finset
open scoped Classical

variable {α β : Type*}

/-- A direct hit costs one step. Each prior move costs one further step. -/
def Reaches (out : α → Finset α) (hit : α → β → Prop) (z : β) : ℕ → α → Prop
  | 0, _ => False
  | t + 1, x => hit x z ∨ ∃ y ∈ out x, Reaches out hit z t y

/-- Vertices that have not reached the target within the specified step budget. -/
noncomputable def waiting (G : Finset α) (out : α → Finset α)
    (hit : α → β → Prop) (z : β) (t : ℕ) : Finset α :=
  G.filter fun x => ¬ Reaches out hit z t x

/-- Every nonempty subset of vertices missing this target directly has a sink. -/
def HasSinks (G : Finset α) (out : α → Finset α)
    (hit : α → β → Prop) (z : β) : Prop :=
  ∀ U ⊆ G, U.Nonempty → (∀ x ∈ U, ¬ hit x z) →
    ∃ x ∈ U, ∀ y ∈ out x, y ∉ U

variable {G : Finset α} {out : α → Finset α} {hit : α → β → Prop} {z : β}

theorem Reaches.step {t : ℕ} {x : α} (h : Reaches out hit z t x) :
    Reaches out hit z (t + 1) x := by
  induction t generalizing x with
  | zero => exact False.elim h
  | succ t ih =>
    rcases h with h | ⟨y, hy, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, ih h⟩

private theorem shrinking (t : ℕ) :
    waiting G out hit z (t + 1) ⊆ waiting G out hit z t := by
  intro x hx
  obtain ⟨hx, hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, fun h => hm h.step⟩

/-- Pick one distinct missed vertex at each step. Its outgoing neighbors are all
lost from the waiting set at that step, so we can pay for them without overlap. -/
theorem select_sinks (hclosed : ∀ x ∈ G, out x ⊆ G)
    (hs : HasSinks G out hit z) (hpos : ∀ x ∈ G, ¬ hit x z → (out x).Nonempty)
    (t : ℕ) (h : (waiting G out hit z t).Nonempty) :
    ∃ S ⊆ G, S.card = t ∧ (∀ x ∈ S, ¬ hit x z) ∧
      (∀ x ∈ S, x ∉ waiting G out hit z (t + 1)) ∧
      (∑ x ∈ S, (out x).card) + (waiting G out hit z t).card ≤ G.card := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp, by simp, by simp [waiting, Reaches]⟩
  | succ t ih =>
    obtain ⟨S, hS, hn, hm, he, hb⟩ := ih (h.mono (shrinking t))
    have aux (u : α) (hu : u ∈ waiting G out hit z (t + 1)) :
        ¬ hit u z ∧ ∀ y ∈ out u, ¬ Reaches out hit z t y := by
      simpa only [Reaches, not_or, not_exists, not_and] using (mem_filter.mp hu).2
    obtain ⟨x, hx, hsink⟩ := hs _ (filter_subset _ _) h (fun u hu => (aux u hu).1)
    have hxG := (mem_filter.mp hx).1
    have hxm := (aux x hx).1
    have hmem : x ∉ S := fun hh => he x hh hx
    have ho : out x ⊆ waiting G out hit z t \ waiting G out hit z (t + 1) := by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hclosed x hxG hy, (aux x hx).2 y hy⟩, hsink y hy⟩
    refine ⟨insert x S, insert_subset hxG hS, by rw [card_insert_of_notMem hmem, hn],
      ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | h'
      · exact hxm
      · exact hm _ h'
    · intro u hu
      rcases mem_insert.mp hu with rfl | h'
      case inr => exact fun h'' => he _ h' (shrinking (t + 1) h'')
      obtain ⟨y, hy⟩ := hpos u hxG hxm
      intro hw
      exact hsink y hy (mem_filter.mpr ⟨hclosed u hxG hy,
        fun h' => (mem_filter.mp hw).2 (Or.inr ⟨y, hy, h'⟩)⟩)
    · rw [sum_insert hmem]
      have h1 := card_le_card ho
      have h2 := card_sdiff_add_card_eq_card (shrinking (G := G) (out := out)
        (hit := hit) (z := z) t)
      omega

/-- One target's squared delay costs at most the number of vertices already served
times the sum of reciprocal outdegrees over vertices missing the target. -/
theorem delay_le (hclosed : ∀ x ∈ G, out x ⊆ G) (hs : HasSinks G out hit z)
    (hpos : ∀ x ∈ G, ¬ hit x z → (out x).Nonempty)
    (t : ℕ) (h : (waiting G out hit z t).Nonempty) :
    (t : ℝ) ^ 2 ≤ ((G.card - (waiting G out hit z t).card : ℕ) : ℝ) *
      ∑ x ∈ G, if hit x z then 0 else ((out x).card : ℝ)⁻¹ := by
  obtain ⟨S, hS, hn, hm, _, hb⟩ := select_sinks hclosed hs hpos t h
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun _ => (1 : ℝ))
    (f := fun x => ((out x).card : ℝ)) (g := fun x => ((out x).card : ℝ)⁻¹)
    (fun x _ => by positivity) (fun x _ => by positivity) (by
      intro x hx
      have hd : ((out x).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (hpos x (hS hx) (hm x hx))).ne'
      rw [one_pow, mul_inv_cancel₀ hd])
  simp only [sum_const, nsmul_eq_mul, mul_one, hn] at cs
  refine cs.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact_mod_cast (Nat.le_sub_of_add_le hb)
  · calc
      _ = ∑ x ∈ S, if hit x z then 0 else ((out x).card : ℝ)⁻¹ :=
        sum_congr rfl fun x hx => (ite_eq_right (hm x hx)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by split <;> positivity

/-- Targets may have different masses and time budgets. Each vertex receives
a nonnegative allowance `cap x` per internal edge for the mass it misses.
The time budget may be zero, even when there are no vertices. -/
theorem secondMoment {T : Finset β}
    (hclosed : ∀ x ∈ G, out x ⊆ G) (hs : ∀ z ∈ T, HasSinks G out hit z)
    (w : β → ℝ) (hw : ∀ z ∈ T, 0 ≤ w z)
    (cap : α → ℝ) (hc : ∀ x ∈ G, 0 ≤ cap x)
    (hb : ∀ x ∈ G, (∑ z ∈ T with ¬ hit x z, w z) ≤ cap x * (out x).card)
    (d : β → ℕ) (hd : ∀ z ∈ T, 0 < d z → (waiting G out hit z (d z)).Nonempty) :
    (∑ z ∈ T, w z * (d z : ℝ) ^ 2) ≤ ((G.card - 1 : ℕ) : ℝ) * ∑ x ∈ G, cap x := by
  let fee (x : α) (z : β) : ℝ := if hit x z then 0 else ((out x).card : ℝ)⁻¹
  have fp (x : α) (z : β) : 0 ≤ fee x z := by unfold fee; split <;> positivity
  have col (z : β) (hz : z ∈ T) :
      w z * (d z : ℝ) ^ 2 ≤ ((G.card - 1 : ℕ) : ℝ) * ∑ x ∈ G, w z * fee x z := by
    have hn := hw z hz
    have hf : 0 ≤ ∑ x ∈ G, w z * fee x z := sum_nonneg fun x _ => mul_nonneg hn (fp x z)
    rcases hn.eq_or_lt with he | hp
    · exact le_trans (le_of_eq (by rw [← he, zero_mul])) (mul_nonneg (Nat.cast_nonneg _) hf)
    rcases (Nat.zero_le (d z)).eq_or_lt with he | hp'
    · exact le_trans (le_of_eq (by rw [← he, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero])) (mul_nonneg (Nat.cast_nonneg _) hf)
    have pos (x : α) (hx : x ∈ G) (hm : ¬ hit x z) : (out x).Nonempty := by
      have hm' := single_le_sum (f := w) (s := T.filter fun y => ¬ hit x y)
        (fun y hy => hw y (mem_filter.mp hy).1) (mem_filter.mpr ⟨hz, hm⟩)
      have hpos := hp.trans_le (hm'.trans (hb x hx))
      by_contra! h
      simp [h] at hpos
    have hnw := hd z hz hp'
    have he : ((G.card - (waiting G out hit z (d z)).card : ℕ) : ℝ) ≤
        ((G.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left (card_pos.mpr hnw) G.card
    refine (mul_le_mul_of_nonneg_left (delay_le hclosed (hs z hz) pos _ hnw) hn).trans ?_
    rw [mul_left_comm, mul_sum (a := w z)]
    exact mul_le_mul_of_nonneg_right he hf
  have row (x : α) (hx : x ∈ G) : (∑ z ∈ T, w z * fee x z) ≤ cap x := by
    calc
      _ = (∑ z ∈ T with ¬ hit x z, w z) * ((out x).card : ℝ)⁻¹ := by
        rw [sum_filter, sum_mul]
        refine sum_congr rfl fun z _ => ?_
        by_cases h : hit x z <;> simp [fee, h]
      _ ≤ cap x * (out x).card * ((out x).card : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (hb x hx) (by positivity)
      _ ≤ _ := by
        by_cases h : ((out x).card : ℝ) = 0
        · simpa [h] using hc x hx
        · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]
  refine (sum_le_sum col).trans ?_
  rw [← mul_sum, sum_comm (s := T)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum row) (by positivity)

/-- Count targets still missed by at least one vertex after `t` steps.
In this version each internal edge permits at most `a` direct misses. -/
theorem late_count {T : Finset β} (hclosed : ∀ x ∈ G, out x ⊆ G)
    (hs : ∀ z ∈ T, HasSinks G out hit z)
    (a : ℕ) (hb : ∀ x ∈ G, (T.filter fun z => ¬ hit x z).card ≤ a * (out x).card)
    (t : ℕ) :
    (T.filter fun z => (waiting G out hit z t).Nonempty).card * t ^ 2 ≤
      (G.card - 1) * (G.card * a) := by
  let d := fun z => if (waiting G out hit z t).Nonempty then t else 0
  have hd (z : β) (_hz : z ∈ T) (hp : 0 < d z) : (waiting G out hit z (d z)).Nonempty := by
    by_cases h : (waiting G out hit z t).Nonempty
    · simp only [d, h, ↓reduceIte]
    · simp [d, h] at hp
  have h := secondMoment hclosed hs (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ => a) (fun _ _ => Nat.cast_nonneg _) (by
      intro x hx
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hb x hx) d hd
  have he : (∑ z ∈ T, (1 : ℝ) * (d z : ℝ) ^ 2) =
      (∑ z ∈ T with (waiting G out hit z t).Nonempty, (t : ℝ) ^ 2) := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    unfold d
    split <;> simp
  rw [he, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  exact_mod_cast h

/-- Under the sink hypothesis a target can be reached from every vertex in
at most the number of vertices, provided that no terminal vertex misses it. -/
theorem all_reach (hclosed : ∀ x ∈ G, out x ⊆ G) (hs : HasSinks G out hit z)
    (hpos : ∀ x ∈ G, ¬ hit x z → (out x).Nonempty) :
    ∀ x ∈ G, Reaches out hit z G.card x := by
  intro x hx
  by_contra h
  have hw : (waiting G out hit z G.card).Nonempty := ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
  obtain ⟨S, hS, hn, hm, _, hb⟩ := select_sinks hclosed hs hpos _ hw
  have ho : S.card ≤ ∑ x ∈ S, (out x).card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_le_sum (s := S) (f := fun _ => 1) (g := fun x => (out x).card)
        fun x hx => card_pos.mpr (hpos x (hS hx) (hm x hx)))
  have hw' := card_pos.mpr hw
  omega

end GoldbachCircleToolkit.ReachDelayKit
