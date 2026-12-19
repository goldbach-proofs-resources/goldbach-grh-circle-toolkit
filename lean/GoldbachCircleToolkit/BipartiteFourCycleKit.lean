import Mathlib

/-!
# A local bound for selected four-cycles in a bipartite graph

Let a bipartite graph have m edges, with degrees at most D on the left
and E on the right. Select ordered four-cycles. Suppose every pair of
vertex sets A, B contains at most Q |A| |B| selected cycles. Then the
cube of their total number is at most 2 Q m³ D² E².

The two sides may have different vertex types. Repeated vertices are
allowed. To count only proper cycles, omit the other pairs when making
the selection. The proof counts a third common neighbour with weights
depending on the two codegrees it forms.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.BipartiteFourCycle

open Finset
open scoped Classical

noncomputable section

variable {α β ι : Type*}

private theorem cubic_sum (I : Finset ι) (f a b c : ι → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (h : ∀ i ∈ I, f i ^ 3 ≤ a i * b i * c i) :
    (∑ i ∈ I, f i) ^ 3 ≤ (∑ i ∈ I, a i) * (∑ i ∈ I, b i) * ∑ i ∈ I, c i := by
  let u i := Real.sqrt (a i * b i)
  let v i := Real.sqrt (c i * f i)
  have eu (i) (hi : i ∈ I) : u i ^ 2 = a i * b i :=
    Real.sq_sqrt (mul_nonneg (ha i hi) (hb i hi))
  have ev (i) (hi : i ∈ I) : v i ^ 2 = c i * f i :=
    Real.sq_sqrt (mul_nonneg (hc i hi) (hf i hi))
  have key (i) (hi : i ∈ I) : f i ^ 2 ≤ u i * v i := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, eu i hi, ev i hi, ← mul_assoc]
    exact (show (f i ^ 2) ^ 2 = f i ^ 3 * f i by ring).le.trans
      (mul_le_mul_of_nonneg_right (h i hi) (hf i hi))
  have first := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i _ => show 0 ≤ u i from Real.sqrt_nonneg _)
    (fun i _ => show 0 ≤ v i from Real.sqrt_nonneg _) key
  have second := sum_sq_le_sum_mul_sum_of_sq_le_mul I ha hb (fun i hi => (eu i hi).le)
  have third := sum_sq_le_sum_mul_sum_of_sq_le_mul I hc hf (fun i hi => (ev i hi).le)
  rcases (sum_nonneg hf).eq_or_lt with e | pos
  · rw [← e, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (mul_nonneg (sum_nonneg ha) (sum_nonneg hb)) (sum_nonneg hc)
  apply le_of_mul_le_mul_right _ pos
  have top := pow_le_pow_left₀ (sq_nonneg _) first 2
  rw [mul_pow] at top
  rw [show (∑ i ∈ I, f i) ^ 3 * (∑ i ∈ I, f i) =
    ((∑ i ∈ I, f i) ^ 2) ^ 2 by ring, mul_assoc _ (∑ i ∈ I, c i)]
  exact top.trans (mul_le_mul second third (sq_nonneg _)
    (mul_nonneg (sum_nonneg ha) (sum_nonneg hb)))

private def score (q : β → β → ℕ) (w : β) (p : β × β) :=
  min (q w p.1) (q w p.2)

private def inverseMass (U : Finset β) (q : β → β → ℕ) : ℝ :=
  ∑ w ∈ U, ∑ x ∈ U, (q w x : ℝ)⁻¹

private def directMass (U : Finset β) (S : Finset (β × β)) (q : β → β → ℕ) : ℝ :=
  ∑ w ∈ U, ∑ p ∈ S, (score q w p : ℝ)

private theorem inverse_pair (U : Finset β) (S : Finset (β × β)) (q : β → β → ℕ)
    (sub : S ⊆ U ×ˢ U) (w : β) :
    (∑ p ∈ S, (score q w p : ℝ)⁻¹) ≤ 2 * U.card * ∑ x ∈ U, (q w x : ℝ)⁻¹ := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  have bound (p : β × β) : (score q w p : ℝ)⁻¹ ≤ (q w p.1 : ℝ)⁻¹ + (q w p.2 : ℝ)⁻¹ := by
    unfold score
    rcases le_total (q w p.1) (q w p.2) with e | e
    · rw [min_eq_left e]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right e]
    exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum (fun p _ => bound p)).trans_eq
  rw [sum_add_distrib, sum_product, sum_product]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  ring

private theorem one_row (U : Finset β) (S : Finset (β × β)) (q : β → β → ℕ)
    (sub : S ⊆ U ×ˢ U) (pos : ∀ w ∈ U, ∀ x ∈ U, 0 < q w x) :
    (S.card : ℝ) ^ 3 ≤ (2 * U.card) * inverseMass U q * directMass U S q := by
  let T := U ×ˢ S
  let t := fun z : β × β × β => (score q z.1 z.2 : ℝ)
  have tp (z) (hz : z ∈ T) : 0 < t z := by
    obtain ⟨w, p⟩ := mem_product.mp hz
    obtain ⟨a, b⟩ := mem_product.mp (sub p)
    exact Nat.cast_pos.mpr (lt_min (pos _ w _ a) (pos _ w _ b))
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul T (r := fun _ => (1 : ℝ))
    (fun z _ => show 0 ≤ (t z)⁻¹ from by unfold t; positivity)
    (fun z _ => show 0 ≤ t z from Nat.cast_nonneg _)
    (fun z hz => by rw [one_pow, inv_mul_cancel₀ (tp z hz).ne'])
  have size : (S.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast (card_le_card sub).trans_eq (card_product U U)
  have inv : (∑ z ∈ T, (t z)⁻¹) ≤ (2 * U.card) * inverseMass U q := by
    rw [inverseMass, mul_sum, show T = U ×ˢ S from rfl, sum_product]
    exact sum_le_sum (fun w _ => inverse_pair U S q sub w)
  rw [sum_const, nsmul_eq_mul, mul_one, show T = U ×ˢ S from rfl, card_product,
    Nat.cast_mul] at cs
  have cost : (∑ z ∈ U ×ˢ S, t z) = directMass U S q := by rw [sum_product]; rfl
  calc
    _ = (S.card : ℝ) ^ 2 * S.card := by ring
    _ ≤ (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by gcongr
    _ = ((U.card : ℝ) * S.card) ^ 2 := by ring
    _ ≤ _ := cs.trans (mul_le_mul inv cost.le
      (sum_nonneg fun z _ => Nat.cast_nonneg _) (by unfold inverseMass; positivity))

private theorem flip_sum (I : Finset ι) (Y : Finset β) (U : ι → Finset β)
    (sub : ∀ i ∈ I, U i ⊆ Y) (f : ι → β → ℝ) :
    ∑ i ∈ I, ∑ w ∈ U i, f i w =
      ∑ w ∈ Y, ∑ i ∈ I with w ∈ U i, f i w := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub i hi)]

private theorem inverse_total (I : Finset ι) (Y : Finset β)
    (U : ι → Finset β) (q : β → β → ℕ)
    (sub : ∀ i ∈ I, U i ⊆ Y)
    (counts : ∀ w ∈ Y, ∀ x ∈ Y,
      (I.filter fun i => w ∈ U i ∧ x ∈ U i).card ≤ (q w x) ^ 2) :
    ∑ i ∈ I, inverseMass (U i) q ≤ ∑ w ∈ Y, ∑ x ∈ Y, (q w x : ℝ) := by
  unfold inverseMass
  rw [flip_sum I Y U sub (fun i w => ∑ x ∈ U i, (q w x : ℝ)⁻¹)]
  apply sum_le_sum
  intro w hw
  rw [flip_sum _ Y U (fun i hi => sub i (mem_filter.mp hi).1) (fun _ x => (q w x : ℝ)⁻¹)]
  apply sum_le_sum
  intro x hx
  rw [filter_filter, sum_const, nsmul_eq_mul]
  have h : (((I.filter fun i => w ∈ U i ∧ x ∈ U i).card : ℕ) : ℝ) ≤ (q w x : ℝ) ^ 2 := by
    exact_mod_cast counts w hw x hx
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (q w x : ℝ)⁻¹)).trans
  rcases eq_or_ne (q w x : ℝ) 0 with e | e
  · simp [e]
  rw [sq, mul_assoc, mul_inv_cancel₀ e, mul_one]

private theorem sum_levels (Y : Finset β) (q : β → ℕ) (N : ℕ)
    (hi : ∀ x ∈ Y, q x ≤ N) :
    (∑ x ∈ Y, (q x : ℝ)) =
      ∑ k ∈ range N, ((Y.filter fun x => k < q x).card : ℝ) := by
  have show_card (k : ℕ) : ((Y.filter fun x => k < q x).card : ℝ) =
      ∑ x ∈ Y, if k < q x then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [show_card]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have e : (range N).filter (fun k => k < q x) = range (q x) := by
    ext k
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hk => ⟨hk.trans_le (hi x hx), hk⟩⟩
  rw [← sum_filter, e, sum_const, card_range, nsmul_eq_mul, mul_one]

private theorem direct_total (I : Finset ι) (Y : Finset β) (U : ι → Finset β)
    (S : ι → Finset (β × β)) (q : β → β → ℕ) (K : β → ℝ)
    (sub : ∀ i ∈ I, U i ⊆ Y) (sel : ∀ i ∈ I, S i ⊆ U i ×ˢ U i)
    (localBound : ∀ w ∈ Y, ∀ B ⊆ Y,
      (∑ i ∈ I with w ∈ U i, ((S i ∩ (B ×ˢ B)).card : ℝ)) ≤ K w * B.card) :
    ∑ i ∈ I, directMass (U i) (S i) q ≤
      ∑ w ∈ Y, K w * ∑ x ∈ Y, (q w x : ℝ) := by
  unfold directMass
  rw [flip_sum I Y U sub (fun i w => ∑ p ∈ S i, (score q w p : ℝ))]
  apply sum_le_sum
  intro w hw
  let N := Y.sup (q w)
  let B := fun k => Y.filter fun x => k < q w x
  have cap (x) (hx : x ∈ Y) : q w x ≤ N := le_sup hx
  have term (i) (hi : i ∈ I) :
      ∑ p ∈ S i, (score q w p : ℝ) = ∑ k ∈ range N, ((S i ∩ (B k ×ˢ B k)).card : ℝ) := by
    have on (p) (hp : p ∈ S i) : p.1 ∈ Y ∧ p.2 ∈ Y :=
      (mem_product.mp (sel i hi hp)).imp (fun h => sub i hi h) (fun h => sub i hi h)
    rw [sum_levels (S i) (score q w) N
      (fun p hp => le_trans (min_le_left _ _) (cap _ (on p hp).1))]
    apply sum_congr rfl
    intro k _
    have e : (S i).filter (fun p => k < score q w p) = S i ∩ (B k ×ˢ B k) := by
      ext p
      simp only [mem_inter, mem_product, B, mem_filter, score, lt_min_iff]
      exact ⟨fun ⟨a, u, v⟩ => ⟨a, ⟨(on p a).1, u⟩, (on p a).2, v⟩,
        fun ⟨a, ⟨_, u⟩, _, v⟩ => ⟨a, u, v⟩⟩
    rw [e]
  rw [sum_congr rfl (fun i hi => term i (mem_filter.mp hi).1), sum_comm,
    sum_levels Y _ N cap, mul_sum]
  exact sum_le_sum fun k _ => localBound w hw (B k) (filter_subset ..)

/-- Count selections from squares of sets. Pair multiplicities are
bounded by squared entries of q. The local estimate only needs the
indices whose set contains a given witness w. -/
theorem selection_bound (I : Finset ι) (Y : Finset β) (U : ι → Finset β)
    (S : ι → Finset (β × β)) (q : β → β → ℕ) (K : β → ℝ)
    (sub : ∀ i ∈ I, U i ⊆ Y) (sel : ∀ i ∈ I, S i ⊆ U i ×ˢ U i)
    (counts : ∀ w ∈ Y, ∀ x ∈ Y,
      (I.filter fun i => w ∈ U i ∧ x ∈ U i).card ≤ (q w x) ^ 2)
    (localBound : ∀ w ∈ Y, ∀ B ⊆ Y,
      (∑ i ∈ I with w ∈ U i, ((S i ∩ (B ×ˢ B)).card : ℝ)) ≤ K w * B.card) :
    (∑ i ∈ I, ((S i).card : ℝ)) ^ 3 ≤
      2 * (∑ i ∈ I, ((U i).card : ℝ)) * (∑ w ∈ Y, ∑ x ∈ Y, (q w x : ℝ)) *
        ∑ w ∈ Y, K w * ∑ x ∈ Y, (q w x : ℝ) := by
  have pos (i) (hi : i ∈ I) (w) (hw : w ∈ U i) (x) (hx : x ∈ U i) : 0 < q w x := by
    have h := lt_of_lt_of_le (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hw, hx⟩⟩)
      (counts w (sub i hi hw) x (sub i hi hx))
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h
  apply le_trans (cubic_sum I _ (fun i => 2 * ((U i).card : ℝ))
    (fun i => inverseMass (U i) q) (fun i => directMass (U i) (S i) q)
    (by intros; positivity) (by intros; positivity)
    (by intros; unfold inverseMass; positivity)
    (by intros; unfold directMass; positivity)
    (fun i hi => one_row _ _ _ (sel i hi) (pos i hi)))
  rw [← mul_sum]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (inverse_total I Y U q sub counts) (by positivity))
    (direct_total I Y U S q K sub sel localBound) (by unfold directMass; positivity)
    (by positivity)

/-- The graph is given by its right vertex set Y and the left neighbours
G w of each w in Y. This is the common neighbourhood of two left vertices. -/
def commonRight (Y : Finset β) (G : β → Finset α) (p : α × α) :=
  Y.filter fun w => p.1 ∈ G w ∧ p.2 ∈ G w

/-- Number of common left neighbours. -/
def codegree (G : β → Finset α) (w x : β) := (G w ∩ G x).card

/-- The chosen right pairs for the ordered left pair p belong to its
common neighbourhood squared. No symmetry is required of the selection. -/
def IsSelection (X : Finset α) (Y : Finset β) (G : β → Finset α)
    (S : α × α → Finset (β × β)) : Prop :=
  ∀ p ∈ X ×ˢ X, S p ⊆ commonRight Y G p ×ˢ commonRight Y G p

/-- A uniform bound on restrictions of the selection to vertex subsets. -/
def LocalBound (X : Finset α) (Y : Finset β) (S : α × α → Finset (β × β)) (Q : ℝ) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ Y,
    (∑ p ∈ A ×ˢ A, ((S p ∩ (B ×ˢ B)).card : ℝ)) ≤ Q * A.card * B.card

variable {X : Finset α} {Y : Finset β} {G : β → Finset α}
    {S : α × α → Finset (β × β)} {Q D E : ℝ}

private theorem common_filter (onX : ∀ w ∈ Y, G w ⊆ X) {w : β} (hw : w ∈ Y) :
    (X ×ˢ X).filter (fun p => w ∈ commonRight Y G p) = G w ×ˢ G w := by
  ext p
  simp only [mem_filter, commonRight, mem_product]
  exact ⟨fun h => h.2.2, fun ⟨a, b⟩ => ⟨⟨onX w hw a, onX w hw b⟩, hw, a, b⟩⟩

private theorem sum_common (onX : ∀ w ∈ Y, G w ⊆ X) :
    ∑ p ∈ X ×ˢ X, ((commonRight Y G p).card : ℝ) = ∑ w ∈ Y, ((G w).card : ℝ) ^ 2 := by
  have h := flip_sum (X ×ˢ X) Y (commonRight Y G) (fun _ _ => filter_subset ..)
    (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  apply sum_congr rfl
  intro w hw
  rw [common_filter onX hw, card_product, Nat.cast_mul, sq]

/-- A version with the actual second moments of the degrees and a
degree-weighted codegree sum. The number of cycles counts ordered choices. -/
theorem four_cycle_moments (onX : ∀ w ∈ Y, G w ⊆ X)
    (sel : IsSelection X Y G S) (bound : LocalBound X Y S Q) :
    (∑ p ∈ X ×ˢ X, ((S p).card : ℝ)) ^ 3 ≤
      2 * (∑ w ∈ Y, ((G w).card : ℝ) ^ 2) * (∑ w ∈ Y, ∑ x ∈ Y, (codegree G w x : ℝ)) *
        ∑ w ∈ Y, (Q * (G w).card) * ∑ x ∈ Y, (codegree G w x : ℝ) := by
  rw [← sum_common onX]
  apply selection_bound (X ×ˢ X) Y (commonRight Y G) S (codegree G)
    (fun w => Q * (G w).card) (fun _ _ => filter_subset ..) sel
  · intro w hw x hx
    rw [← filter_filter, common_filter onX hw, codegree, sq, ← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨a, b⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨c, d⟩ := (mem_filter.mp (mem_filter.mp hp).2).2
    exact mem_product.mpr ⟨mem_inter.mpr ⟨a, c⟩, mem_inter.mpr ⟨b, d⟩⟩
  intro w hw B hB
  rw [common_filter onX hw]
  exact bound _ (onX w hw) B hB

private theorem codegree_row (onX : ∀ w ∈ Y, G w ⊆ X)
    (left : ∀ a ∈ X, ((Y.filter fun x => a ∈ G x).card : ℝ) ≤ D)
    {w : β} (hw : w ∈ Y) :
    ∑ x ∈ Y, (codegree G w x : ℝ) ≤ D * (G w).card := by
  calc
    _ = ∑ x ∈ Y, ∑ a ∈ G w, if a ∈ G x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
      rfl
    _ = ∑ a ∈ G w, ((Y.filter fun x => a ∈ G x).card : ℝ) := by
      rw [sum_comm]
      simp only [sum_boole]
    _ ≤ ∑ _a ∈ G w, D := sum_le_sum fun a ha => left a (onX w hw ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The sum of the right degrees. -/
def edgeCount (Y : Finset β) (G : β → Finset α) := ∑ w ∈ Y, (G w).card

/-- A bipartite graph with m edges and degree bounds D and E on the
two sides has at most (2 Q m³ D² E²)^(1/3) selected ordered four-cycles
under the stated local bound. This includes the case of an empty graph. -/
theorem four_cycle_bound (onX : ∀ w ∈ Y, G w ⊆ X) (sel : IsSelection X Y G S)
    (bound : LocalBound X Y S Q) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (left : ∀ a ∈ X, ((Y.filter fun x => a ∈ G x).card : ℝ) ≤ D)
    (right : ∀ w ∈ Y, ((G w).card : ℝ) ≤ E) :
    (∑ p ∈ X ×ˢ X, ((S p).card : ℝ)) ^ 3 ≤
      2 * Q * (edgeCount Y G : ℝ) ^ 3 * D ^ 2 * E ^ 2 := by
  have first : (∑ w ∈ Y, ((G w).card : ℝ) ^ 2) ≤ E * edgeCount Y G := by
    rw [edgeCount, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro w hw
    rw [sq]
    exact mul_le_mul_of_nonneg_right (right w hw) (Nat.cast_nonneg _)
  have second : (∑ w ∈ Y, ∑ x ∈ Y, (codegree G w x : ℝ)) ≤ D * edgeCount Y G := by
    rw [edgeCount, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun _ hw => codegree_row onX left hw
  have third : (∑ w ∈ Y, (Q * (G w).card) * ∑ x ∈ Y, (codegree G w x : ℝ)) ≤
      Q * E * (D * edgeCount Y G) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ Q * E))
    rw [mul_sum]
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (right w hw) hQ) (by positivity)
  apply (four_cycle_moments onX sel bound).trans
  apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left first
    (by norm_num : (0 : ℝ) ≤ 2)) second (by positivity) (by positivity))
      third (by positivity) (by positivity)).trans_eq
  ring

end

end GoldbachCircleToolkit.BipartiteFourCycle
