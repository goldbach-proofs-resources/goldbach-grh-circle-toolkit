import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous weighted pattern tests with list constraints

Assign a label to each vertex of a finite loopless directed graph
from an arbitrary vertex-specific list. A family of nonnegative
functions on ordered pairs measures how badly each edge fails a
test. Bound how many labellings fail too many tests and find a
common set of successful indices for any later batch.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.ListPatterns

open scoped Classical

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι]

/-- Swap two coordinates of a labelling with a spare ordered pair. -/
def exchange (i j : ι) (x : (ι → β) × β × β) : (ι → β) × β × β :=
  (Function.update (Function.update x.1 i x.2.1) j x.2.2, x.1 i, x.1 j)

omit [Fintype ι] in
theorem exchange_twice {i j : ι} (ne : i ≠ j) (x : (ι → β) × β × β) :
    exchange i j (exchange i j x) = x := by
  apply Prod.ext
  · funext k
    by_cases a : k = j
    · simp [exchange,a]
    by_cases b : k = i
    · simp [exchange,b,ne]
    simp [exchange,a,b]
  simp [exchange,ne]

theorem exchange_mem {i j : ι} {A : ι → Finset β} {x : (ι → β) × β × β}
    (hx : x ∈ Fintype.piFinset A ×ˢ (A i ×ˢ A j)) :
    exchange i j x ∈ Fintype.piFinset A ×ˢ (A i ×ˢ A j) := by
  obtain ⟨lab,extra⟩ := mem_product.mp hx
  have fit := Fintype.mem_piFinset.mp lab
  obtain ⟨ai,aj⟩ := mem_product.mp extra
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_product.mpr ⟨fit i,fit j⟩⟩
  intro k
  by_cases a : k = j
  · simpa [exchange,a] using aj
  by_cases b : k = i
  · subst k
    simpa [exchange,a] using ai
  simpa [exchange,a,b] using fit k

/-- The exact two-coordinate moment, including empty lists. -/
theorem coordinate_sum (A : ι → Finset β) (D : β × β → ℝ) {i j : ι}
    (ne : i ≠ j) :
    ((A i).card:ℝ)*(A j).card * (∑ x ∈ Fintype.piFinset A,D (x i,x j)) =
      ((Fintype.piFinset A).card:ℝ) * ∑ y ∈ A i ×ˢ A j,D y := by
  let Q := Fintype.piFinset A
  let R := A i ×ˢ A j
  have swap : (∑ x ∈ Q ×ˢ R,D (x.1 i,x.1 j)) = ∑ x ∈ Q ×ˢ R,D x.2 := by
    exact sum_bij' (fun x _ => exchange i j x) (fun x _ => exchange i j x)
      (fun _ h => exchange_mem h) (fun _ h => exchange_mem h)
      (fun x _ => exchange_twice ne x) (fun x _ => exchange_twice ne x) (fun _ _ => rfl)
  rw [sum_product,sum_product] at swap
  simpa only [Q,R,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,←mul_sum] using swap

variable {H : Finset (ι × ι)} {C : Finset β} {A : ι → Finset β} {k : ℝ}
  {Z : Finset α} {D : α → β × β → ℝ} {p r s : ℝ}

/-- Transfer the total defect on the ambient square to all list
labellings of a directed graph. Only the sizes of the two lists on
each edge matter. -/
theorem edge_defect (loopless : ∀ e ∈ H,e.1 ≠ e.2)
    (sub : ∀ i,A i ⊆ C) (size : ∀ e ∈ H,k ≤ ((A e.1).card:ℝ)*(A e.2).card)
    (D : β × β → ℝ) (pos : ∀ y ∈ C ×ˢ C,0 ≤ D y) :
    k * (∑ x ∈ Fintype.piFinset A,∑ e ∈ H,D (x e.1,x e.2)) ≤
      (H.card:ℝ) * (((Fintype.piFinset A).card:ℝ) * ∑ y ∈ C ×ˢ C,D y) := by
  rw [sum_comm,mul_sum,←nsmul_eq_mul H.card,←sum_const]
  apply sum_le_sum
  intro e he
  have non : 0 ≤ ∑ x ∈ Fintype.piFinset A,D (x e.1,x e.2) := by
    apply sum_nonneg
    intro x hx
    have good := Fintype.mem_piFinset.mp hx
    exact pos _ (mem_product.mpr ⟨sub _ (good _),sub _ (good _)⟩)
  apply (mul_le_mul_of_nonneg_right (size e he) non).trans
  rw [coordinate_sum A D (loopless e he)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (product_subset_product (sub _) (sub _)) (fun y hy _ => pos y hy)) (Nat.cast_nonneg _)

/-- Indices for which a labelling fails at least one edge test. -/
def failures (H : Finset (ι × ι)) (Z : Finset α) (D : α → β × β → ℝ)
    (p : ℝ) (x : ι → β) :=
  Z.filter fun z => ∃ e ∈ H,1 ≤ p * D z (x e.1,x e.2)

/-- Labellings that fail too many of the simultaneous tests. -/
def exceptions (H : Finset (ι × ι)) (Z : Finset α) (D : α → β × β → ℝ)
    (p r : ℝ) (A : ι → Finset β) :=
  (Fintype.piFinset A).filter fun x => (Z.card:ℝ) ≤ r*(failures H Z D p x).card

theorem failures_le (sub : ∀ i,A i ⊆ C) (pp : 0 ≤ p)
    (pos : ∀ z ∈ Z,∀ y ∈ C ×ˢ C,0 ≤ D z y)
    {x : ι → β} (hx : x ∈ Fintype.piFinset A) (H : Finset (ι × ι)) :
    ((failures H Z D p x).card:ℝ) ≤ p * ∑ z ∈ Z,∑ e ∈ H,D z (x e.1,x e.2) := by
  have good := Fintype.mem_piFinset.mp hx
  have non z (hz : z ∈ Z) (e : ι × ι) : 0 ≤ D z (x e.1,x e.2) :=
    pos z hz _ (mem_product.mpr ⟨sub _ (good _),sub _ (good _)⟩)
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ failures H Z D p x,(1:ℝ) := by simp
    _ ≤ ∑ z ∈ failures H Z D p x,p * ∑ e ∈ H,D z (x e.1,x e.2) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨mem,e,he,h⟩ := mem_filter.mp hz
      exact h.trans (mul_le_mul_of_nonneg_left
        (single_le_sum (fun e _ => non z mem e) he) pp)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun z hz _ => mul_nonneg pp (sum_nonneg fun e _ => non z hz e))

theorem exception_cost (H : Finset (ι × ι)) (Z : Finset α) (D : α → β × β → ℝ)
    (A : ι → Finset β) (p : ℝ) (rp : 0 ≤ r) :
    ((exceptions H Z D p r A).card:ℝ)*Z.card ≤
      r * ∑ x ∈ Fintype.piFinset A,((failures H Z D p x).card:ℝ) := by
  rw [←nsmul_eq_mul,←sum_const,mul_sum]
  apply le_trans (sum_le_sum (s := exceptions H Z D p r A) fun x hx =>
    show (Z.card:ℝ) ≤ r*(failures H Z D p x).card from (mem_filter.mp hx).2)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)

theorem total_failures (loopless : ∀ e ∈ H,e.1 ≠ e.2)
    (sub : ∀ i,A i ⊆ C) (size : ∀ e ∈ H,k ≤ ((A e.1).card:ℝ)*(A e.2).card)
    (kp : 0 ≤ k) (pp : 0 ≤ p) (pos : ∀ z ∈ Z,∀ y ∈ C ×ˢ C,0 ≤ D z y) :
    k * (∑ x ∈ Fintype.piFinset A,((failures H Z D p x).card:ℝ)) ≤
      p * ((H.card:ℝ)*(((Fintype.piFinset A).card:ℝ) * ∑ z ∈ Z,∑ y ∈ C ×ˢ C,D z y)) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x hx =>
    failures_le sub pp pos hx H) kp).trans
  rw [←mul_sum,mul_left_comm k p,sum_comm]
  apply mul_le_mul_of_nonneg_left _ pp
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_le_sum fun z hz => edge_defect loopless sub size _ (pos z hz)

/-- Simultaneous list sampling for a family of weighted directed
relations. Outside at most a 1/s fraction of all list labellings,
strictly less than a 1/r fraction of indices fail even one edge.
The defect function may depend on the index and the ordered pair. -/
theorem few_exceptions (loopless : ∀ e ∈ H,e.1 ≠ e.2)
    (sub : ∀ i,A i ⊆ C) (size : ∀ e ∈ H,k ≤ ((A e.1).card:ℝ)*(A e.2).card)
    (kp : 0 < k) (pp : 0 ≤ p) (rp : 0 ≤ r) (sp : 0 ≤ s)
    (ne : Z.Nonempty) (pos : ∀ z ∈ Z,∀ y ∈ C ×ˢ C,0 ≤ D z y)
    (small : s*r*p*H.card*(∑ z ∈ Z,∑ y ∈ C ×ˢ C,D z y) ≤ k*Z.card) :
    s*(exceptions H Z D p r A).card ≤ ((Fintype.piFinset A).card:ℝ) := by
  have zp : 0 < (Z.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have a := exception_cost H Z D A p rp
  have b := total_failures loopless sub size kp.le pp pos
  apply le_of_mul_le_mul_right _ (mul_pos kp zp)
  linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ s*k),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ s*r),
    mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (Fintype.piFinset A).card)]

variable [DecidableEq α] [DecidableEq β]

/-- A posteriori batches use a single set of indices. No additional
hypothesis on the way the batch is chosen is needed. -/
theorem shared_indices (rp : 0 ≤ r) {F : Finset (ι → β)}
    (fit : F ⊆ Fintype.piFinset A \ exceptions H Z D p r A) :
    ∃ W ⊆ Z, r*((Z \ W).card:ℝ) ≤ F.card*(Z.card:ℝ) ∧
      ∀ x ∈ F,∀ z ∈ W,∀ e ∈ H,p*D z (x e.1,x e.2) < 1 := by
  let bad := failures H Z D p
  let R := F.biUnion bad
  have avoid x (hx : x ∈ F) : r*((bad x).card:ℝ) < Z.card := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp (fit hx)
    exact lt_of_not_ge fun le => out (mem_filter.mpr ⟨mem,le⟩)
  refine ⟨Z \ R,sdiff_subset,?_,?_⟩
  · have small : Z \ (Z \ R) ⊆ R := fun z hz =>
      Classical.byContradiction fun h => (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
    have count : ((Z \ (Z \ R)).card:ℝ) ≤ ∑ x ∈ F,((bad x).card:ℝ) := by
      rw [←Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card small).trans card_biUnion_le)
    apply (mul_le_mul_of_nonneg_left count rp).trans
    rw [mul_sum,←nsmul_eq_mul F.card,←sum_const]
    exact sum_le_sum fun x hx => (avoid x hx).le
  intro x hx z hz e he
  obtain ⟨mem,out⟩ := mem_sdiff.mp hz
  exact lt_of_not_ge fun h =>
    out (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem,e,he,h⟩⟩)

/-- Simultaneous directed tests for arbitrary lists and arbitrary
later batches of good labellings. -/
theorem list_sampling (loopless : ∀ e ∈ H,e.1 ≠ e.2)
    (sub : ∀ i,A i ⊆ C) (size : ∀ e ∈ H,k ≤ ((A e.1).card:ℝ)*(A e.2).card)
    (kp : 0 < k) (pp : 0 ≤ p) (rp : 0 ≤ r) (sp : 0 ≤ s)
    (ne : Z.Nonempty) (pos : ∀ z ∈ Z,∀ y ∈ C ×ˢ C,0 ≤ D z y)
    (small : s*r*p*H.card*(∑ z ∈ Z,∑ y ∈ C ×ˢ C,D z y) ≤ k*Z.card) :
    ∃ G ⊆ Fintype.piFinset A,s*((Fintype.piFinset A \ G).card:ℝ) ≤
      ((Fintype.piFinset A).card:ℝ) ∧
      ∀ F ⊆ G,∃ W ⊆ Z, r*((Z \ W).card:ℝ) ≤ F.card*(Z.card:ℝ) ∧
        ∀ x ∈ F,∀ z ∈ W,∀ e ∈ H,p*D z (x e.1,x e.2) < 1 := by
  let U := Fintype.piFinset A
  let E := exceptions H Z D p r A
  refine ⟨U \ E,sdiff_subset,?_,fun _ h => shared_indices rp h⟩
  have cut : U \ (U \ E) ⊆ E := fun x hx =>
    Classical.byContradiction fun h => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card cut)) sp).trans
    (few_exceptions loopless sub size kp pp rp sp ne pos small)

end GoldbachCircleToolkit.ListPatterns
