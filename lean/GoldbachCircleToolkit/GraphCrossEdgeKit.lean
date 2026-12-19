/-
Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc).
Copyright (c) 2026 Robert Leshner

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.

Adapted, not an independent rewrite: the four lemma clusters below are carried over from
the source file with the same statements and proofs, rewritten for the toolkit namespace;
the seven implementation helpers are marked `private`.
-/

import Mathlib

/-!
# Cut edges, degree partitions, a Lovász-type inequality, and balanced orientations

This module isolates four reusable facts about a finite simple graph, all of them
independent of any individual problem instance.

* **Cut-edge counting.** `crossEdges G X Y` is the finite set of ordered pairs
  `(x, y)` with `x ∈ X`, `y ∈ Y` and `x` adjacent to `y`.  `crossEdges_symm` shows
  that swapping the two sides preserves its cardinality, `card_crossEdges_eq_sum`
  turns the cardinality into a double sum, and `sum_degree_eq_crossEdges_univ`
  reads the degree sum over `X` as the number of edges from `X` towards the whole
  vertex set.  `sum_degree_partition` splits that count over a partition
  `S, T, V \ (S ∪ T)`.
* **A Lovász-type inequality.** With `α, β : ℕ` and `deg v ≤ α + β` at every
  vertex, `lovaszA` is the integer quantity
  `α * |S| + Σ_{v ∈ T} min (deg v) β - |crossEdges G S T|`, and `lovaszA_ineq`
  bounds the outgoing cut counts of `S` and `T` by `(α + β) * lovaszA G α β S T`.
* **Boundary smaller than the degree forces a large component.**  A vertex set `C`
  with `deg v = D` on all of `C` and fewer than `D` edges leaving `C` satisfies
  `D + 1 ≤ |C|` (`component_card_ge_of_boundary_lt`).
* **Balanced orientations.**  An `Orientation G` is a loopless, antisymmetric
  Boolean orientation of the adjacency relation.  `exists_balanced_orientation`
  produces one with `|outDeg v - inDeg v| ≤ 1` at every vertex, via the potential
  `Σ_v |outDeg v - inDeg v| ^ 2` and flips along a directed path.

Nothing here needs a nonstandard assumption: every declaration is audited against
`[propext, Classical.choice, Quot.sound]`.
-/

namespace GoldbachCircleToolkit.GraphCrossEdge

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Cut edges, degree sums and degree partitions -/

/-- The set of ordered pairs `(x, y)` with `x ∈ X`, `y ∈ Y` and `x` adjacent to `y`.
This is the cut counted with the edge direction inherited from the ordered product. -/
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)

omit [Fintype V] [DecidableEq V] in
/-- Transposing the two sides preserves the number of cut edges. -/
lemma crossEdges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = (crossEdges G Y X).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp
    refine ⟨(x, y), ?_, rfl⟩
    simp only [crossEdges, mem_filter, mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

omit [Fintype V] [DecidableEq V] in
/-- The cut cardinality is the double sum of the neighbour counts along `X`. -/
lemma card_crossEdges_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = ∑ x ∈ X, (Y.filter (fun y => G.Adj x y)).card := by
  unfold crossEdges
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

omit [DecidableEq V] in
/-- The degree sum over `X` counts the edges from `X` to all vertices, with multiplicity one
per ordered pair. -/
lemma sum_degree_eq_crossEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ∑ x ∈ X, G.degree x = (crossEdges G X Finset.univ).card := by
  rw [card_crossEdges_eq_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← G.card_neighborFinset_eq_degree x]
  congr 1
  ext y
  simp [mem_neighborFinset]

omit [Fintype V] in
/-- The cut cardinality is additive on a disjoint union on the right. -/
private lemma crossEdges_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y₁ Y₂ : Finset V) (hdisj : Disjoint Y₁ Y₂) :
    (crossEdges G X (Y₁ ∪ Y₂)).card = (crossEdges G X Y₁).card + (crossEdges G X Y₂).card := by
  rw [card_crossEdges_eq_sum, card_crossEdges_eq_sum, card_crossEdges_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

/-- Degree partition identity: the degree sum over `S` splits into the edges inside `S`,
the edges from `S` to `T`, and the edges from `S` to the rest of the vertex set. -/
lemma sum_degree_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hST : Disjoint S T) :
    ∑ v ∈ S, G.degree v =
      (crossEdges G S S).card + (crossEdges G S T).card +
        (crossEdges G S (Finset.univ \ (S ∪ T))).card := by
  have h1 : (Finset.univ : Finset V) = (S ∪ T) ∪ (Finset.univ \ (S ∪ T)) := by
    ext v; simp
  have hdisj1 : Disjoint (S ∪ T) (Finset.univ \ (S ∪ T)) := disjoint_sdiff
  rw [sum_degree_eq_crossEdges_univ]
  conv_lhs => rw [h1]
  rw [crossEdges_union_right G S _ _ hdisj1, crossEdges_union_right G S S T hST]

/-! ### A Lovász-type inequality -/

/-- The integer quantity `α * |S| + Σ_{v ∈ T} min (deg v) β - |crossEdges G S T|` appearing in
the Lovász-type inequality. -/
def lovaszA (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ) (S T : Finset V) : ℤ :=
  (α : ℤ) * S.card + ∑ v ∈ T, (min (G.degree v) β : ℤ) - (crossEdges G S T).card

/-- Lovász-type inequality: if `deg v ≤ α + β` everywhere and `S`, `T` are disjoint, then the
outgoing cut counts of `S` and `T` are bounded by `(α + β)` times `lovaszA G α β S T`. -/
theorem lovaszA_ineq (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ α + β)
    (S T : Finset V) (hST : Disjoint S T) :
    (α : ℤ) * (crossEdges G S (Finset.univ \ (S ∪ T))).card +
      (β : ℤ) * (crossEdges G T (Finset.univ \ (S ∪ T))).card ≤
      ((α + β : ℕ) : ℤ) * lovaszA G α β S T := by
  set Y := Finset.univ \ (S ∪ T)
  have hS_deg : ∑ v ∈ S, (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) * S.card := by
    calc ∑ v ∈ S, (G.degree v : ℤ)
        ≤ ∑ _v ∈ S, ((α + β : ℕ) : ℤ) := by
          apply Finset.sum_le_sum
          intro v _; exact_mod_cast hdeg v
      _ = ((α + β : ℕ) : ℤ) * S.card := by simp [mul_comm]
  have hT_min : (β : ℤ) * ∑ v ∈ T, (G.degree v : ℤ) ≤
      ((α + β : ℕ) : ℤ) * ∑ v ∈ T, (min (G.degree v) β : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hv := hdeg v
    by_cases hle : G.degree v ≤ β
    · rw [min_eq_left (by exact_mod_cast hle : (G.degree v : ℤ) ≤ (β : ℤ))]
      have : (β : ℤ) ≤ ((α + β : ℕ) : ℤ) := by omega
      nlinarith
    · rw [min_eq_right (by exact_mod_cast le_of_not_ge hle : (β : ℤ) ≤ (G.degree v : ℤ))]
      have : (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) := by exact_mod_cast hv
      nlinarith
  have hS_part : ∑ v ∈ S, (G.degree v : ℤ) =
      (crossEdges G S S).card + (crossEdges G S T).card + (crossEdges G S Y).card := by
    exact_mod_cast sum_degree_partition G S T hST
  have hT_part : ∑ v ∈ T, (G.degree v : ℤ) =
      (crossEdges G T T).card + (crossEdges G T S).card + (crossEdges G T Y).card := by
    have hEq : Finset.univ \ (T ∪ S) = Y := by
      simp [Y, Finset.union_comm]
    have h := sum_degree_partition G T S hST.symm
    rw [hEq] at h
    exact_mod_cast h
  have hST_symm : ((crossEdges G T S).card : ℤ) = ((crossEdges G S T).card : ℤ) := by
    exact_mod_cast crossEdges_symm G T S
  unfold lovaszA
  have hα0 : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hβ0 : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  have hSS0 : (0 : ℤ) ≤ (crossEdges G S S).card := Nat.cast_nonneg _
  have hTT0 : (0 : ℤ) ≤ (crossEdges G T T).card := Nat.cast_nonneg _
  have hcast : ((α + β : ℕ) : ℤ) = (α : ℤ) + (β : ℤ) := by push_cast; ring
  nlinarith

/-! ### A small boundary forces a large vertex set -/

/-- If every vertex of a nonempty finite set `C` has degree exactly `D` and fewer than `D` edges
leave `C`, then `C` has at least `D + 1` vertices: a component of the `D`-regular subgraph
inside `C` cannot be capped off with fewer than `D` boundary edges. -/
theorem component_card_ge_of_boundary_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (C : Finset V) (hCne : C.Nonempty)
    (hdegC : ∀ v ∈ C, G.degree v = D)
    (hb : (crossEdges G C (Finset.univ \ C)).card < D) :
    D + 1 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  have hCpos : 1 ≤ C.card := Finset.Nonempty.card_pos hCne
  have hCle : C.card ≤ D := by omega
  have hCle1 : C.card ≤ D + 1 := by omega
  have hsum : ∑ v ∈ C, G.degree v =
      (crossEdges G C C).card + (crossEdges G C (Finset.univ \ C)).card := by
    have h1 : (Finset.univ : Finset V) = C ∪ (Finset.univ \ C) := by ext v; simp
    rw [sum_degree_eq_crossEdges_univ]
    conv_lhs => rw [h1]
    rw [crossEdges_union_right G C _ _ disjoint_sdiff]
  have hint : (crossEdges G C C).card ≤ C.card * (C.card - 1) := by
    rw [card_crossEdges_eq_sum]
    calc ∑ x ∈ C, (C.filter (fun y => G.Adj x y)).card
        ≤ ∑ x ∈ C, (C.erase x).card := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.card_le_card
          intro y hy
          rw [mem_filter] at hy
          rw [mem_erase]
          exact ⟨fun h => G.loopless.irrefl x (h ▸ hy.2), hy.1⟩
      _ = ∑ _x ∈ C, (C.card - 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Finset.card_erase_of_mem hx
      _ = C.card * (C.card - 1) := by simp
  have hdeg_sum : ∑ v ∈ C, G.degree v = C.card * D := by
    calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl hdegC
      _ = C.card * D := by simp
  have hquad : D ≤ C.card * (D + 1 - C.card) := by
    have h1 : (C.card - 1) * (D - C.card) ≥ 0 := Nat.zero_le _
    zify [hCpos, hCle, hCle1] at h1 ⊢
    nlinarith
  have hbound : C.card * (D + 1 - C.card) ≤ (crossEdges G C (Finset.univ \ C)).card := by
    zify [hCpos, hCle, hCle1] at hsum hint hdeg_sum ⊢
    nlinarith
  omega

/-! ### Balanced orientations -/

/-- A Boolean orientation of the adjacency relation of `G`: `dir u v = true` means the edge
`{u, v}` points from `u` to `v`.  The field `covers` says that every edge is oriented exactly
once, without forcing a choice of direction. -/
structure Orientation (G : SimpleGraph V) where
  /-- The direction flag. -/
  dir : V → V → Bool
  /-- No vertex is adjacent to itself in the orientation. -/
  loopless : ∀ v, dir v v = false
  /-- The orientation is antisymmetric. -/
  antisym : ∀ u v, dir u v = true → dir v u = false
  /-- Every edge of `G` is oriented in at least one of its two directions. -/
  covers : ∀ u v, G.Adj u v ↔ dir u v = true ∨ dir v u = true

/-- The out-degree of `v` in the orientation `o`. -/
def Orientation.outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir v w = true)).card

/-- The in-degree of `v` in the orientation `o`. -/
def Orientation.inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir w v = true)).card

/-- Out-degree plus in-degree is the degree of the vertex. -/
lemma Orientation.outDeg_add_inDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : Orientation G) (v : V) :
    o.outDeg v + o.inDeg v = G.degree v := by
  unfold Orientation.outDeg Orientation.inDeg
  have hdisj : Disjoint (Finset.univ.filter (fun w => o.dir v w = true))
      (Finset.univ.filter (fun w => o.dir w v = true)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_filter] at h1 h2
    have := o.antisym v w h1.2
    rw [h2.2] at this
    cases this
  rw [← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree v]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
  exact (o.covers v w).symm

/-- The reversed orientation. -/
def Orientation.rev {G : SimpleGraph V} (o : Orientation G) : Orientation G where
  dir u v := o.dir v u
  loopless v := o.loopless v
  antisym u v h := o.antisym v u h
  covers u v := by rw [o.covers u v, or_comm]

omit [DecidableEq V] in
/-- Reversing the orientation swaps out-degree and in-degree. -/
lemma Orientation.rev_outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.outDeg v = o.inDeg v := rfl

omit [DecidableEq V] in
/-- Reversing the orientation swaps in-degree and out-degree. -/
lemma Orientation.rev_inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.inDeg v = o.outDeg v := rfl

/-- The orientation that points every edge towards the larger label of a fixed linear order of
the vertex set.  This is the starting point of the potential-decrease argument. -/
noncomputable def Orientation.initial (G : SimpleGraph V) [DecidableRel G.Adj] : Orientation G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine
    { dir := fun u v => decide (G.Adj u v ∧ e u < e v)
      loopless := fun v => by simp
      antisym := fun u v h => by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
        intro h2
        exact lt_asymm h.2 h2.2
      covers := fun u v => by
        simp only [decide_eq_true_eq]
        constructor
        · intro huv
          have hne : e u ≠ e v := fun h => G.loopless.irrefl u (e.injective h ▸ huv)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨huv, hlt⟩
          · exact Or.inr ⟨huv.symm, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact h.symm }

/-- The potential `Σ_v |outDeg v - inDeg v| ^ 2` used in the termination argument. -/
private def Orientation.potential {G : SimpleGraph V} (o : Orientation G) : ℕ :=
  ∑ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ^ 2

omit [DecidableEq V] in
/-- Reversal does not change the potential. -/
private lemma Orientation.rev_potential {G : SimpleGraph V} (o : Orientation G) :
    o.rev.potential = o.potential := by
  unfold Orientation.potential
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [o.rev_outDeg, o.rev_inDeg, ← Int.natAbs_neg]
  congr 2
  ring

/-- Flip the edge `a → b` of the orientation `o`, keeping every other edge fixed. -/
private def Orientation.flipEdge {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) : Orientation G where
  dir u v :=
    if u = a ∧ v = b then false
    else if u = b ∧ v = a then true
    else o.dir u v
  loopless v := by
    have hne : a ≠ b := by
      intro h; subst h; rw [o.loopless a] at hab; cases hab
    by_cases h1 : v = a ∧ v = b
    · exact absurd (h1.1.symm.trans h1.2) hne
    · by_cases h2 : v = b ∧ v = a
      · exact absurd (h2.2.symm.trans h2.1) hne
      · simp [h1, h2, o.loopless v]
  antisym u v h := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    by_cases h1 : u = a ∧ v = b
    · simp [h1] at h
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp
      · simp [h1, h2] at h
        have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1', h2', o.antisym u v h]
  covers u v := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    rw [o.covers u v]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hab, hne.symm]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hab, hne]
      · have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1, h2, h1', h2']

/-- Flipping `a → b` raises the signed difference at `b` by `2` and lowers it at `a` by `2`. -/
private lemma Orientation.flipEdge_diff {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) (v : V) :
    ((o.flipEdge a b hab).outDeg v : ℤ) - ((o.flipEdge a b hab).inDeg v : ℤ) =
      ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
        (if v = b then 2 else 0) - (if v = a then 2 else 0) := by
  have hne : a ≠ b := by
    intro h0; subst h0; rw [o.loopless a] at hab; cases hab
  have hba : o.dir b a = false := o.antisym a b hab
  have hout : ∀ x : V, (o.flipEdge a b hab).outDeg x =
      if x = a then o.outDeg a - 1
      else if x = b then o.outDeg b + 1
      else o.outDeg x := by
    intro x
    unfold Orientation.outDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, true_and, hne, false_and]
      have hsub : (Finset.univ.filter (fun w => (if w = b then false else o.dir x w) = true)) =
          (Finset.univ.filter (fun w => o.dir x w = true)).erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hsub]
      exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, false_and, true_and]
        have hins : (Finset.univ.filter (fun w => (if w = a then true else o.dir x w) = true)) =
            insert a (Finset.univ.filter (fun w => o.dir x w = true)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
      · simp only [hxa, hxb, ↓reduceIte, false_and]
  have hin : ∀ x : V, (o.flipEdge a b hab).inDeg x =
      if x = a then o.inDeg a + 1
      else if x = b then o.inDeg b - 1
      else o.inDeg x := by
    intro x
    unfold Orientation.inDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, hne, and_false, and_true]
      have hins : (Finset.univ.filter (fun w => (if w = b then true else o.dir w x) = true)) =
          insert b (Finset.univ.filter (fun w => o.dir w x = true)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, and_false, and_true]
        have hsub : (Finset.univ.filter (fun w => (if w = a then false else o.dir w x) = true)) =
            (Finset.univ.filter (fun w => o.dir w x = true)).erase a := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hsub]
        exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
      · simp only [hxa, hxb, ↓reduceIte, and_false]
  have ha_pos : 1 ≤ o.outDeg a :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hb_pos : 1 ≤ o.inDeg b :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  rw [hout v, hin v]
  by_cases hva : v = a
  · subst hva; simp [hne]; omega
  · by_cases hvb : v = b
    · subst hvb; simp [hne.symm]; omega
    · simp [hva, hvb]

omit [Fintype V] in
/-- A reachability witness in a relation can be realized by a duplicate-free chain whose first
and last entries are the two endpoints. -/
private lemma exists_nodup_path {R : V → V → Prop} {u w : V}
    (hreach : Relation.ReflTransGen R u w) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some w := by
  induction hreach with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    ·
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
      refine ⟨l₁ ++ [c], ?_, ?_, ?_, ?_⟩
      · have hnd : (l₁ ++ c :: l₂).Nodup := hl ▸ hnodup
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, List.nodup_singleton c, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact hnd.2.2 x hx y List.mem_cons_self
      · have hch : (l₁ ++ c :: l₂).IsChain R := hl ▸ hchain
        cases l₁ with
        | nil => exact List.isChain_singleton c
        | cons x xs =>
          exact (List.isChain_append.mp (by simpa [List.append_assoc] using hch)).1
      · cases l₁ with
        | nil =>
          simp only [List.nil_append] at hl
          rw [hl] at hhead
          simpa using hhead
        | cons x xs =>
          rw [hl] at hhead
          simpa using hhead
      · simp
    · refine ⟨l ++ [c], ?_, ?_, ?_, by simp⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun h => hc (h ▸ hx)
      · cases l with
        | nil => simp at hhead
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton c, fun y hy z hz => ?_⟩
          have hyb : y = b := by
            rw [hlast] at hy
            exact Option.some_injective _ hy.symm
          have hzc : z = c := by
            simp at hz; exact hz.symm
          rw [hyb, hzc]; exact hbc
      · cases l with
        | nil => simp at hhead
        | cons x xs => simpa using hhead

/-- Flipping every edge of a duplicate-free directed path turns the head around: the signed
difference rises by `2` at the last vertex, drops by `2` at the first vertex, and the edges
leaving the path are untouched. -/
private lemma Orientation.exists_flip_nodup_path {G : SimpleGraph V} :
    ∀ (l : List V) (o : Orientation G) (u w : V),
      l.Nodup → l.IsChain (fun x y => o.dir x y = true) →
      l.head? = some u → l.getLast? = some w →
      ∃ o' : Orientation G,
        (∀ x y, x ∉ l → o'.dir x y = o.dir x y) ∧
        (∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) =
          ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
            (if v = w then 2 else 0) - (if v = u then 2 else 0))
  | [], _, _, _, _, _, hhead, _ => by simp at hhead
  | [x], o, u, w, _, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    refine ⟨o, fun _ _ _ => rfl, fun v => ?_⟩
    by_cases h : v = x <;> simp [h]
  | a :: b :: rest, o, u, w, hnodup, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.nodup_cons] at hnodup
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (b :: rest).getLast? = some w := by simpa using hlast
    obtain ⟨o₁, ho₁_pres, ho₁_diff⟩ :=
      Orientation.exists_flip_nodup_path (b :: rest) o b w hnodup.2 hchain.2 rfl hlast'
    have hab₁ : o₁.dir a b = true := by
      rw [ho₁_pres a b hnodup.1]
      exact hchain.1
    refine ⟨o₁.flipEdge a b hab₁, ?_, ?_⟩
    · intro x y hx
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxrest : x ∉ b :: rest := fun h => hx (List.mem_cons_of_mem a h)
      have hxb : x ≠ b := fun h => hxrest (h ▸ List.mem_cons_self)
      dsimp only [Orientation.flipEdge]
      simp only [hxa, hxb, false_and, ↓reduceIte]
      exact ho₁_pres x y hxrest
    · intro v
      rw [o₁.flipEdge_diff a b hab₁ v, ho₁_diff v]
      by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvw : v = w <;>
        simp [hva, hvb, hvw]

/-- Every finite simple graph has an orientation in which every vertex has out-degree and
in-degree differing by at most one. -/
theorem exists_balanced_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ o : Orientation G, ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 := by
  suffices h : ∀ (p : ℕ) (o : Orientation G), o.potential = p →
      ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
    exact h (Orientation.initial G).potential (Orientation.initial G) rfl
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro o hp
    by_cases hbal : ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1
    · exact ⟨o, hbal⟩
    · push Not at hbal
      obtain ⟨u, hu⟩ := hbal
      suffices hpos : ∀ (o₀ : Orientation G), o₀.potential = p →
          (∃ u₀ : V, (2 : ℤ) ≤ (o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) →
          ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
        by_cases hsign : (2 : ℤ) ≤ (o.outDeg u : ℤ) - (o.inDeg u : ℤ)
        · exact hpos o hp ⟨u, hsign⟩
        · apply hpos o.rev (o.rev_potential.trans hp)
          refine ⟨u, ?_⟩
          rw [o.rev_outDeg, o.rev_inDeg]
          omega
      intro o₀ hp₀ ⟨u₀, hu₀⟩
      classical
      let S : Finset V := Finset.univ.filter
        (fun x => Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ x)
      have hu₀S : u₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hno_out : ∀ x ∈ S, ∀ y ∉ S, o₀.dir x y = false := by
        intro x hx y hy
        by_contra hdir
        have htrue : o₀.dir x y = true := by cases h : o₀.dir x y <;> simp_all
        have hrx := (Finset.mem_filter.mp hx).2
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.tail htrue⟩)
      have hsum_le : ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ≤ 0 := by
        have hout_eq : ∑ v ∈ S, o₀.outDeg v =
            ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card := by
          rw [Finset.card_eq_sum_ones,
            Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
            Finset.sum_product]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          unfold Orientation.outDeg
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun w => o₀.dir x w = true)]
          symm
          rw [Finset.sum_subset (Finset.subset_univ S)]
          intro y _ hyS
          simp [hno_out x hx y hyS]
        have hin_ge : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card ≤
            ∑ v ∈ S, o₀.inDeg v := by
          have h1 : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card =
              ∑ y ∈ S, (S.filter (fun x => o₀.dir x y = true)).card := by
            rw [Finset.card_eq_sum_ones,
              Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
              Finset.sum_product_right]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun x => o₀.dir x y = true)]
          rw [h1]
          apply Finset.sum_le_sum
          intro y _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        rw [Finset.sum_sub_distrib]
        have hle : (∑ v ∈ S, o₀.outDeg v : ℤ) ≤ (∑ v ∈ S, o₀.inDeg v : ℤ) := by
          exact_mod_cast (hout_eq ▸ hin_ge)
        simpa using sub_nonpos.mpr hle
      have hw_ex : ∃ w ∈ S, (o₀.outDeg w : ℤ) - (o₀.inDeg w : ℤ) ≤ -1 := by
        by_contra hall
        push Not at hall
        have hge : (2 : ℤ) ≤ ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
          rw [← Finset.add_sum_erase _ _ hu₀S]
          have hrest : (0 : ℤ) ≤
              ∑ v ∈ S.erase u₀, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
            apply Finset.sum_nonneg
            intro v hv
            have := hall v (Finset.mem_of_mem_erase hv)
            omega
          linarith
        linarith
      obtain ⟨w, hwS, hw_neg⟩ := hw_ex
      have hne_uw : u₀ ≠ w := by intro h; subst h; omega
      have hreach : Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ w :=
        (Finset.mem_filter.mp hwS).2
      obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := exists_nodup_path hreach
      obtain ⟨o₁, _, ho₁_diff⟩ :=
        Orientation.exists_flip_nodup_path l o₀ u₀ w hnodup hchain hhead hlast
      have hpot_lt : o₁.potential < o₀.potential := by
        have hsq : ∀ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 ≤
            ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 := by
          intro v
          rw [ho₁_diff v]
          by_cases hvu : v = u₀
          · subst hvu; simp [hne_uw]; nlinarith
          · by_cases hvw : v = w
            · subst hvw; simp [hne_uw.symm]; nlinarith
            · simp [hvu, hvw]
        have hsq_u : ((o₁.outDeg u₀ : ℤ) - (o₁.inDeg u₀ : ℤ)) ^ 2 <
            ((o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) ^ 2 := by
          rw [ho₁_diff u₀]; simp [hne_uw]; nlinarith
        have hsum_lt : ∑ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 <
            ∑ v : V, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 :=
          Finset.sum_lt_sum (fun v _ => hsq v) ⟨u₀, Finset.mem_univ _, hsq_u⟩
        have hcast : ∀ (o' : Orientation G), (o'.potential : ℤ) =
            ∑ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) ^ 2 := by
          intro o'
          unfold Orientation.potential
          push_cast
          refine Finset.sum_congr rfl (fun v _ => ?_)
          exact sq_abs _
        rw [← hcast o₁, ← hcast o₀] at hsum_lt
        exact_mod_cast hsum_lt
      exact ih o₁.potential (hp₀ ▸ hpot_lt) o₁ rfl

end GoldbachCircleToolkit.GraphCrossEdge
