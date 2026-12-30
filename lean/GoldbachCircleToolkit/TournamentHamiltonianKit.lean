/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Rédei's theorem for finite tournaments

A tournament is a complete asymmetric relation. Every finite tournament has a
Hamiltonian path: a repetition-free list containing every vertex such that
consecutive entries are oriented by the tournament. The proof inserts each
vertex into an existing path at the first position where it is oriented to the
next vertex, and obtains the finite path by induction on finite vertex sets.

*References:*
- L. Rédei, Ein kombinatorischer Satz, Acta Litt. Sci. Szeged 7 (1934), 39–43.
- [Wikipedia: Tournament (graph theory)](https://en.wikipedia.org/wiki/Tournament_(graph_theory))
- [Wikipedia: Hamiltonian path](https://en.wikipedia.org/wiki/Hamiltonian_path)
-/

namespace GoldbachCircleToolkit.TournamentHamiltonian

/-- A tournament: a complete asymmetric binary relation. -/
structure Tournament (α : Type*) where
  /-- The orientation relation: `rel a b` means `a` is oriented to `b`. -/
  rel : α → α → Prop
  /-- No vertex is oriented to itself. -/
  irrefl : ∀ a, ¬ rel a a
  /-- Between two distinct vertices at least one direction is present. -/
  complete : ∀ a b, a ≠ b → rel a b ∨ rel b a
  /-- The two directions are mutually exclusive. -/
  asymm : ∀ a b, rel a b → ¬ rel b a

namespace Tournament

variable {α : Type*}

private def insert (T : Tournament α) [DecidableRel T.rel] (u : α) : List α → List α
  | [] => [u]
  | v :: vs => if T.rel u v then u :: v :: vs else v :: insert T u vs

private lemma mem_insert (T : Tournament α) [DecidableRel T.rel] (a u : α) :
    ∀ (l : List α), a ∈ insert T u l ↔ a = u ∨ a ∈ l := by
  intro l
  induction l with
  | nil => simp [insert]
  | cons v vs ih =>
      by_cases h : T.rel u v
      · have hins : insert T u (v :: vs) = u :: v :: vs := by simp [insert, h]
        rw [hins]
        simp
      · have hins : insert T u (v :: vs) = v :: insert T u vs := by simp [insert, h]
        rw [hins]
        simp only [List.mem_cons]
        rw [ih]
        tauto

private lemma nodup_insert (T : Tournament α) [DecidableRel T.rel] (u : α) :
    ∀ (l : List α), l.Nodup → u ∉ l → (insert T u l).Nodup := by
  intro l
  induction l with
  | nil =>
      intro hl hu
      simp [insert]
  | cons v vs ih =>
      intro hl hu
      rw [List.nodup_cons] at hl
      rcases hl with ⟨hv, hvs⟩
      have hne : u ≠ v := by
        intro h
        exact hu (by simp [h])
      have hu_vs : u ∉ vs := by
        intro h
        exact hu (by simp [h])
      by_cases h : T.rel u v
      · have hins : insert T u (v :: vs) = u :: v :: vs := by simp [insert, h]
        rw [hins]
        exact List.nodup_cons.mpr ⟨hu, List.nodup_cons.mpr ⟨hv, hvs⟩⟩
      · have hins : insert T u (v :: vs) = v :: insert T u vs := by simp [insert, h]
        rw [hins]
        refine List.nodup_cons.mpr ⟨?_, ih hvs hu_vs⟩
        rw [mem_insert T]
        intro hmem
        rcases hmem with hvu | hvvs
        · exact hne hvu.symm
        · exact hv hvvs

private lemma rel_head_insert (T : Tournament α) [DecidableRel T.rel] {v u : α}
    (hvu : T.rel v u) :
    ∀ (l : List α), List.IsChain T.rel (v :: l) →
      ∀ y ∈ (insert T u l).head?, T.rel v y := by
  intro l
  cases l with
  | nil =>
      intro hl y hy
      simp [insert] at hy
      simpa [hy] using hvu
  | cons w ws =>
      intro hl y hy
      have hhead := (List.isChain_cons.mp hl).1
      have hv_w : T.rel v w := hhead w (by simp)
      by_cases huw : T.rel u w
      · simp [insert, huw] at hy
        simpa [hy] using hvu
      · simp [insert, huw] at hy
        simpa [hy] using hv_w

private lemma isChain_insert (T : Tournament α) [DecidableRel T.rel] (u : α) :
    ∀ (l : List α), u ∉ l → List.IsChain T.rel l →
      List.IsChain T.rel (insert T u l) := by
  intro l
  induction l with
  | nil =>
      intro hu hl
      simp [insert]
  | cons v vs ih =>
      intro hu hl
      have hne : u ≠ v := by
        intro h
        exact hu (by simp [h])
      have hu_vs : u ∉ vs := by
        intro h
        exact hu (by simp [h])
      have htail := hl.tail
      have hih := ih hu_vs htail
      by_cases huv : T.rel u v
      · have hins : insert T u (v :: vs) = u :: v :: vs := by simp [insert, huv]
        rw [hins]
        rw [List.isChain_cons]
        refine ⟨?_, hl⟩
        intro y hy
        have hy' : v = y := by simpa using hy
        simpa [hy'] using huv
      · have hvu : T.rel v u := by
          rcases T.complete v u (Ne.symm hne) with h | h
          · exact h
          · exact False.elim (huv h)
        have hins : insert T u (v :: vs) = v :: insert T u vs := by simp [insert, huv]
        rw [hins]
        rw [List.isChain_cons]
        exact ⟨rel_head_insert T hvu vs hl, hih⟩

/-- A list is a Hamiltonian path of a tournament if it has no repetitions, contains
every vertex, and every consecutive pair is oriented by the tournament. -/
def IsHamiltonianPath (T : Tournament α) (l : List α) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ List.IsChain T.rel l

/-- **Rédei's theorem**: every finite tournament has a Hamiltonian path. -/
theorem exists_hamiltonianPath (T : Tournament α) [Fintype α] :
    ∃ l : List α, T.IsHamiltonianPath l := by
  classical
  have key : ∀ s : Finset α,
      ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ s) ∧ List.IsChain T.rel l := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨[], by simp, by simp, List.isChain_nil⟩
    · intro u s hu ih
      rcases ih with ⟨l, hnodup, hmem, hchain⟩
      have hu_l : u ∉ l := by
        intro h
        exact hu ((hmem u).mp h)
      refine ⟨insert T u l, nodup_insert T u l hnodup hu_l, ?_,
        isChain_insert T u l hu_l hchain⟩
      intro a
      simp [mem_insert T, hmem, Finset.mem_insert]
  rcases key Finset.univ with ⟨l, hnodup, hmem, hchain⟩
  exact ⟨l, hnodup, by simpa using hmem, hchain⟩

/-- A Hamiltonian path of a finite tournament has exactly as many entries as the
tournament has vertices. -/
theorem length_eq_card (T : Tournament α) [Fintype α] {l : List α}
    (h : T.IsHamiltonianPath l) : l.length = Fintype.card α := by
  classical
  have hset : l.toFinset = Finset.univ := by
    ext a
    simp [h.2.1 a]
  rw [← Finset.card_univ, ← hset]
  exact (List.toFinset_card_of_nodup h.1).symm

end Tournament

end GoldbachCircleToolkit.TournamentHamiltonian
