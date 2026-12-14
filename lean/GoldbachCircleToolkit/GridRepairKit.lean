import Mathlib
import GoldbachCircleToolkit.IncidenceCollinearityKit

/-!
# Grid Repair Kit: Sliding-Window Counts, Secant Insertion, and Repair Certificates

Reusable combinatorial toolkit for the *repair* side of the no-three-in-line problem on
integer grids: given a point set that is not in general position, how large must a
deleted set be, where can a point be inserted, and how do row constraints and sampled
triple conflicts bound the surviving subset.

1. **Grid point counts**: `grid_stride_count` counts the points of an `n × n` grid that
   leave room for a translate `(a, b)`; `validGrid` is the inside-the-grid and
   general-position predicate, with the `Nat` grid mapped into `Z x Z`.

2. **Secant insertion and exchange**: `secant_insert` characterizes when inserting one
   new point keeps general position; `secant_exchange` replaces one point by two;
   `secant_grid_count` is the pigeonhole criterion guaranteeing some `(x, y)` can be
   inserted (`secant_x_unique` is the private uniqueness step for non-horizontal
   secants).

3. **Repair certificates**: `repair_cover` (a bad-triple hitting set leaves a valid
   grid), `repair_disjoint` (matching lower bound for pairwise disjoint bad sets) and
   `repair_budget` (every deleted point certifies two conflicts, so `2 |D| <= |T|`).

4. **Row bounds**: `row_count_upper` (`sum r <= 2 n`), `row_saturation` (all rows are
   full when the total is `2 n`) and `sparse_rows` (a deficit count plus the total is
   at most `2 n`).

5. **Sampled conflicts and deletion cores**: `triple_sample_incidence` double counts
   the triples lying in a `k`-subset (`hit_set` is the private transversal helper),
   `triple_alteration` and `sample_conflict_budget` destroy every listed triple by
   deleting points, and `deletion_core` deletes one canonical point per ordered triple
   captured by an arbitrary decidable property. `repeated_residue_direction_positive`
   records that a positive-step translate does not change the direction test.

The collinearity predicate `collinear2D` and the general-position predicate
`noThreeCollinear` are imported from `GoldbachCircleToolkit.IncidenceCollinearityKit`
and are not redefined here; no determinant algebra is exported by this module.

Adapted from `Conjectures/NoThreeInLine/*` (Apache-2.0); see
`docs/attribution.d/GridRepairKit.md`.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.GridRepair

open Finset
open GoldbachCircleToolkit.IncidenceCollinearity

/-- A finite set of `Nat` lattice points is a *valid grid* for the `n × n` grid when all
its points have both coordinates below `n` and, after the injective cast into `Z × Z`, no
three of them are collinear. -/
def validGrid (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
    noThreeCollinear (S.image (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ))))

/-- Sliding-window count of grid points: among the `n × n` grid points, exactly
`(n - a) * (n - b)` leave room for the translate by `(a, b)` inside the grid. -/
lemma grid_stride_count {n a b : ℕ} :
    (((range n).product (range n)).filter (fun z => z.1 + a < n ∧ z.2 + b < n)).card
      = (n - a) * (n - b) := by
  have h : ((range n).product (range n)).filter (fun z => z.1 + a < n ∧ z.2 + b < n)
      = (range (n - a)).product (range (n - b)) := by
    ext z
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [h]
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]

/-- Single-point insertion criterion: a point `x` outside `S` may be adjoined while
preserving general position iff `S` is in general position and no pair of distinct points
of `S` is collinear with `x`. -/
lemma secant_insert {S : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (hx : x ∉ S) :
    noThreeCollinear (insert x S) ↔
      noThreeCollinear S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ collinear2D a b x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc hab hac hbc
      exact h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) c
        (Finset.mem_insert_of_mem hc) hab hac hbc
    · intro a ha b hb hab
      have hax : a ≠ x := fun h' => hx (h' ▸ ha)
      have hbx : b ≠ x := fun h' => hx (h' ▸ hb)
      exact h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) x
        (Finset.mem_insert_self x S) hab hax hbx
  · rintro ⟨hS, hcross⟩ a ha b hb c hc hab hac hbc
    by_cases hax : a = x
    · rw [hax] at hab hac ⊢
      have hbS : b ∈ S := by
        rcases Finset.mem_insert.mp hb with h | h
        · exact absurd h.symm hab
        · exact h
      have hcS : c ∈ S := by
        rcases Finset.mem_insert.mp hc with h | h
        · exact absurd h.symm hac
        · exact h
      intro h0
      exact hcross b hbS c hcS hbc (by
        simp only [collinear2D] at h0 ⊢
        linarith)
    · have haS : a ∈ S := by
        rcases Finset.mem_insert.mp ha with h | h
        · exact absurd h hax
        · exact h
      by_cases hbx : b = x
      · rw [hbx] at hab hbc ⊢
        have hcS : c ∈ S := by
          rcases Finset.mem_insert.mp hc with h | h
          · exact absurd h.symm hbc
          · exact h
        intro h0
        exact hcross a haS c hcS hac (by
          simp only [collinear2D] at h0 ⊢
          linarith)
      · have hbS : b ∈ S := by
          rcases Finset.mem_insert.mp hb with h | h
          · exact absurd h hbx
          · exact h
        by_cases hcx : c = x
        · rw [hcx] at hac hbc ⊢
          exact hcross a haS b hbS hab
        · have hcS : c ∈ S := by
            rcases Finset.mem_insert.mp hc with h | h
            · exact absurd h hcx
            · exact h
          exact hS a haS b hbS c hcS hab hac hbc

/-- Secant exchange: deleting one point `r` and adjoining two points `x, y` keeps general
position, provided `S` is in general position, the pairs of the remaining set stay
non-collinear with both `x` and `y`, and `x, y` are not collinear with any remaining
point. -/
lemma secant_exchange {S : Finset (ℤ × ℤ)} {r x y : ℤ × ℤ}
    (hS : noThreeCollinear S) (_hxy : x ≠ y)
    (h1 : ∀ a ∈ S.erase r, ∀ b ∈ S.erase r, a ≠ b → ¬ collinear2D a b x ∧ ¬ collinear2D a b y)
    (h2 : ∀ a ∈ S.erase r, ¬ collinear2D x y a) :
    noThreeCollinear (insert x (insert y (S.erase r))) := by
  intro a ha b hb c hc hab hac hbc
  rcases Finset.mem_insert.mp ha with haX | ha1
  · subst a
    rcases Finset.mem_insert.mp hb with hbX | hb1
    · subst b
      exact absurd rfl hab
    · rcases Finset.mem_insert.mp hb1 with hbY | hbT
      · subst b
        rcases Finset.mem_insert.mp hc with hcX | hc1
        · subst c
          exact absurd rfl hac
        · rcases Finset.mem_insert.mp hc1 with hcY | hcT
          · subst c
            exact absurd rfl hbc
          · exact h2 c hcT
      · rcases Finset.mem_insert.mp hc with hcX | hc1
        · subst c
          exact absurd rfl hac
        · rcases Finset.mem_insert.mp hc1 with hcY | hcT
          · subst c
            intro h0
            exact h2 b hbT ((collinear2D_symm_23 x b y).mp h0)
          · intro h0
            exact (h1 b hbT c hcT hbc).1
              ((collinear2D_symm_23 b x c).mp ((collinear2D_symm_12 x b c).mp h0))
  · rcases Finset.mem_insert.mp ha1 with haY | haT
    · subst a
      rcases Finset.mem_insert.mp hb with hbX | hb1
      · subst b
        rcases Finset.mem_insert.mp hc with hcX | hc1
        · subst c
          exact absurd rfl hbc
        · rcases Finset.mem_insert.mp hc1 with hcY | hcT
          · subst c
            exact absurd rfl hac
          · intro h0
            exact h2 c hcT ((collinear2D_symm_12 y x c).mp h0)
      · rcases Finset.mem_insert.mp hb1 with hbY | hbT
        · subst b
          exact absurd rfl hab
        · rcases Finset.mem_insert.mp hc with hcX | hc1
          · subst c
            intro h0
            exact h2 b hbT ((collinear2D_symm_12 y x b).mp ((collinear2D_symm_23 y b x).mp h0))
          · rcases Finset.mem_insert.mp hc1 with hcY | hcT
            · subst c
              exact absurd rfl hac
            · intro h0
              exact (h1 b hbT c hcT hbc).2
                ((collinear2D_symm_23 b y c).mp ((collinear2D_symm_12 y b c).mp h0))
    · rcases Finset.mem_insert.mp hb with hbX | hb1
      · subst b
        rcases Finset.mem_insert.mp hc with hcX | hc1
        · subst c
          exact absurd rfl hbc
        · rcases Finset.mem_insert.mp hc1 with hcY | hcT
          · subst c
            intro h0
            exact h2 a haT ((collinear2D_symm_23 x a y).mp ((collinear2D_symm_12 a x y).mp h0))
          · intro h0
            exact (h1 a haT c hcT hac).1 ((collinear2D_symm_23 a x c).mp h0)
      · rcases Finset.mem_insert.mp hb1 with hbY | hbT
        · subst b
          rcases Finset.mem_insert.mp hc with hcX | hc1
          · subst c
            intro h0
            exact h2 a haT ((collinear2D_symm_12 y x a).mp
              ((collinear2D_symm_23 y a x).mp ((collinear2D_symm_12 a y x).mp h0)))
          · rcases Finset.mem_insert.mp hc1 with hcY | hcT
            · subst c
              exact absurd rfl hbc
            · intro h0
              exact (h1 a haT c hcT hac).2 ((collinear2D_symm_23 a y c).mp h0)
        · rcases Finset.mem_insert.mp hc with hcX | hc1
          · subst c
            exact (h1 a haT b hbT hab).1
          · rcases Finset.mem_insert.mp hc1 with hcY | hcT
            · subst c
              exact (h1 a haT b hbT hab).2
            · exact hS a (Finset.mem_erase.mp haT).2 b (Finset.mem_erase.mp hbT).2
                c (Finset.mem_erase.mp hcT).2 hab hac hbc

/-- A non-horizontal secant meets a fixed horizontal line in at most one point: two points
`(x, y)`, `(u, y)` on the line through distinct points `p, q` with `p.2 ≠ y` coincide in
their first coordinate. -/
private lemma secant_x_unique {p q : ℤ × ℤ} {y x u : ℤ} (hpq : p ≠ q) (hpy : p.2 ≠ y)
    (hx : collinear2D p q (x, y)) (hu : collinear2D p q (u, y)) : x = u := by
  simp only [collinear2D] at hx hu
  have hdiff : (q.2 - p.2) * (x - u) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hq2 | hxu
  · have hq2eq : q.2 = p.2 := sub_eq_zero.mp hq2
    have h1' : (q.1 - p.1) * (y - p.2) = 0 := by
      rw [hq2, mul_zero] at hx
      exact hx
    rcases mul_eq_zero.mp h1' with hq1 | hyp
    · exact absurd (Prod.ext (sub_eq_zero.mp hq1).symm hq2eq.symm) hpq
    · exact absurd (sub_eq_zero.mp hyp).symm hpy
  · exact sub_eq_zero.mp hxu

/-- Secant insertion count (pigeonhole): if `S` is in general position, avoids the
horizontal line at height `y`, and the number of pairs of `S` is smaller than `|X|`, then
some `x ∈ X` can be inserted into `S` at height `y` while preserving general position. -/
lemma secant_grid_count {S : Finset (ℤ × ℤ)} {y : ℤ} {X : Finset ℤ}
    (hS : noThreeCollinear S) (hy : ∀ a ∈ S, a.2 ≠ y)
    (hcard : S.card * (S.card - 1) / 2 < X.card) :
    ∃ x ∈ X, noThreeCollinear (insert (x, y) S) := by
  classical
  let forb : Finset (ℤ × ℤ) → Finset ℤ :=
    fun P => X.filter (fun x => ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ collinear2D a b (x, y))
  have hforb_le : ∀ P ∈ S.powersetCard 2, (forb P).card ≤ 1 := by
    intro P hP
    obtain ⟨hPS, hP2⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hP2
    have hpS : p ∈ S := hPS (Finset.mem_insert_self p {q})
    have hpy : p.2 ≠ y := hy p hpS
    have hpair : ∀ x ∈ forb {p, q}, collinear2D p q (x, y) := by
      intro x hx
      obtain ⟨_, a, ha, b, hb, hab, hdab⟩ := Finset.mem_filter.mp hx
      have ha' : a = p ∨ a = q := by simpa using ha
      have hb' : b = p ∨ b = q := by simpa using hb
      rcases ha' with hpa | hpa <;> rcases hb' with hpb | hpb
      · rw [hpa, hpb] at hab
        exact absurd rfl hab
      · rw [hpa, hpb] at hdab
        exact hdab
      · rw [hpa, hpb] at hdab
        exact (collinear2D_symm_12 p q (x, y)).mpr hdab
      · rw [hpa, hpb] at hab
        exact absurd rfl hab
    refine Finset.card_le_one.mpr ?_
    intro x₁ hx₁ x₂ hx₂
    exact secant_x_unique hpq hpy (hpair x₁ hx₁) (hpair x₂ hx₂)
  let Bad : Finset ℤ := (S.powersetCard 2).biUnion forb
  have hBad_card : Bad.card < X.card := by
    have h1 : Bad.card ≤ ∑ P ∈ S.powersetCard 2, (forb P).card := Finset.card_biUnion_le
    have h2 : ∑ P ∈ S.powersetCard 2, (forb P).card ≤ ∑ _P ∈ S.powersetCard 2, 1 :=
      Finset.sum_le_sum hforb_le
    have h3 : (∑ _P ∈ S.powersetCard 2, 1) = (S.powersetCard 2).card := by simp
    have h4 : (S.powersetCard 2).card = S.card * (S.card - 1) / 2 := by
      rw [Finset.card_powersetCard, Nat.choose_two_right]
    omega
  obtain ⟨x, hxX, hxBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_card
  refine ⟨x, hxX, ?_⟩
  intro a ha b hb c hc hab hac hbc hd0
  have hnot_pair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ collinear2D u v (x, y) := by
    intro u hu v hv huv hduv
    have hsub : ({u, v} : Finset (ℤ × ℤ)) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu
      · rw [Finset.mem_singleton.mp hz']
        exact hv
    have hPmem : ({u, v} : Finset (ℤ × ℤ)) ∈ S.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair huv⟩
    have hxforb : x ∈ forb {u, v} :=
      Finset.mem_filter.mpr ⟨hxX, u, Finset.mem_insert_self u {v}, v,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv, hduv⟩
    exact hxBad (Finset.mem_biUnion.mpr ⟨{u, v}, hPmem, hxforb⟩)
  rcases Finset.mem_insert.mp ha with rfl | haS <;>
    rcases Finset.mem_insert.mp hb with rfl | hbS <;>
    rcases Finset.mem_insert.mp hc with rfl | hcS
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hac
  · exact hnot_pair b hbS c hcS hbc
      ((collinear2D_symm_23 b (x, y) c).mp ((collinear2D_symm_12 (x, y) b c).mp hd0))
  · exact absurd rfl hbc
  · exact hnot_pair a haS c hcS hac ((collinear2D_symm_23 a (x, y) c).mp hd0)
  · exact hnot_pair a haS b hbS hab hd0
  · exact hS a haS b hbS c hcS hab hac hbc hd0

/-- Repair cover: if every collinear triple of `U ⊆ [0, n) × [0, n)` meets the deleted set
`D`, then the remainder `U \ D` is a valid grid. -/
lemma repair_cover {n : ℕ} {U D : Finset (ℕ × ℕ)}
    (hU : ∀ z ∈ U, z.1 < n ∧ z.2 < n)
    (hbad : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
      collinear2D ((a.1 : ℤ), (a.2 : ℤ)) ((b.1 : ℤ), (b.2 : ℤ)) ((c.1 : ℤ), (c.2 : ℤ)) →
      a ∈ D ∨ b ∈ D ∨ c ∈ D) : validGrid n (U \ D) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact hU z (Finset.mem_sdiff.mp hz).1
  · intro p hp q hq r hr hpq hpr hqr hcol
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
    have hab : a ≠ b := fun h => hpq (by rw [h])
    have hac : a ≠ c := fun h => hpr (by rw [h])
    have hbc : b ≠ c := fun h => hqr (by rw [h])
    rcases hbad a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
      c (Finset.mem_sdiff.mp hc).1 hab hac hbc hcol with h | h | h
    · exact (Finset.mem_sdiff.mp ha).2 h
    · exact (Finset.mem_sdiff.mp hb).2 h
    · exact (Finset.mem_sdiff.mp hc).2 h

/-- Pairwise disjoint bad sets each met by the deleted set `D` give a matching lower
bound: there are at most `|D|` of them. -/
lemma repair_disjoint {T : Finset (Finset (ℕ × ℕ))} {D : Finset (ℕ × ℕ)}
    (hT : ∀ A ∈ T, (A ∩ D).Nonempty) (hD : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) :
    T.card ≤ D.card := by
  classical
  have hwit : ∀ A ∈ T, ∃ p, p ∈ A ∧ p ∈ D := by
    intro A hA
    obtain ⟨p, hp⟩ := hT A hA
    exact ⟨p, Finset.mem_inter.mp hp⟩
  choose f hf using hwit
  let g : Finset (ℕ × ℕ) → ℕ × ℕ := fun A => if h : A ∈ T then f A h else (0, 0)
  have hg : ∀ A ∈ T, g A ∈ D := by
    intro A hA
    simp only [g, dite_eq_left hA]
    exact (hf A hA).2
  have hginj : ∀ A ∈ T, ∀ B ∈ T, g A = g B → A = B := by
    intro A hA B hB heq
    simp only [g, dite_eq_left hA, dite_eq_left hB] at heq
    by_contra hne
    have hdisj := hD A hA B hB hne
    have hA' : f A hA ∈ A := (hf A hA).1
    have hB' : f B hB ∈ B := (hf B hB).1
    rw [heq] at hA'
    exact Finset.disjoint_left.mp hdisj hA' hB'
  exact Finset.card_le_card_of_injOn g hg hginj

/-- Repair budget: if every bad set in `T` is certified by a point of `D` and every point
of `D` certifies at least two of them, then `2 |D| ≤ |T|`. -/
lemma repair_budget {T : Finset (Finset (ℕ × ℕ))} {D : Finset (ℕ × ℕ)}
    {f : Finset (ℕ × ℕ) → ℕ × ℕ} (h1 : ∀ A ∈ T, f A ∈ A ∧ f A ∈ D)
    (h2 : ∀ p ∈ D, 2 ≤ (T.filter (fun A => f A = p)).card) : 2 * D.card ≤ T.card := by
  calc 2 * D.card = ∑ p ∈ D, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ D, (T.filter (fun A => f A = p)).card := Finset.sum_le_sum (fun p hp => h2 p hp)
    _ = T.card := (Finset.card_eq_sum_card_fiberwise (fun A hA => (h1 A hA).2)).symm

/-- Row count upper bound: if every one of the first `n` rows carries at most two points,
the total count is at most `2 n`. -/
lemma row_count_upper {n : ℕ} {counts : ℕ → ℕ} (h : ∀ i < n, counts i ≤ 2) :
    Finset.sum (range n) counts ≤ 2 * n := by
  calc
    Finset.sum (range n) counts ≤ Finset.sum (range n) (fun _ => 2) :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = 2 * n := by simp [Nat.mul_comm]

/-- Row saturation: with at most two points per row and a total of `2 n`, every row
carries exactly two points. -/
lemma row_saturation {n : ℕ} {r : Fin n → ℕ} (h2 : ∀ i, r i ≤ 2)
    (hsum : (∑ i, r i) = 2 * n) : ∀ i, r i = 2 := by
  intro i
  by_contra hne
  have hn : 1 ≤ n := by
    have := i.isLt
    omega
  have hlt : r i < 2 := lt_of_le_of_ne (h2 i) hne
  have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hcard : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin]
  have hbound : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, r j ≤ 2 * (n - 1) := by
    have h1 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, r j
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (2 : ℕ) :=
      Finset.sum_le_sum (fun j _ => h2 j)
    have h2' : ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i, (2 : ℕ)
        = ((Finset.univ : Finset (Fin n)).erase i).card * 2 := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [h2', hcard] at h1
    omega
  have hsplit : (∑ j, r j)
      = r i + ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, r j := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n)) r hmem, Nat.add_comm]
  rw [hsplit] at hsum
  omega

/-- Sparse rows: for at most two points per row, the number of rows with fewer than two
points plus the total number of points is at most `2 n`. -/
lemma sparse_rows {n : ℕ} {r : Fin n → ℕ} (h2 : ∀ i, r i ≤ 2) :
    ((univ : Finset (Fin n)).filter (fun i => r i < 2)).card + (∑ i, r i) ≤ 2 * n := by
  classical
  have hcard : ((univ : Finset (Fin n)).filter (fun i => r i < 2)).card
      + ((univ : Finset (Fin n)).filter (fun i => ¬ r i < 2)).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i => r i < 2)
    have hc : (univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hsumsplit : ∑ i, r i
      = ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), r i
        + ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), r i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i => r i < 2) (f := r)]
  have hcardA : ((univ : Finset (Fin n)).filter (fun i => r i < 2)).card
      = ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (1 : ℕ) :=
    Finset.card_eq_sum_ones _
  have hA : ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (1 + r i)
      ≤ ∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (2 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : r i < 2 := (Finset.mem_filter.mp hi).2
    omega
  have hB : ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), r i
      ≤ ∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), (2 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : ¬ r i < 2 := (Finset.mem_filter.mp hi).2
    have := h2 i
    omega
  have h2sum : ∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (2 : ℕ)
        + ∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), (2 : ℕ) = 2 * n := by
    rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    omega
  calc ((univ : Finset (Fin n)).filter (fun i => r i < 2)).card + ∑ i, r i
      = (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (1 : ℕ))
        + (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), r i
          + ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), r i) := by
        rw [hcardA, hsumsplit]
    _ = (∑ i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (1 + r i))
        + ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), r i := by
        rw [Finset.sum_add_distrib]
        ring
    _ ≤ (∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => r i < 2), (2 : ℕ))
        + ∑ _i ∈ (univ : Finset (Fin n)).filter (fun i => ¬ r i < 2), (2 : ℕ) :=
        add_le_add hA hB
    _ = 2 * n := h2sum

/-- Triple sample incidence (double counting): summing over all `k`-subsets the number of
listed triples they contain counts each listed triple once for every way of completing it,
namely `|E| * C(n - 3, k - 3)`. -/
lemma triple_sample_incidence {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (_hkn : k ≤ n) (hE : ∀ e ∈ E, e.card = 3) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, (E.filter (fun e => e ⊆ T)).card)
      = E.card * Nat.choose (n - 3) (k - 3) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ E,
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, if e ⊆ T then 1 else 0) =
        Nat.choose (n - 3) (k - 3) := by
    intro e he
    have hecard : e.card = 3 := hE e he
    rw [← Finset.card_filter]
    have hbij : ((Finset.univ \ e).powersetCard (k - 3)).card =
        (((univ : Finset (Fin n)).powersetCard k).filter (fun T => e ⊆ T)).card := by
      refine Finset.card_bij (fun S _ => e ∪ S) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hdisj : Disjoint e S := by
          rw [Finset.disjoint_left]
          intro x hxe hxS
          exact (Finset.mem_sdiff.mp (hS.1 hxS)).2 hxe
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hecard, hS.2]
        omega
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_powersetCard] at hS₁ hS₂
        ext x
        constructor
        · intro hx
          have hxn : x ∉ e := (Finset.mem_sdiff.mp (hS₁.1 hx)).2
          have hmem : x ∈ e ∪ S₂ := heq ▸ Finset.mem_union_right e hx
          exact (Finset.mem_union.mp hmem).resolve_left hxn
        · intro hx
          have hxn : x ∉ e := (Finset.mem_sdiff.mp (hS₂.1 hx)).2
          have hmem : x ∈ e ∪ S₁ := heq.symm ▸ Finset.mem_union_right e hx
          exact (Finset.mem_union.mp hmem).resolve_left hxn
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        refine ⟨T \ e, ?_, Finset.union_sdiff_of_subset hT.2⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · have hsplit := Finset.card_sdiff_add_card_eq_card hT.2
          omega
    rw [← hbij, Finset.card_powersetCard]
    have hdiff : (Finset.univ \ e : Finset (Fin n)).card = n - 3 := by
      have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e)
      have huniv : (univ : Finset (Fin n)).card = n := by simp
      omega
    rw [hdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Hitting-set helper: every family of nonempty subsets of `T` has a transversal `H`
inside `T` of size at most the number of sets. -/
private lemma hit_set {n : ℕ} (T : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hF : ∀ e ∈ F, e.Nonempty ∧ e ⊆ T) :
    ∃ H ⊆ T, H.card ≤ F.card ∧ ∀ e ∈ F, ∃ x ∈ H, x ∈ e := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset T, by simp, by simp⟩
  | @insert e s hes ih =>
    obtain ⟨H, hHT, hHcard, hHhit⟩ := ih (fun e' he' => hF e' (Finset.mem_insert_of_mem he'))
    obtain ⟨⟨x, hxe⟩, heT⟩ := hF e (Finset.mem_insert_self e s)
    refine ⟨insert x H, Finset.insert_subset (heT hxe) hHT, ?_, ?_⟩
    · calc (insert x H).card ≤ H.card + 1 := Finset.card_insert_le x H
        _ ≤ s.card + 1 := Nat.add_le_add_right hHcard 1
        _ = (insert e s).card := (Finset.card_insert_of_notMem hes).symm
    · intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he's
      · exact ⟨x, Finset.mem_insert_self x H, hxe⟩
      · obtain ⟨y, hyH, hye'⟩ := hHhit e' he's
        exact ⟨y, Finset.mem_insert_of_mem hyH, hye'⟩

/-- Triple alteration: deleting one transversal set of points destroys every listed triple
inside `T`, at the cost of at most one point per triple. -/
lemma triple_alteration {n : ℕ} {T : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (hE : ∀ e ∈ E, e.card = 3) :
    ∃ U ⊆ T, T.card ≤ U.card + (E.filter (fun e => e ⊆ T)).card ∧ ∀ e ∈ E, ¬ e ⊆ U := by
  let F := E.filter (fun e => e ⊆ T)
  have hF : ∀ e ∈ F, e.Nonempty ∧ e ⊆ T := by
    intro e he
    have ⟨heE, heT⟩ := Finset.mem_filter.mp he
    have hcard := hE e heE
    exact ⟨Finset.card_pos.mp (by omega), heT⟩
  obtain ⟨H, hHT, hHcard, hHhit⟩ := hit_set T F hF
  refine ⟨T \ H, Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit := Finset.card_sdiff_add_card_eq_card hHT
    change T.card ≤ (T \ H).card + F.card
    omega
  · intro e heE heU
    have heT : e ⊆ T := Finset.Subset.trans heU Finset.sdiff_subset
    have heF : e ∈ F := Finset.mem_filter.mpr ⟨heE, heT⟩
    obtain ⟨x, hxH, hxe⟩ := hHhit e heF
    exact (Finset.mem_sdiff.mp (heU hxe)).2 hxH

/-- Sample conflict budget: if the average number of listed triples per `k`-subset is at
most `b`, some `k`-subset has a deletion of at most `b` points destroying every listed
triple, so a `k`-subset of size at least `k - b` survives. -/
lemma sample_conflict_budget {n k b : ℕ} {E : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (hkn : k ≤ n) (hE : ∀ e ∈ E, e.card = 3)
    (hbud : E.card * Nat.choose (n - 3) (k - 3) ≤ b * Nat.choose n k) :
    ∃ U : Finset (Fin n), k ≤ U.card + b ∧ ∀ e ∈ E, ¬ e ⊆ U := by
  let P := (univ : Finset (Fin n)).powersetCard k
  have hPcard : P.card = Nat.choose n k := by
    simp [P]
  have hPpos : 0 < P.card := by
    rw [hPcard]
    exact Nat.choose_pos hkn
  have hsum : (∑ T ∈ P, (E.filter (fun e => e ⊆ T)).card) ≤ b * P.card := by
    rw [triple_sample_incidence hk hkn hE, hPcard]
    exact hbud
  have hex : ∃ T ∈ P, (E.filter (fun e => e ⊆ T)).card ≤ b := by
    by_contra hall
    push Not at hall
    have hge : ∑ T ∈ P, (b + 1) ≤ ∑ T ∈ P, (E.filter (fun e => e ⊆ T)).card :=
      Finset.sum_le_sum (fun T hT => Nat.succ_le_of_lt (hall T hT))
    rw [Finset.sum_const, smul_eq_mul] at hge
    nlinarith
  obtain ⟨T, hTP, hTb⟩ := hex
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTP).2
  let F := E.filter (fun e => e ⊆ T)
  have hF : ∀ e ∈ F, e.Nonempty ∧ e ⊆ T := by
    intro e he
    have ⟨heE, heT⟩ := Finset.mem_filter.mp he
    have hcard := hE e heE
    exact ⟨Finset.card_pos.mp (by omega), heT⟩
  obtain ⟨H, hHT, hHcard, hHhit⟩ := hit_set T F hF
  refine ⟨T \ H, ?_, ?_⟩
  · have hsplit := Finset.card_sdiff_add_card_eq_card hHT
    have hFb : F.card ≤ b := hTb
    omega
  · intro e heE heU
    have heT : e ⊆ T := Finset.Subset.trans heU Finset.sdiff_subset
    have heF : e ∈ F := Finset.mem_filter.mpr ⟨heE, heT⟩
    obtain ⟨x, hxH, hxe⟩ := hHhit e heF
    exact (Finset.mem_sdiff.mp (heU hxe)).2 hxH

/-- Deletion core: deleting the first coordinate of every ordered triple captured by an
arbitrary decidable property yields a subset of `S` that is free of captured triples, at
no greater cost than the number of captured triples. -/
lemma deletion_core {α : Type*} [DecidableEq α] (S : Finset α)
    (P : (α × α) × α → Prop) [DecidablePred P] (T : Finset ((α × α) × α))
    (D : Finset α) (hT : T = ((S ×ˢ S) ×ˢ S).filter P)
    (hD : D = T.image (fun t => t.1.1)) :
    D ⊆ S ∧ D.card ≤ T.card ∧ (((S \ D) ×ˢ (S \ D)) ×ˢ (S \ D)).filter P = ∅ ∧
      (S \ D).card + T.card ≥ S.card := by
  have hmemT : ∀ t, t ∈ T ↔ t ∈ (S ×ˢ S) ×ˢ S ∧ P t := by
    intro t
    rw [hT]
    exact Finset.mem_filter
  have hmemD : ∀ a, a ∈ D ↔ ∃ t ∈ T, t.1.1 = a := by
    intro a
    rw [hD]
    exact Finset.mem_image
  have hcard : D.card ≤ T.card := by
    rw [hD]
    exact Finset.card_image_le
  have hDS : D ⊆ S := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := (hmemD a).mp ha
    exact (Finset.mem_product.mp (Finset.mem_product.mp ((hmemT t).mp ht).1).1).1
  refine ⟨hDS, hcard, ?_, ?_⟩
  · rw [Finset.filter_eq_empty_iff]
    intro t ht hP
    have h1 := Finset.mem_product.mp ht
    have h2 := Finset.mem_product.mp h1.1
    have ha := Finset.mem_sdiff.mp h2.1
    have hb := Finset.mem_sdiff.mp h2.2
    have hc := Finset.mem_sdiff.mp h1.2
    exact ha.2 ((hmemD _).mpr ⟨t, (hmemT t).mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, hc.1⟩, hP⟩, rfl⟩)
  · have h3 := Finset.card_sdiff_add_card_eq_card hDS
    omega

/-- Positive-step direction invariance: translating a point by a positive multiple `p` of a
pair of integer displacements does not change the direction test. -/
lemma repeated_residue_direction_positive {p x y u v s t : ℤ} (hp : 0 < p) :
    (((x + p * u) - x) * (t - y) = ((y + p * v) - y) * (s - x) ↔ u * (t - y) = v * (s - x)) := by
  have hx : (x + p * u) - x = p * u := by ring
  have hy : (y + p * v) - y = p * v := by ring
  rw [hx, hy]
  constructor
  · intro h
    have h' : p * (u * (t - y)) = p * (v * (s - x)) := by
      calc p * (u * (t - y)) = p * u * (t - y) := by ring
        _ = p * v * (s - x) := h
        _ = p * (v * (s - x)) := by ring
    exact mul_left_cancel₀ hp.ne' h'
  · intro h
    calc p * u * (t - y) = p * (u * (t - y)) := by ring
      _ = p * (v * (s - x)) := by rw [h]
      _ = p * v * (s - x) := by ring

end GoldbachCircleToolkit.GridRepair
