/-
GridRepairKitDemo.lean

Worked numeric instances for `GridRepairKit`: every theorem below instantiates one
public lemma of the kit at concrete grid sizes, point sets and coordinates.

  * `grid_stride_count_thirty`        : `30 x 30` grid, stride `(6, 4)`, `24 * 26 = 624`.
  * `secant_insert_two_one`           : insert `(2, 1)` into `{(0,0),(1,1),(1,0)}`.
  * `secant_exchange_two_swap`        : drop `(0,0)`, add `(2,1)` and `(0,2)`.
  * `secant_grid_count_four`          : two points at `y = 2`, `x` from `{0,1,2,3}`.
  * `repair_cover_three`              : `3 x 3` grid, delete `(0,0)` from four points.
  * `repair_disjoint_two_triples`     : two disjoint vertical triples, `2 <= 2`.
  * `repair_budget_three_sets`        : three sets through `(0,0)`, `2 * 1 <= 3`.
  * `row_count_upper_five`            : five full rows, `10 <= 2 * 5`.
  * `row_saturation_three`            : `r = (2,2,2)`, total `6 = 2 * 3`.
  * `sparse_rows_three`               : `r = (2,1,2)`, `1 + 5 <= 2 * 3`.
  * `triple_sample_incidence_five_four` : `n = 5`, `k = 4`, one triple, count `2`.
  * `triple_alteration_five`          : `n = 5`, triples `{0,1,2}`, `{2,3,4}`.
  * `sample_conflict_budget_five_three` : `n = 5`, `k = 3`, `b = 1`.
  * `deletion_core_square_three`      : three collinear points, delete the least.
  * `repeated_residue_direction_positive_five` : `p = 5`, `(u,v) = (3,4)`, `(s,t) = (3,4)`.
-/
import GoldbachCircleToolkit.GridRepairKit

open Finset

namespace GoldbachCircleToolkit.GridRepair

open GoldbachCircleToolkit.IncidenceCollinearity

/-- The two-point set `{(0,0), (1,1)}` is in general position. -/
private theorem grid2_noThreeCollinear :
    noThreeCollinear ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr

/-- The three points `(0,0)`, `(1,1)`, `(1,0)` are in general position. -/
private theorem grid3_noThreeCollinear :
    noThreeCollinear ({(0, 0), (1, 1), (1, 0)} : Finset (ℤ × ℤ)) := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr | (simp only [collinear2D]; decide)

/-- On the `30 x 30` grid the translate `(6, 4)` keeps `24 * 26 = 624` points. -/
theorem grid_stride_count_thirty :
    (((Finset.range 30).product (Finset.range 30)).filter
      (fun z => z.1 + 6 < 30 ∧ z.2 + 4 < 30)).card = 624 := by
  rw [grid_stride_count]

/-- Adjoining `(2, 1)` to `{(0,0), (1,1), (1,0)}` keeps general position. -/
theorem secant_insert_two_one :
    noThreeCollinear (insert (2, 1) ({(0, 0), (1, 1), (1, 0)} : Finset (ℤ × ℤ))) := by
  rw [secant_insert (by decide)]
  refine ⟨grid3_noThreeCollinear, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | (simp only [collinear2D]; decide)

/-- Trading `(0, 0)` for `(2, 1)` and `(0, 2)` keeps general position. -/
theorem secant_exchange_two_swap :
    noThreeCollinear (insert (2, 1) (insert (0, 2)
      (({(0, 0), (1, 1), (1, 0)} : Finset (ℤ × ℤ)).erase (0, 0)))) := by
  refine secant_exchange grid3_noThreeCollinear (by decide) ?_ ?_
  · intro a ha b hb hab
    rw [show ({(0, 0), (1, 1), (1, 0)} : Finset (ℤ × ℤ)).erase (0, 0)
        = {(1, 1), (1, 0)} from by decide] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | (simp only [collinear2D]; decide)
  · intro a ha
    rw [show ({(0, 0), (1, 1), (1, 0)} : Finset (ℤ × ℤ)).erase (0, 0)
        = {(1, 1), (1, 0)} from by decide] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> (simp only [collinear2D]; decide)

/-- With `{(0,0), (1,1)}` fixed, one of `x = 0, 1, 2, 3` inserts at `y = 2`. -/
theorem secant_grid_count_four :
    ∃ x ∈ ({0, 1, 2, 3} : Finset ℤ),
      noThreeCollinear (insert (x, 2) ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by
  refine secant_grid_count grid2_noThreeCollinear ?_ (by decide)
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> decide

/-- On the `3 x 3` grid, deleting `(0, 0)` repairs `{(0,0),(1,1),(2,2),(0,1)}`. -/
theorem repair_cover_three :
    validGrid 3 ({(0, 0), (1, 1), (2, 2), (0, 1)} \ {(0, 0)} : Finset (ℕ × ℕ)) := by
  refine repair_cover ?_ ?_
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  · intro a ha b hb c hc hab hac hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | (simp only [collinear2D]; decide)

/-- Two disjoint column triples need the two deleted points `(0,0)`, `(1,0)`. -/
theorem repair_disjoint_two_triples :
    ({{(0, 0), (0, 1), (0, 2)}, {(1, 0), (1, 1), (1, 2)}} : Finset (Finset (ℕ × ℕ))).card
      ≤ ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)).card := by
  refine repair_disjoint ?_ ?_
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨(0, 0), by decide⟩
    · exact ⟨(1, 0), by decide⟩
  · intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      first | exact absurd rfl hne | decide

/-- Three sets through `(0, 0)` give the budget `2 * 1 <= 3`. -/
theorem repair_budget_three_sets :
    2 * ({(0, 0)} : Finset (ℕ × ℕ)).card
      ≤ ({{(0, 0), (0, 1)}, {(0, 0), (1, 0)}, {(0, 0), (1, 1)}} : Finset (Finset (ℕ × ℕ))).card := by
  refine repair_budget (f := fun _ => (0, 0)) ?_ ?_
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    rw [hp]
    decide

/-- Five rows with two points each satisfy the upper bound `10 <= 2 * 5`. -/
theorem row_count_upper_five :
    Finset.sum (Finset.range 5) (fun _ => 2) ≤ 2 * 5 :=
  row_count_upper (fun _ _ => le_rfl)

/-- Three full rows saturate the bound `6 = 2 * 3`. -/
theorem row_saturation_three :
    ∀ i : Fin 3, (fun _ : Fin 3 => (2 : ℕ)) i = 2 := by
  refine row_saturation (fun _ => le_rfl) ?_
  decide

/-- The row profile `(2, 1, 2)` on three rows. -/
private abbrev rows312 (i : Fin 3) : ℕ := if i.val = 1 then 1 else 2

/-- The sparse row of the profile `(2, 1, 2)` costs exactly one unit: `1 + 5 <= 6`. -/
theorem sparse_rows_three :
    ((univ : Finset (Fin 3)).filter (fun i => rows312 i < 2)).card + (∑ i, rows312 i) ≤ 2 * 3 :=
  sparse_rows (fun i => by fin_cases i <;> simp [rows312])

/-- With `n = 5`, `k = 4` and the triple `{0, 1, 2}`, the incidence count is `2`. -/
theorem triple_sample_incidence_five_four :
    (∑ T ∈ (univ : Finset (Fin 5)).powersetCard 4,
        (({{0, 1, 2}} : Finset (Finset (Fin 5))).filter (fun e => e ⊆ T)).card) = 2 := by
  rw [triple_sample_incidence (n := 5) (k := 4) (by decide) (by decide) ?_]
  · decide
  · intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    decide

/-- On `{0, 1, 2, 3, 4}` the triples `{0,1,2}` and `{2,3,4}` cost two points. -/
theorem triple_alteration_five :
    ∃ U ⊆ (univ : Finset (Fin 5)), (univ : Finset (Fin 5)).card ≤
      U.card + (({{0, 1, 2}, {2, 3, 4}} : Finset (Finset (Fin 5))).filter
        (fun e => e ⊆ (univ : Finset (Fin 5)))).card ∧
      ∀ e ∈ ({{0, 1, 2}, {2, 3, 4}} : Finset (Finset (Fin 5))), ¬ e ⊆ U := by
  refine triple_alteration ?_
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> decide

/-- With `n = 5`, `k = 3`, `b = 1` and one triple, a `3`-set survives one deletion. -/
theorem sample_conflict_budget_five_three :
    ∃ U : Finset (Fin 5), 3 ≤ U.card + 1 ∧
      ∀ e ∈ ({{0, 1, 2}} : Finset (Finset (Fin 5))), ¬ e ⊆ U := by
  refine sample_conflict_budget (n := 5) (k := 3) (b := 1) (by decide) (by decide) ?_ (by decide)
  intro e he
  rw [Finset.mem_singleton] at he
  rw [he]
  decide

/-- For `S = {(0,0),(1,1),(2,2)}` and the ordered collinear triples of `S`, the deleted
set is the single point `(0, 0)`. -/
theorem deletion_core_square_three :
    ∃ D : Finset (ℕ × ℕ), D ⊆ ({(0, 0), (1, 1), (2, 2)} : Finset (ℕ × ℕ)) ∧
      D.card = 1 := by
  classical
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (2, 2)}
  let P : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Prop := fun t =>
    collinear2D ((t.1.1.1 : ℤ), (t.1.1.2 : ℤ)) ((t.1.2.1 : ℤ), (t.1.2.2 : ℤ))
        ((t.2.1 : ℤ), (t.2.2 : ℤ)) ∧
      (t.1.1.1 < t.1.2.1 ∨ (t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2)) ∧
      (t.1.2.1 < t.2.1 ∨ (t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2))
  let : DecidablePred P := fun t => by
    dsimp only [P, collinear2D]
    infer_instance
  let T : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter P
  let D : Finset (ℕ × ℕ) := T.image (fun t => t.1.1)
  have hT : T.card = 1 := by decide
  have hD : D = {(0, 0)} := by decide
  obtain ⟨hDS, -, -, -⟩ := deletion_core S P T D rfl rfl
  exact ⟨D, hDS, by rw [hD]; decide⟩

/-- A positive step `p = 5` does not change the direction test. -/
theorem repeated_residue_direction_positive_five :
    (((((0 : ℤ) + 5 * 3) - 0) * (4 - 0) = (((0 : ℤ) + 5 * 4) - 0) * (3 - 0)) ↔
      (3 : ℤ) * (4 - 0) = (4 : ℤ) * (3 - 0)) :=
  repeated_residue_direction_positive (p := 5) (x := 0) (y := 0) (u := 3) (v := 4)
    (s := 3) (t := 4) (by norm_num)

end GoldbachCircleToolkit.GridRepair
