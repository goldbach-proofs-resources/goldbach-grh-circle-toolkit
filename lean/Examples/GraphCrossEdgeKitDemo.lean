/-
GraphCrossEdgeKitDemo.lean

Worked instances for `GoldbachCircleToolkit.GraphCrossEdge`.  Every theorem below instantiates
one general statement of the kit at explicitly listed finite graphs:

  * `P3`      : the path `0 — 1 — 2` on `Fin 3`, edges `{0,1}` and `{1,2}`;
  * `K3`      : the triangle on `Fin 3`, all three edges (`⊤`);
  * `C4`      : the cycle `0 — 1 — 2 — 3 — 0` on `Fin 4`, edges `{0,1}`, `{1,2}`, `{2,3}`,
                `{3,0}`;
  * `K3plus1` : `Fin 4` with the triangle on `{0,1,2}` and vertex `3` isolated;
  * `K4`      : the complete graph on `Fin 4`, all six edges (`⊤`).

  * `crossEdges_symm_p3`            : on `P3` the cut `{0,1} → {1,2}` has 2 edges, and so does
                                      the transposed cut.
  * `card_crossEdges_eq_sum_p3`     : the same cut as a double sum, value 2.
  * `sum_degree_eq_crossEdges_univ_k3` : on `K3` with `X = {0,1}` the degree sum is `2 + 2 = 4`
                                      and so is the cut towards `univ`.
  * `sum_degree_partition_c4`       : on `C4` with `S = {0,2}` and `T = {1,3}` the degree sum
                                      `4` equals `0 + 4 + 0`.
  * `lovaszA_k3`                    : on `K3` with `α = β = 1`, `S = {0}`, `T = {1}` the
                                      quantity `lovaszA` is `1`.
  * `lovaszA_ineq_k3`               : the two sides of the inequality are both `2`.
  * `lovaszA_ineq_k3_holds`         : the inequality itself, instantiated at that data.
  * `component_card_ge_of_boundary_lt_k3plus1` : on `K3plus1` the set `C = {0,1,2}` of degree
                                      `2` has empty boundary, so `2 + 1 ≤ 3`.
  * `outDeg_add_inDeg_c4`           : on `C4` with the initial orientation, out + in` = 2.
  * `rev_outDeg_c4`, `rev_inDeg_c4` : reversing the initial orientation on `C4` swaps the two.
  * `p3Orientation_outDeg`, `p3Orientation_inDeg`, `p3Orientation_balanced` :
                                      the explicit orientation `0 → 1 → 2` of `P3`, with
                                      out-degrees `1, 1, 0`, in-degrees `0, 1, 1` and signed
                                      differences `1, 0, -1`.
  * `exists_balanced_orientation_k3`, `_c4`, `_p3` :
                                      balanced orientations exist on the three graphs.
-/
import GoldbachCircleToolkit.GraphCrossEdgeKit

open Finset

namespace GoldbachCircleToolkit.GraphCrossEdge

/-! ### The five concrete graphs -/

/-- The path `0 — 1 — 2` on `Fin 3`. -/
abbrev P3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2)

/-- The triangle on `Fin 3`. -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤

/-- The cycle `0 — 1 — 2 — 3 — 0` on `Fin 4`. -/
abbrev C4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v => (u.val + 1) % 4 = v.val

/-- The graph on `Fin 4` whose edges are exactly the three edges of the triangle `{0,1,2}`;
vertex `3` is isolated. -/
abbrev K3plus1 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v => u.val < 3 ∧ v.val < 3

/-- The complete graph on `Fin 4`. -/
abbrev K4 : SimpleGraph (Fin 4) := ⊤

/-! ### Cut edges and degree partitions -/

/-- On `P3` the cut from `{0,1}` to `{1,2}` has two edges, and transposing the sides keeps
the count at two. -/
theorem crossEdges_symm_p3 :
    (crossEdges P3 ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))).card = 2 := by
  rw [crossEdges_symm P3 ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))]
  decide

/-- On `P3` the cut from `{0,1}` to `{1,2}` is the double sum of the neighbour counts, value
two. -/
theorem card_crossEdges_eq_sum_p3 :
    (crossEdges P3 ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))).card = 2 := by
  rw [card_crossEdges_eq_sum]
  decide

/-- On `K3` with `X = {0,1}` the degree sum is `2 + 2 = 4`, matching the cut towards `univ`. -/
theorem sum_degree_eq_crossEdges_univ_k3 :
    ∑ x ∈ ({0, 1} : Finset (Fin 3)), K3.degree x = 4 := by
  rw [sum_degree_eq_crossEdges_univ]
  decide

/-- On `C4` with `S = {0,2}` and `T = {1,3}` the degree sum over `S` is `2 + 2 = 4`, and the
partition reads `4 = 0` (inside `S`) `+ 4` (from `S` to `T`) `+ 0` (from `S` to the rest). -/
theorem sum_degree_partition_c4 :
    ∑ v ∈ ({0, 2} : Finset (Fin 4)), C4.degree v = 4 := by
  rw [sum_degree_partition C4 ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) (by decide)]
  decide

/-! ### The Lovász-type inequality -/

/-- On `K3` with `α = β = 1`, `S = {0}` and `T = {1}`: `1 * 1 + min 2 1 - 1 = 1`. -/
theorem lovaszA_k3 :
    lovaszA K3 1 1 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) = 1 := by
  decide

/-- The two sides of `lovaszA_ineq` at that data both equal `2`. -/
theorem lovaszA_ineq_k3 :
    ((1 : ℤ) * (crossEdges K3 ({0} : Finset (Fin 3)) (Finset.univ \ ({0} ∪ {1}))).card +
        (1 : ℤ) * (crossEdges K3 ({1} : Finset (Fin 3))
          (Finset.univ \ ({0} ∪ {1}))).card = 2) ∧
      (((1 + 1 : ℕ) : ℤ) * lovaszA K3 1 1 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) = 2) := by
  refine ⟨by decide, by decide⟩

/-- The inequality of the kit, instantiated on `K3` with `α = β = 1`, `S = {0}`, `T = {1}`. -/
theorem lovaszA_ineq_k3_holds :
    (1 : ℤ) * (crossEdges K3 ({0} : Finset (Fin 3)) (Finset.univ \ ({0} ∪ {1}))).card +
        (1 : ℤ) * (crossEdges K3 ({1} : Finset (Fin 3))
          (Finset.univ \ ({0} ∪ {1}))).card ≤
      ((1 + 1 : ℕ) : ℤ) * lovaszA K3 1 1 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) :=
  lovaszA_ineq K3 1 1 (by intro v; fin_cases v <;> decide) _ _ (by decide)

/-! ### Boundary smaller than the degree -/

/-- On `K3plus1` the set `C = {0,1,2}` has degree `2` at each of its vertices and empty
boundary, so the conclusion `2 + 1 ≤ 3` is tight. -/
theorem component_card_ge_of_boundary_lt_k3plus1 :
    (2 : ℕ) + 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card :=
  component_card_ge_of_boundary_lt K3plus1 2 ({0, 1, 2} : Finset (Fin 4))
    (by decide) (by intro v; fin_cases v <;> decide) (by decide)

/-! ### Balanced orientations -/

/-- On `C4` the initial orientation keeps out + in equal to the degree `2` at every vertex. -/
theorem outDeg_add_inDeg_c4 :
    ∀ v : Fin 4,
      (Orientation.initial C4).outDeg v + (Orientation.initial C4).inDeg v = C4.degree v :=
  fun v => Orientation.outDeg_add_inDeg (Orientation.initial C4) v

/-- Reversing the initial orientation on `C4` swaps out-degree and in-degree. -/
theorem rev_outDeg_c4 :
    ∀ v : Fin 4, (Orientation.initial C4).rev.outDeg v = (Orientation.initial C4).inDeg v :=
  fun v => Orientation.rev_outDeg (Orientation.initial C4) v

/-- Reversing the initial orientation on `C4` swaps in-degree and out-degree. -/
theorem rev_inDeg_c4 :
    ∀ v : Fin 4, (Orientation.initial C4).rev.inDeg v = (Orientation.initial C4).outDeg v :=
  fun v => Orientation.rev_inDeg (Orientation.initial C4) v

/-- The explicit orientation `0 → 1 → 2` of `P3`. -/
def p3Orientation : Orientation P3 where
  dir u v := decide (P3.Adj u v ∧ u.val < v.val)
  loopless := by intro v; fin_cases v <;> decide
  antisym := by intro u v h; fin_cases u <;> fin_cases v <;> simp_all
  covers := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Its out-degrees are `1, 1, 0`. -/
theorem p3Orientation_outDeg :
    p3Orientation.outDeg 0 = 1 ∧ p3Orientation.outDeg 1 = 1 ∧ p3Orientation.outDeg 2 = 0 := by
  decide

/-- Its in-degrees are `0, 1, 1`. -/
theorem p3Orientation_inDeg :
    p3Orientation.inDeg 0 = 0 ∧ p3Orientation.inDeg 1 = 1 ∧ p3Orientation.inDeg 2 = 1 := by
  decide

/-- The signed differences of that orientation are `1, 0, -1`, so it is balanced. -/
theorem p3Orientation_balanced :
    ∀ v : Fin 3, ((p3Orientation.outDeg v : ℤ) - (p3Orientation.inDeg v : ℤ)).natAbs ≤ 1 := by
  intro v; fin_cases v <;> decide

/-- A balanced orientation exists on `K3`. -/
theorem exists_balanced_orientation_k3 :
    ∃ o : Orientation K3, ∀ v : Fin 3, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 :=
  exists_balanced_orientation K3

/-- A balanced orientation exists on `C4`. -/
theorem exists_balanced_orientation_c4 :
    ∃ o : Orientation C4, ∀ v : Fin 4, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 :=
  exists_balanced_orientation C4

/-- A balanced orientation exists on `P3`. -/
theorem exists_balanced_orientation_p3 :
    ∃ o : Orientation P3, ∀ v : Fin 3, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 :=
  exists_balanced_orientation P3

/-- A balanced orientation exists on `K4`, whose vertices all have degree `3`. -/
theorem exists_balanced_orientation_k4 :
    ∃ o : Orientation K4, ∀ v : Fin 4, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 :=
  exists_balanced_orientation K4

end GoldbachCircleToolkit.GraphCrossEdge
