import Mathlib
import GoldbachCircleToolkit.OddPerfectSigmaGraphKit

/-!
End-to-end demo for `OddPerfectSigmaGraphKit`: from the Euler form of an odd perfect
number, the special prime `p` lies on a directed cycle of the normalized sigma graph
(`every_vertex_on_cycle`, Corollary 3.5), and every edge lies on a directed cycle
(`every_edge_on_cycle`).
-/

namespace GoldbachCircleToolkitExamples.OddPerfectSigmaGraph

open GoldbachCircleToolkit.OddPerfectSigmaGraphKit

/-- From an Euler form, the special prime `p` lies on a directed cycle. -/
theorem oddPerfectSigmaGraphDemo (S : EulerForm) :
    Relation.TransGen (edge S) S.p S.p := by
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt S.hn_perf.2
  have hp_mem : S.p ∈ S.n.primeFactors := S.hp.mem_primeFactors S.p_dvd_n hn_ne
  exact every_vertex_on_cycle S hp_mem

/-- Every edge of the normalized sigma graph lies on a directed cycle. -/
theorem oddPerfectSigmaGraphEdgeOnCycleDemo (S : EulerForm) {q r : ℕ} (hqr : edge S q r) :
    Relation.TransGen (edge S) q q :=
  every_edge_on_cycle S hqr

end GoldbachCircleToolkitExamples.OddPerfectSigmaGraph
