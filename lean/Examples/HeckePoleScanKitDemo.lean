import GoldbachCircleToolkit.HeckePoleScanKit

/-!
End-to-end demo for `HeckePoleScanKit`: exercises `Scan.task_iff`, the cubic-log failure-window
bound `Scan.window_missed`, and the density-1 conclusion `Scan.task_density`.
-/

set_option linter.concreteInstances false

namespace GoldbachCircleToolkitExamples.HeckePoleScan

open Finset Filter Topology
open scoped Classical
open GoldbachCircleToolkit.HeckePoleLong

/-- Exact equivalence between the self-contained `Scan.taskAt n` and `GoalAt n`. -/
theorem heckePoleScanTaskIffDemo (n : ℕ) :
    HeckeShadow.Scan.taskAt n ↔ HeckeShadow.GoalAt n :=
  HeckeShadow.Scan.task_iff n

/-- Short-window cubic-log upper bound on failures under `HeckeDeligneData`. -/
theorem heckePoleScanWindowMissedDemo [HeckeShadow.HeckeDeligneData]
    {X H : ℕ} (hx : 93 ≤ X) (hh : H ≤ X) :
    (((Icc X (X + H)).filter fun m => ¬HeckeShadow.Scan.taskAt (2 * m)).card : ℝ) ≤
      HeckeShadow.Scan.constant * Real.log (4 * X) ^ 3 :=
  HeckeShadow.Scan.window_missed hx hh

/-- Density-1 convergence of `Scan.taskAt (2 * m)` under `HeckeDeligneData`. -/
theorem heckePoleScanTaskDensityDemo [HeckeShadow.HeckeDeligneData] :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun m => HeckeShadow.Scan.taskAt (2 * m)).card : ℝ) / N)
      atTop (𝓝 1) :=
  HeckeShadow.Scan.task_density

end GoldbachCircleToolkitExamples.HeckePoleScan
