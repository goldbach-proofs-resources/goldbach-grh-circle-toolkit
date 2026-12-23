/-
Copyright (c) 2026 StudyingFather. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StudyingFather
-/
import GoldbachCircleToolkit.InvolutionReflectionKit

namespace GoldbachCircleToolkit.InvolutionReflection

/-- The bound is attained by negation on a square. The two generators
are reflections across pairs of opposite edges. -/
theorem squareDemo :
    Function.fixedPoints (fun x : Fin 4 => -x) = ({0, 2} : Set (Fin 4)) := by
  let a : Fin 4 → Fin 4 := fun x => 1 - x
  let b : Fin 4 → Fin 4 := fun x => 3 - x
  have hc : Connected a b := by
    intro c ha hb i j
    have e (k : Fin 4) : c k = c 0 := by
      fin_cases k
      · rfl
      · exact ha 0
      · exact (hb 1).trans (ha 0)
      · exact hb 0
    exact (e i).trans (e j).symm
  apply fixed_points_eq_pair (a := a) (b := b) (s := fun x => -x)
    (fun x => sub_sub_cancel _ _) (fun x => neg_neg x) _ hc
  all_goals decide

end GoldbachCircleToolkit.InvolutionReflection
