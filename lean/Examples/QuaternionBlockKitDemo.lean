/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.
-/
import GoldbachCircleToolkit.QuaternionBlockKit

open Finset GoldbachCircleToolkit.QuaternionBlockKit
namespace GoldbachCircleToolkit.QuaternionBlockKitDemo

/-- Omit pairs in the same group. The labels need no ordering. -/
theorem distinct_groups {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (label : ι → β) (X Z : ι → Vec) :
    (2 * ∑ i ∈ s, dot (X i) (Z i))^2 ≤
      4 * ∑ p ∈ (s ×ˢ s).filter (fun p => label p.1 ≠ label p.2), score X Z p +
        ∑ p ∈ (s ×ˢ s).filter (fun p => label p.1 = label p.2),
          energy (X p.1) (Z p.1) * energy (X p.2) (Z p.2) :=
  masked_bound s X Z fun p => label p.1 = label p.2

/-- Equal input rows attain the one-pair estimate. -/
theorem sharp (x : Vec) :
    4 * dot (corr x x) (corr x x) = energy x x * energy x x := by
  rw [← same_side, norm_mix, energy]
  ring

end GoldbachCircleToolkit.QuaternionBlockKitDemo
