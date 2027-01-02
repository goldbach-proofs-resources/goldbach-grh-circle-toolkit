import GoldbachCircleToolkit.HeckePoleLongModelKit

/-!
End-to-end demo for `HeckePoleLongModelKit`: exercises the unconditional near-zero phase
stability bound `Pole.near_zero_phase`, the window usability theorem `Pole.usable_self`,
and the explicit `n^(11/2)` flat-barrier separation `Pole.model_separation`.
-/

set_option linter.concreteInstances false

namespace GoldbachCircleToolkitExamples.HeckePoleLongModel

open Filter
open GoldbachCircleToolkit.HeckePoleLong

/-- Unconditional phase stability near `cos x = 0` for the even cosine wave. -/
theorem heckePoleNearZeroPhaseDemo (m : ℕ) (x : ℝ) :
    |HeckeShadow.EvenKernel.wave m x - (-1 : ℝ) ^ m| ≤ 2 * m * |Real.cos x| :=
  HeckeShadow.Pole.near_zero_phase m x

/-- Unconditional eventual usability of the self-length window `usable n (length n)`. -/
theorem heckePoleUsableSelfDemo :
    ∀ᶠ n : ℕ in atTop, HeckeShadow.Pole.usable n (HeckeShadow.Pole.length n) :=
  HeckeShadow.Pole.usable_self

/-- Explicit flat-model separation at long steps `n^6` vs. usable short steps `H < n^(11/2)`. -/
theorem heckePoleModelSeparationDemo
    [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      HeckeShadow.Pole.bandMean HeckeShadow.Pole.flat (HeckeShadow.Jacobi.samples n a)
          (HeckeShadow.Pole.length n) (n ^ 6) ≤ 1 / (n : ℝ) ^ (1 / 5400 : ℝ) ∧
        HeckeShadow.Pole.usable n (HeckeShadow.Pole.length n) ∧
        ∀ H, HeckeShadow.Pole.usable n H → ∀ d ≤ 2 * H,
          9 / 4 ≤ HeckeShadow.Pole.bandMass HeckeShadow.Pole.flat
            (HeckeShadow.Jacobi.samples n a) (HeckeShadow.Pole.length n) d :=
  HeckeShadow.Pole.model_separation

end GoldbachCircleToolkitExamples.HeckePoleLongModel
