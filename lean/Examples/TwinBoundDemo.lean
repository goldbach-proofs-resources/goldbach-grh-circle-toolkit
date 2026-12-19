/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.TwinBound`.
-/
import GoldbachCircleToolkit.TwinBound

/-!
# Examples for the twin prime counting bound

`twinOk` keeps 15 of the 105 residue classes, the pair `(11, 13)` passes it, and the
bound at `N = 100` reads `100 / 7 + 15`.
-/

open Finset

namespace GoldbachCircleToolkit.TwinBound

/-- Exactly `15` of the `105` residues survive `3`, `5` and `7`. -/
theorem twinAdmissibleClassesDemo : ((range 105).filter twinOk).card = 15 :=
  twinOk_adm_card

/-- The pair `(11, 13)` passes the small prime test. -/
theorem twinElevenDemo : twinOk 11 :=
  twinOk_of_prime (by norm_num) (by norm_num) (by norm_num)

/-- The counting bound at `N = 100`. -/
theorem twinBoundHundredDemo :
    (((Icc 10 100).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ) ≤
      (100 : ℝ) / 7 + 15 :=
  twin_prime_count_le 100

end GoldbachCircleToolkit.TwinBound
