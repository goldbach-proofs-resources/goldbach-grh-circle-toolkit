# BinaryWeightSplitKit

Contributed by @hoot22 under [Apache-2.0](../../LICENSE). [Source](../../lean/GoldbachCircleToolkit/BinaryWeightSplitKit.lean) and [worked examples](../../lean/Examples/BinaryWeightSplitKitDemo.lean). Generated with OpenAI Codex (model version not exposed; Codex CLI 0.179.0-alpha.5.1). Pure Mathlib, standard axioms only.

## Sources and scope

The binary complement argument is adapted from the public proof by @uctpexx-hs in CGandGameEngineLearner/goldbach-proofs, commit `9ec60d43eecb44be94f01e8fe946545ecfcaaf44` (Apache-2.0). The related valuation formula by @EpicLolia is in `4653baf76d48bbce6a1b901bcc15069a99d61061` in the same repository. Neither source has a separate file notice. This module gives the divisibility interface below, not a new claim of priority for the identity. The prescribed partitions and common-period application were developed here.

## API

- `w n` is the base-two digit sum. `Split n i j` asks for an ordered sum with those input weights. `splitZero` distributes the occupied positions; `splitOne` forces a single carry and needs positive weights and `n+1` not a power of two. In particular the input with all bits set is excluded.
- For positive summands `x+y=2^(B+d)`, `trailingIff` is the divisibility-threshold form of the classical binary complement identity `w(x)+w(y)+v₂(x)=B+d+1`. It uses no valuation API. The underlying identity is not new; compare the verified Goldbach community module `Conjectures.Goldbach.ExploreDyadic2kTwosComplementCarryConservation` and the odd-input specialization `Conjectures.Goldbach.AnfoDigitalDyadicPopcountCarryObstruction`. The argument here uses elementary digit recursion, not those modules as imports.
- `commonPeriod` uses a finite pigeonhole argument and coprime cancellation. `affineComposite` uses a positive even slope `c` and a positive exponent gap divisible by each positive integer strictly below `c*2^B`. In the low-weight range `x=2^d*u`, the smaller number `c*u+1` divides `c*x+1`. The result concerns the specified range only.

The toolkit SWAR routines count bits in packed lanes, a different operation from constructing an ordered pair with prescribed weights. The two imports are pure Mathlib; no numerical certificates, task hypotheses, or external proof modules are required.
