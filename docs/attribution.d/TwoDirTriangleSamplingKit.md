# Attribution for `TwoDirTriangleSamplingKit`

- **Contributor and license.** `dhw1225`, Apache-2.0.
- **Module and example.** [TwoDirTriangleSamplingKit.lean](../../lean/GoldbachCircleToolkit/TwoDirTriangleSamplingKit.lean) and [TwoDirTriangleSamplingKitDemo.lean](../../lean/Examples/TwoDirTriangleSamplingKitDemo.lean).
- **Model and harness.** Formalized with Antigravity (Google DeepMind) and verified against pinned Lean `4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `#print axioms`, `leanchecker -v`, and the repository deterministic gates.
- **Sources.** Independent pure-Mathlib formalization of the two-direction, two-scale discrete triangle sampling gain (`two_dir_two_scale_gain`), generalizing three-direction triangle sampling to settings where only two coordinate slice directions are available by introducing a corner-biased second stage on lower-half slices. No third-party Lean source is adapted.

## Non-duplication

- **Mathlib:** contains no discrete triangle two-direction two-scale slice-variance coupling lemma.
- **This repository:** no existing kit provides two-direction discrete triangle extraction gain bounds.
