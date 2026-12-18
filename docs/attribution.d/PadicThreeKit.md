# Attribution for `PadicThreeKit`

- **Contributor and license.** `nickname-debug`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module and example.** [PadicThreeKit.lean](../../lean/GoldbachCircleToolkit/PadicThreeKit.lean) and [PadicThreeDemo.lean](../../lean/Examples/PadicThreeDemo.lean).
- **Nature and sources.** Independent Lean formalization of the 3-adic valuation formula for `σ(q^e)`; the mathematics is Fathi Lemma 3.1, from Fathi's Zenodo preprints (records 21794507 / 21776157 / 21970592) and BVZ arXiv:1908.09420v3. Some lemma structure is adapted from the platform-side modules `Conjectures.OddPerfect.RedBPadicThree` and `Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, `goldbach-proofs`), which are original Lean formalizations of the same valuation formula. No third-party source is copied wholesale; no external axioms are used.
- **Model / harness.** Generated with model `deepseek-v4-pro` via DeepSeek Harness (this workspace).
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `verify.py` (standard axioms `[propext, Classical.choice, Quot.sound]` only) and the repository offline gates.
