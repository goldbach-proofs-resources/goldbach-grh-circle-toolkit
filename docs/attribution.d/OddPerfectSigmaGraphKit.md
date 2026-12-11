# Attribution for `OddPerfectSigmaGraphKit`

- **Contributor and license.** `nickname-debug`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module and example.** [OddPerfectSigmaGraphKit.lean](../../lean/GoldbachCircleToolkit/OddPerfectSigmaGraphKit.lean) and [OddPerfectSigmaGraphKitDemo.lean](../../lean/Examples/OddPerfectSigmaGraphKitDemo.lean).
- **Nature and sources.** Independent Lean formalization of the sigma-cut identity and the directed sigma graph for odd perfect numbers; the mathematics is Fathi v16 Definition 3.3, Theorem 3.4 (4)–(5) and Corollary 3.5, from Fathi's Zenodo preprints (records 21794507 / 21776157 / 21970592) and BVZ arXiv:1908.09420v3. Some lemma structure is adapted from the platform-side modules `Conjectures.OddPerfect.RedBWeightedCutIdentity`, `Conjectures.OddPerfect.RedBOddPerfectStructure` and `Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, `goldbach-proofs`), which are original Lean formalizations of the same mathematics. No third-party source is copied wholesale; no external axioms are used.
- **Model / harness.** Generated with model `deepseek-v4-pro` via DeepSeek Harness (this workspace).
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `verify.py` (standard axioms `[propext, Classical.choice, Quot.sound]` only) and the repository offline gates.
