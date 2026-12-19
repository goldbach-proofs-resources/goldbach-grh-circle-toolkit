# Attribution for `OddPerfectUnitEdgeKit`

- **Contributor and license.** `nickname-debug`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module and example.** [OddPerfectUnitEdgeKit.lean](../../lean/GoldbachCircleToolkit/OddPerfectUnitEdgeKit.lean) and [OddPerfectUnitEdgeKitDemo.lean](../../lean/Examples/OddPerfectUnitEdgeKitDemo.lean).
- **Nature and sources.** Independent Lean formalization of the `d = 3` cyclotomic output and unit-edge chain termination for odd perfect numbers; the mathematics is the `d = 3` case of Fathi v16 Proposition 5.15 (a weak, non-exclusive trichotomy), from Fathi's Zenodo preprints (records 21794507 / 21776157 / 21970592) and BVZ arXiv:1908.09420v3. Some lemma structure is adapted from the platform-side module `Conjectures.OddPerfect.RedBUnitEdgeChain` (Apache-2.0, `goldbach-proofs`), which is an original Lean formalization of the same result. No third-party source is copied wholesale; no external axioms are used.
- **Model / harness.** Generated with model `deepseek-v4-pro` via DeepSeek Harness (this workspace).
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `verify.py` (standard axioms `[propext, Classical.choice, Quot.sound]` only) and the repository offline gates.
