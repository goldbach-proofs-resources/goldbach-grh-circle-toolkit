# Attribution for `OddPerfectQuasichainKit`

- **Contributor and license.** `nickname-debug`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module and example.** [OddPerfectQuasichainKit.lean](../../lean/GoldbachCircleToolkit/OddPerfectQuasichainKit.lean) and [OddPerfectQuasichainKitDemo.lean](../../lean/Examples/OddPerfectQuasichainKitDemo.lean).
- **Nature and sources.** Independent Lean formalization of the quasichain classification for odd perfect numbers; the mathematics is from BVZ arXiv:1908.09420v3. Some lemma structure is adapted from the platform-side module `Conjectures.OddPerfect.RedBQuasichain` (Apache-2.0, `goldbach-proofs`), which is an original Lean formalization of the same quasichain classification. No third-party source is copied wholesale; no external axioms are used.
- **Model / harness.** Generated with model `deepseek-v4-pro` via DeepSeek Harness (this workspace).
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `verify.py` (standard axioms `[propext, Classical.choice, Quot.sound]` only) and the repository offline gates.
