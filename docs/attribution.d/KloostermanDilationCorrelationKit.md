# Attribution for `KloostermanDilationCorrelationKit`

- **Contributor and license.** `wuyichao71`, Apache-2.0.
- **Module and example.** [KloostermanDilationCorrelationKit.lean](../../lean/GoldbachCircleToolkit/KloostermanDilationCorrelationKit.lean) and [KloostermanDilationCorrelationKitDemo.lean](../../lean/Examples/KloostermanDilationCorrelationKitDemo.lean).
- **Sources.** The identity is classical: open both Kloosterman sums and use orthogonality of additive characters in `m`. The proof follows the pattern of `kloostermanSum_sq_sum_eq` in [KloostermanDispersionKit](../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean), whose definitions it reuses. The statement is the `h = 0` correlation used in the contributor's work on the bilinear Kloosterman task (problem-repository discussion #8992).
- **Model and harness.** Claude (Claude Code) assisted the formalization. The pinned Lean compiler and declaration axiom audit provide the verification evidence.
