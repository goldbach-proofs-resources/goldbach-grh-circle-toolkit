# Attribution for `CentralPairFermatWindowKit`

- **Contributor and license.** `Xsingh-Luo`, Apache-2.0.
- **Module and example.** [CentralPairFermatWindowKit.lean](../../lean/GoldbachCircleToolkit/CentralPairFermatWindowKit.lean) and [CentralPairFermatWindowKitDemo.lean](../../lean/Examples/CentralPairFermatWindowKitDemo.lean).
- **Sources.** Independent formalization. The counting observation is elementary: when a residue window `[A, 2A)` and a prime modulus `m` satisfy `2A ≤ N/3 ≤ m`, Fermat's little theorem gives `a^(m-1) % m = 1` for every `a` in the window, so each admissible prime complement contributes the full window length. The module only records that lower bound together with the squaring step; it asserts no upper bound for prime pairs, and the complementary count is not claimed anywhere. No third-party code was copied or adapted.
- **Model and harness.** A DeepSeek-based coding agent in the DeepSeek Harness assisted writing the module and the example; the user reviewed the statements. The pinned Lean compiler and the declaration-level axiom audit provide the verification evidence.
