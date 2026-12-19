# Attribution for `GammaVerticalModulusKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module, example and catalog.** [GammaVerticalModulusKit.lean](../../lean/GoldbachCircleToolkit/GammaVerticalModulusKit.lean), the worked example [GammaVerticalModulusKitDemo.lean](../../lean/Examples/GammaVerticalModulusKitDemo.lean), and the catalog shard [GammaVerticalModulusKit.json](../catalog.d/GammaVerticalModulusKit.json).
- **Nature and sources (adapted).** Adapted from the Mellin–Barnes second-segment development `MB2.lean` (namespace `MB2`, Apache-2.0, same license as this repository), which proved the Gamma vertical-line modulus identities and the hyperbolic estimates for the Balkanova–Frolenkov Lemma 3.2 absolute-value bound. Changes from the source: moved into namespace `GoldbachCircleToolkit.GammaVerticalModulus`, replaced the subset of Mathlib imports by `import Mathlib`, translated the docstrings, added the pure phase lemmas `phi_nonpos` and `phi_eq_pos`/`phi_eq_mid`/`phi_eq_left`/`phi_eq_far_left`, and dropped the definitions and results that depend on the Mellin–Barnes integrand and majorant (`mbIntegrand`, `mbMajorant`, `AbsoluteMBBound`, `MajorantBound`, `norm_mbIntegrand_le_majorant`, `absoluteMBBound_of_majorant`), leaving a pure Mathlib module. Proof bodies are unchanged. The module imports only `Mathlib`.
- **New in this contribution.** The standalone packaging as a pure Mathlib kit, the namespace, the docstrings, and the worked example covering the imaginary-axis and shifted axial moduli, the two half-line moduli, the two square-root estimates, and the phase.
- **Verification.** Module and demo compile with `lake env lean` exit code 0 and zero compiler warnings; the module has no `sorry`, `admit`, `axiom`, `unsafe` or `native_decide`, and every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Model and harness

```
生成模型: (见 PR 提交记录)
Harness: DeepSeek Harness
```
