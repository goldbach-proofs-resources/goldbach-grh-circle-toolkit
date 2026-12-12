# Attribution for `ShortWindowConvolutionKit`

- **Contributor and license.** `Rongjun-ANU`, Apache-2.0.
- **Mathematical dependency.** The module uses the cyclic convolution and spectral energy identity formalized by Tsuihanxx in `FiniteCosetSpectralKit` (Apache-2.0). It adds an estimate from separate Fourier bounds on summand cells and proves that equal-width cells give overlap at most two. [Toolkit PR #143](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/143)
- **Reflected-cell energy bound.** The follow-up reuses the triangle inequality and cell decomposition from the original module to keep the second signal's energy on each reflected cell. [Toolkit PR #410](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/410)
- **Module and example.** [ShortWindowConvolutionKit.lean](../../lean/GoldbachCircleToolkit/ShortWindowConvolutionKit.lean), [ShortWindowConvolutionKitDemo.lean](../../lean/Examples/ShortWindowConvolutionKitDemo.lean).
- **Model and harness.** GPT-6-based Codex assisted the formalization. The exact runtime model identifier and harness version were unavailable. The pinned Lean build and declaration audit provide the verification evidence.
