# CyclicDftMaskKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/CyclicDftMaskKit.lean) collects
finite harmonic-analysis identities and energy bounds for the unnormalized
discrete Fourier transform (`ZMod.dft`) on `ZMod m`:

- `dft_conv`: convolution identity `dft (conv f g) k = dft f k * dft g k`.
- `parseval_pair` and `parseval`: unnormalized Plancherel pairing and Parseval
  energy identities with scale factor `m`.
- `dft_mask_witness`: constructs a frequency-masked function `f` whose DFT equals
  `c * dft g` on a chosen spectral subset `H` and vanishes outside `H`, matching
  the exact `ℓ²` energy and pairing with `g`.
- `exceptional_energy`: bounds `bad.card * δ^2 ≤ U^2 * ∑ y, ‖g y‖^2` whenever
  `‖dft f k‖ ≤ U` uniformly and `‖conv f g x‖ ≥ δ` on `bad`.

The [examples](../../lean/Examples/CyclicDftMaskKitDemo.lean) instantiate
`dft_mask_witness` and `exceptional_energy` on `ZMod 4`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
