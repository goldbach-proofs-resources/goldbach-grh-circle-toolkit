# Attribution: `parity_wall_forge` CLI and Unit Tests

- **Scope**: Pure Python 3.10+ standard-library diagnostic CLI [`scripts/parity_wall_forge.py`](../../scripts/parity_wall_forge.py) and its regression test suite [`tests/test_parity_wall_forge.py`](../../tests/test_parity_wall_forge.py), contributed under Apache-2.0.
- **Tier-3 Diagnostic Boundary**: These scripts provide reproducible offline algebraic, spectral, and statistical sanity checks for non-2nd-order parity-wall observables. They do not claim proofs of Montgomery's Pair Correlation Conjecture (PCC), the Riemann Hypothesis (RH), or the binary Goldbach conjecture.
- **Mathematical Provenance**:
  - Exact GUE 2-point and 3-point sine-kernel determinantal cluster formulas follow standard random-matrix theory and Rudnick–Sarnak subcritical correlation theory; the discrete half-integer 0-1 occupancy convolution sum rule follows directly from $\eta_k^2 = \eta_k$ on $\frac12\mathbb{Z}$.
  - Shifted bilinear prime-triple predictions use the classical Hardy–Littlewood twin-prime singular series with exact local double-coprime calibration at $q \in \{p_1, p_3\}$.
  - $\mathrm{SL}_3$ cubic determinant checks use classical Ramanujan $\tau(p)$ coefficients of $\Delta(q) = q \prod_{n \ge 1}(1 - q^n)^{24}$ and the $\mathrm{Sym}^2 \Delta$ Satake parameters $(\alpha^2, 1, \beta^2)$.
  - Spectral entropy benchmarks implement classical Kolmogorov–Szegő Toeplitz prediction variance via exact Cholesky factorization on dissociated Riesz products and periodic atomic combs.
  - Prime-dilation consistency and logarithmic-averaging diagnostics follow Tao's logarithmically averaged Chowla / prime-dilation framework, paired with explicit M2 sign-flip invariance checks and dyadic rough-integer stratified permutation controls.
- **Implementation**: Independently implemented in zero-dependency Python stdlib for `goldbach-proofs-resources/goldbach-grh-circle-toolkit` with AI engineering assistance (Antigravity / Gemini); automated unit tests and static CI checks are distinct from human mathematical peer review.
