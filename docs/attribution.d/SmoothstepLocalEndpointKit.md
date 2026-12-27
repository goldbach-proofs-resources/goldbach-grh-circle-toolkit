# SmoothstepLocalEndpointKit

Contributor `@BJ6123EVCA`. Released under Apache-2.0.

This module is an independently written pure-Mathlib toolkit for an explicit
smoothstep cutoff and local endpoint estimates. It imports only `Mathlib`.
The cutoff part is generic; the local endpoint estimates are specialised to
the explicit majorants of the Goldbach project's R2 concentrated local-endpoint
argument (task `L-goldbach-alpoge-route-ratios-sqrt-finite-zero-correlation-bound`).

Main contents:

- `hderiv`, `clamp01`, `chiDeriv`, `chi`: an explicit Hermite/smoothstep cutoff
  supported on `[0.99, 1.26]`, with `|chiDeriv u| ≤ 75`, endpoint values
  `chi(99/100) = chi(126/100) = 0`, `chi(101/100) = 1`, flat plateau on
  `[101/100, 124/100]`, and `∫_{99/100}^{101/100} chiDeriv = 1`,
  `∫_{124/100}^{126/100} chiDeriv = -1`;
- `hstep`, `hstep_hasDerivAt`: the Hermite smoothstep `3t² - 2t³`;
- `phi`, `q` and `first_segment`/`second_segment`: auxiliary weight comparison
  inequalities for the explicit concentrated weight;
- `wI_deriv_bound`: a conditional derivative bound for `w * chi` under the
  stated weight/derivative hypotheses;
- `boundary_ideal_const`: integration by parts for a weight `w` with derivative
  `v`, assuming `|w u| ≤ 4u²e^{20(1-u)}` and
  `|v u| ≤ C e^{84(1-u)}(64u⁶³ + 88u⁶⁴)` for `u > 0`;
- `integrated_error_general`: an integrated-error bound for the explicit main
  term `π/24·(Nu)³` and error shape
  `(4/5)K N^{5/2}(1+u)²u^{5/2} + (9/8)K²N²(1+u)⁴u²` with moment bounds `M1, M2`.

**Specialisation.** The cutoff `hderiv`/`clamp01`/`chiDeriv`/`chi` and the
smoothstep identities are generic and reusable. The lemmas from `phi` onward
are specialised to the explicit weight majorants, main term and error shape
above; those constants are not parameterized in this version. They originate
from the R2 concentrated local-endpoint analysis of the Goldbach task (task
page: https://www.goldbach.tech/?lemma=L-goldbach-alpoge-route-ratios-sqrt-finite-zero-correlation-bound;
progress discussion: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14646).
No third-party source file was copied; the proofs are written here in Lean.

Related existing resources (not copied):

- `SmoothCompactMellinKit`: explicit `C^3` compactly supported flat bump
  functions and Mellin decay;
- `AdaptiveCutoffAndOverlapKit` / `DIDyadicCutoffKit`: other cutoff families and
  adaptive cutoff stability tools;
- `AnalyticEstimatesKit`: general analytic estimate infrastructure.

AI assistance used DeepSeek Harness (DeepSeek model). The kit and demo were
compiled against Lean `v4.36.0` with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero warnings. No human
line-by-line review has been recorded.
