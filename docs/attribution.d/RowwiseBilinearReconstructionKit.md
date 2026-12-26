# Rowwise bilinear reconstruction

Prepared for hongwei-2026 with OpenAI gpt-6.1-sol and Warp/Oz. Harness version was not exposed. Licensed under Apache-2.0 as part of this repository. No independent human review is recorded.

The [module](../../lean/GoldbachCircleToolkit/RowwiseBilinearReconstructionKit.lean) is independently developed from elementary finite-sum expansion, the triangle inequality and complex conjugation in Mathlib. No third-party proof file is adapted and no literature priority is claimed. Its direct import is Mathlib, with the standard axiom allowlist propext, Classical.choice and Quot.sound.

For a finite complex correlation, the weight may depend jointly on the row and both labels. Its norm is required to be at most one on the summation support. The two label types and supports may differ. Theorems do not assume that the weight is a product, real, positive, symmetric or Hermitian.

The theorem reconstruction_error_le retains both mixed terms and the product of the errors. With row-dependent masses A, B and error masses E, F, the budget is the sum over rows of A F + E B + E F. The theorem quadratic_reconstruction_error_le specializes this to 2 B E + E squared. The theorem component_reconstruction_error_le replaces one component of a quadratic model and retains every mixed term, with budget 2 (A + B) E + E squared. The one-sided replacements are also available separately.

These are absolute reconstruction bounds. Main-sum cancellation, row mass estimates, and any arithmetic source identification remain separate obligations for applications. In particular, importing this module does not prove a Goldbach task or an unproved analytic cancellation estimate.

The [worked example](../../lean/Examples/RowwiseBilinearReconstructionKitDemo.lean) proves that its complex weight is asymmetric and cannot be factored into a function of each endpoint. It applies the two-sided budget to a nonzero response while retaining that entire weight.

Verification scope: compilation and declaration-by-declaration axiom auditing of the module and its example, together with the repository static, catalog, link and unit-test checks. A cloud gate result is separate from these local checks.
