# CenteredSignCoupling

Original finite signed-weight identities, classwise assembly and three-point example by ZanyDReam with OpenAI Codex assistance, Apache-2.0. The original implementation uses Mathlib’s `posPart_sub_negPart`, `Finset.sum_comm` and `Finset.sum_fiberwise_of_maps_to`.

## Vector tests and transport costs

This extends the real tests introduced in [PR #288](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/288). The difference identities use scalar multiplication in a real module. For normed targets, `norm_sum_signed_smul_le_transport_of_le` needs a distance bound only where transported mass is positive. The balanced-class corollary assembles the costs without cross-class transport.

The same coupling can be reused for a family of complex tests, as in `centeredSignComplexFamilyDemo`. These are standard coupling and triangle inequalities. This extension supplies the vector and support-sensitive interfaces and does not optimize over couplings.

The extension and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
