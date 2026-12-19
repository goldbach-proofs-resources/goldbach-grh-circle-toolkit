# SharedTargetRoundingKit

For a finite family vᵢ and one direction d, assume S = ∑ |⟨d,vᵢ⟩|² > 0. Use w = ∑ conjugate(⟨d,vᵢ⟩) vᵢ / √S. Then |⟨d,w⟩|² = S, while ‖Lw‖² ≤ ∑ ‖Lvᵢ‖² holds for every complex-linear test L into a normed space. The witness is fixed before the tests. No simultaneous preservation of several targets is asserted.

The proof uses the classical rank-one construction, triangle inequality and Cauchy–Schwarz. The contribution is a reusable Lean interface quantified over target spaces and linear tests. `twoVectorsDemo` recovers a norm bound and all scalar tests from one witness.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
