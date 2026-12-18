# TwoProbeSelectionKit

For finite 0 ≤ f ≤ w and tests in [0,1], let x and y be the masses surviving an ordered pair of tests under f and w. `two_probe_selection` counts pairs outside a prescribed forbidden set that meet both x ≥ tF and x ≥ θy, where F is the positive total f-mass. The paired tests act on the same input. Repetitions are included in the moment calculation and can then be forbidden.

The basic second moment and Cauchy inequalities are classical. The contribution is to charge the signed surplus x − θy only once, retaining the factor 1 − θ in the count with arbitrary thresholds. `quarter_selection` specializes the thresholds. `distinctTestsDemo` excludes the diagonal. The moment inequalities are inputs, and a vacuous counting bound does not force a witness.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
