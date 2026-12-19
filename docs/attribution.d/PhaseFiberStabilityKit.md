# PhaseFiberStabilityKit

A single measurable-space problem can have many different finite rows. Each row uses one unit phase to read a family of complex values as real numbers. Group their products by antisymmetric integer labels. The fiber size bound K is per fixed first index and label, including zero. No disjointness of the individual tests is assumed.

`many_stable_positive` chooses the label set **before** the new phase is supplied. With energy cap E, projected square integral at least L, tolerance r and threshold t satisfying 0 ≤ r and rKE ≤ t < KE, the cardinality lower bound is (L − KE − 2|D|t)/(2(KE − t)). It is useful when its numerator is positive. Each selected correlation stays strictly positive whenever the two squared phases differ by at most 2r almost everywhere and the corresponding integrability assumptions hold. Arbitrary sample-dependent simultaneous sign changes are allowed.

The proof pairs opposite labels and uses the elementary complex product formula and degree bounds. The contribution is the uniform-in-phase selection statement and its explicit cost. In `lagOneDemo` the perturbation radius is nonzero.

The module and its example are independent Mathlib implementations by ZanyDReam, released under Apache-2.0. OpenAI Codex (GPT-6 family) assisted with the Lean code, examples, packaging and checks. No claim of mathematical priority or independent human review is made.
