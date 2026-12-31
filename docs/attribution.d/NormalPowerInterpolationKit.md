# Normal power interpolation

Original Lean formalization by @allezgavin with OpenAI Codex, Apache-2.0.

The mathematics is the classical Cauchy–Schwarz log-convexity argument for powers of a normal operator. The scalar proof constructs a geometric sequence supporting an interior term from below. It uses the ratio at that term, propagating the inequalities in opposite directions on the two subintervals. A zero at the chosen term is handled separately. All statements allow zero endpoints.

The operator proof uses Mathlib's characterization of normality by equality of the norms of an operator and its adjoint on every vector, from `Mathlib.Analysis.InnerProductSpace.Adjoint` by Frédéric Dupuis and Heather Macbeth. Both demos use the same two estimates, one on a single orbit and one on a finite family.

This contribution depends only on Mathlib. It contains no copied third-party Lean code.
