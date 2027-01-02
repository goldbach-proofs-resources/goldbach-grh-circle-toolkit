# FiniteVarianceTensorizationKit

- Author: Sesame7. License: Apache-2.0.
- Original Lean formalization of the elementary two-block variance identity, with no third-party source adaptation. Generated with GPT-6.3 Astra using OpenCode 2.5.1; no human proof review claimed.
- `variance_split` identifies the slack in `tensorization` with the mean square of the table after subtracting row and column means and restoring the grand mean. `sharp_iff` characterizes equality only on positive-weight cells. `pureInteractionDemo` illustrates the other extreme.
- The input weights must be normalized separately and the joint weights are their product. No general dependent joint law is assumed. Pure Mathlib, no external axioms.
