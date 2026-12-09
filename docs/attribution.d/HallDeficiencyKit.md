# HallDeficiencyKit

Contributor `lmhy006`. Released under Apache-2.0.

This is a formalization of the classical deficiency form of Hall's marriage theorem. It uses Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective` with a disjoint sum of the original labels and a finite set of extra labels. A system of representatives is defined on the selected subtype, so even an empty label type is allowed. The example computes the maximum deficit for three indices and two labels.

The related `FiniteIntervalMatchingKit` treats disjoint hits and separated intervals. Here the lists are arbitrary finite sets and the conclusion gives the exact number of unavoidable omissions.

AI assistance used OpenAI GPT-6 in Codex Desktop 26.1123.13983.0. No human line-by-line review has been recorded.
