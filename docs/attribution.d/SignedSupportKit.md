# Supports of signed sums in dissociated sets

Original formalization and example by @allezgavin with OpenAI Codex (gpt-6.3-astra), under Apache-2.0. The module builds on Mathlib's definition of additive dissociation and its lemma extracting disjoint subsets with equal sums. No external proof code is used.

A support forgets the signs in a signed sum. When adjoining a point to a dissociated set creates a minimally dependent set, the only possible support for the new point is the whole original set. For groups in which doubling is injective, the signed sums on a prescribed support have the same cardinality as its subset sums.

The seven integers in the [worked example](../../lean/Examples/SignedSupportKitDemo.lean) were found by searching for simultaneous signed relations with one coordinate omitted in each row. The example checks all the five- and six-element subsets by counting distinct subset sums in the kernel. Thus both omitted integers require the same support for every choice of five integers. This rules out assigning distinct supports even when the five integers and the coefficients can be chosen freely.
