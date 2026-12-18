# SubsetMomentKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Counting fixed-size samples

Take a set B of b vertices and sample s ≤ b of them without
replacement. For a finite set of labels E, each label i has a support
f i contained in B of size at most d. The supports can overlap,
coincide, or be empty. Write H(A) for the number of labels supported
in a sample A.

Suppose p ≥ 0 and s ≤ p b. Given an integer k ≥ 0, suppose that
for each W ⊆ B with |W| ≤ d k we have

```text
sum over i in E of p ^ |f i ∖ W| ≤ C.
```

Then the sum of H(A)^k over all s-element subsets of B is at most
choose(b, s) C^k. The corresponding threshold bound multiplies the
number of samples with H(A) > Y by Y^k, for Y ≥ 0.

The proof first bounds the number of extensions of W that contain
another specified vertex. A binomial coefficient recurrence gives
a factor at most p for every fresh vertex. Expand one factor of H
at a time and enlarge W by the support of the chosen label. The
conditional version also allows an initial prescribed set of vertices.

## Simultaneous windows

For any window S ⊆ B, every subset of B of size |S| is the image of
S under equally many permutations of B. If the sum of the forbidden
fractions for finitely many prescribed windows is below one,
a single permutation avoids them all. The windows may overlap and
have different sizes. The forbidden families may differ as well.

The [examples](../../lean/Examples/SubsetMomentKitDemo.lean) bound
the second moment of an intersection size and use both results to
keep support counts below a common threshold in all windows.

## Provenance and checks

The arguments use elementary finite counting, moment expansion
and the union bound. No external proof code was adapted. The module
uses only Mathlib. Generated with OpenAI GPT-6 in Codex 0.177.4.
The contributor authorized submission. Compilation and axiom checks
are automated on Lean 4.36.0. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. No manual proof review is claimed.
