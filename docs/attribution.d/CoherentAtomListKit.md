# CoherentAtomListKit

Choose one list of labels before testing any of a family of complex arrays against a common input.

[Lean module](../../lean/GoldbachCircleToolkit/CoherentAtomListKit.lean) · [Worked example](../../lean/Examples/CoherentAtomListKitDemo.lean)

Take a common complex input of squared norm at most one. Each of finitely
many labels may carry an infinite set of atoms in the unit ball. Assume
absolute Gram entries between distinct labels are at most η ≥ 0.
`UniformList.exists_list` finds the labels with a response strictly
above t ≥ 0. Their count times (t²−η) is at most one, giving a useful
cardinality bound when t² > η. No within-label coherence or attained
supremum is needed. The example takes η = 1/16 and t = 1/2 and obtains
a list of at most five labels.

`Families.joint_list` chooses this list before quantifying over row
tests. On the complement, the squared row-sum budget is at most
2t²A + 2DB for the near-part budget A, remainder budget B and row
response budget D specified in the theorem. With one representative
per label, `ExcessList.sum_excess_le` bounds the sum of the positive
parts of squared responses minus η by one. `Families.joint_incidence`
uses a maximum weighted label incidence to bound a second moment and
a squared signed mean.

`GreedyFit.approx` constructs a finite approximation in a real or
complex inner product space at a positive correlation threshold.
`PacketSplit.energy_error` measures the cost of separating labels.
`SignChoice.exists_subset` uses one subset for all coordinates and
retains at least a quarter of the sum of individual squared norms
in aggregate. There is no separate guarantee for each coordinate.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
No mathematical priority is claimed. No third-party proof code was
copied or adapted. This module imports CyclicSupportEnergyKit and
HermitianFormKit, applying `HermitianForm.finite_finset_duality` to the
weighted Gram estimate. It uses only the standard kernel axiom allowance.
No independent human verification is claimed.
