# BinaryLayerFourierKit

Contributed by @hoot22 under [Apache-2.0](../../LICENSE), with OpenAI Codex (model version not exposed; Codex CLI 0.179.0-alpha.5.1). [Module](../../lean/GoldbachCircleToolkit/BinaryLayerFourierKit.lean) · [Examples](../../lean/Examples/BinaryLayerFourierKitDemo.lean).

## Scope and assumptions

`layer n r` consists of the integers below `2^n` with exactly `r` ones. Leading zeroes are allowed. `discrepancy` compares `m` times the count in a single affine residue class to `n.choose r`. The multiplier must be coprime to the odd modulus `m`. For `m ≤ 2^k` and `b(2k+1) ≤ n` the absolute error is at most `(m−1) 2^n (7/8)^b`. The estimate can be trivial for thin layers. No claim of relative error or positivity is made.

`fourBranches` bounds the sum over four rotations of the two-bit generating product by `4(37/20)` for every unit weight marker. `gridLayer` retains the resulting bound after extracting a single weight. `orientedGrid` supplies a root with the required orientation, including for the singleton grid. `interpolate` works for arbitrary complex coefficients. `sample` needs a kernel row-sum bound; it does not assume that an arbitrary sample set is separated. The extra-bit example proves that bound exactly for its grid using `gridKernel_eq`.

## Dependencies and prior work

* Reuses [BinaryWeightSplitKit](../../lean/GoldbachCircleToolkit/BinaryWeightSplitKit.lean) by @hoot22 for `w`, `wDouble`, `wOdd`, `complement` (see its [attribution](BinaryWeightSplitKit.md) for the upstream recursion), and [GridAliasBudgetKit](../../lean/GoldbachCircleToolkit/GridAliasBudgetKit.lean) by @ZanyDReam for `root_average`. Both are imported, not copied.
* [BinaryLayerResidueKit](../../lean/GoldbachCircleToolkit/BinaryLayerResidueKit.lean) constructs individual witnesses. [FejerSamplingKit](../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) and [FareyKernelPackingKit](../../lean/GoldbachCircleToolkit/FareyKernelPackingKit.lean) address different kernel and packing estimates. The present result transfers a digital product L1 estimate to an exact layer.
* Related external Lean results include `BW.first_bound` in `Conjectures.Goldbach.BwBinaryMod3Equidist` (normalised signed subset sums, existential constants) and `DigitalSparseWeightSlices` (layer cardinality). Neither is imported or copied. The size formula is auxiliary, not a novelty claim.
* Classical context: É. Fouvry and C. Mauduit, *Méthodes de crible et fonctions sommes des chiffres*, Acta Arith. 77 (1996), 339–351, DOI 10.4064/aa-77-4-339-351. The contribution here is a finite Lean implementation, not a priority claim for the mathematical method.
