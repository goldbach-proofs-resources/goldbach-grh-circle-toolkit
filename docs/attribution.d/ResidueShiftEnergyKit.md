# ResidueShiftEnergyKit

[Module](../../lean/GoldbachCircleToolkit/ResidueShiftEnergyKit.lean) · [Worked examples](../../lean/Examples/ResidueShiftEnergyKitDemo.lean) · [Catalog](../catalog.d/ResidueShiftEnergyKit.json)

## When to use it

Suppose a test on a finite window multiplies a weighted sum of translates by a periodic factor. After translating by $s_i$, the multiplier at output $x$ is $J(\pi x-\pi s_i)$. Dropping the shift from this argument need not preserve the pairing.

Use `pairing_eq_sum_fiber` to retain that argument exactly. For the zero extension $D_W$ of the input on $W$, `energy_eq_sum_sq` proves

$$
\sum_{i,j\, :\, \pi s_i=\pi s_j} a_i a_j
  \sum_{p\in W} D(p)D_W(p+s_i-s_j)
=
\sum_{x\in W+S}\sum_{r\in\pi S}
  \left(\sum_{i\, :\, \pi s_i=r}a_i D_W(x-s_i)\right)^2 .
$$

Here $S$ is the set of offsets. The sums over indices retain multiplicity. The outer point and class sets do not. Use `pairing_sq_le` for the exact test cost or `pairing_sq_le_of_bounded` when only uniform bounds are available. The latter charges $|W+S|\,|\pi S|\,B^2$ if $|J|\le1$ and $|f|\le B$ on the output set. No normalization by the window length is built in.

The argument grew out of an independent short binary shift calculation over integers. This version replaces the interval and modulus by arbitrary finite windows and additive homomorphisms of abelian groups. The examples include congruent offsets, separated offsets, exact cancellation and a two-point boundary term.

## Provenance and verification

PrussianBlueCN contributes this module and its examples under Apache-2.0. The sole direct library dependency is Mathlib. They introduce no extra axioms or conjectural inputs. No code from another contributor’s proof was copied.

GPT-6 with Codex CLI 0.180.0-alpha.5.1 prepared this generalization, its examples and the catalog entry. Verification was mechanical with Lean 4.36.0. No independent line-by-line human proof review is claimed.
