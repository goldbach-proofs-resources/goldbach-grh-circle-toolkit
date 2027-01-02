# ProductWordsKit

[Lean module](../../lean/GoldbachCircleToolkit/ProductWordsKit.lean) · [Worked examples](../../lean/Examples/ProductWordsKitDemo.lean)

## When to use it

Import `GoldbachCircleToolkit.ProductWordsKit` and open `GoldbachCircleToolkit.ProductWords`.

**Rearrangement-invariant products.** A term `Tm I B` is a product of positive variable
occurrences and constants; occurrences are counted syntactically by `Tm.count`, before any
substitution or cancellation. For a finite nonempty index type `I` and any `b : I → B` in
any group, `equalizeCount b` returns a term `t` and `d > 0` with

- `t.count i = d` for every `i`;
- every constant of `t` in `Subgroup.closure (Set.range b)`;
- `t.eval (b ∘ π) = t.eval b` for every permutation `π`.

`equalize` is the same statement for the functional class `Positive` (without the count and
subgroup clauses), and `regularAll` is the version for the regular action of a finite
permutation group.

**Rational free lifting.** Fix a finite type `E` and a nonempty family of maps
`p s : E → X s`. `Kmod p` is the lattice of integer vectors on `E` with zero sum on every
fibre of every `p s`. `Omod p` is the set of exponent vectors `ab w` of words
`w : FreeGroup E` that become trivial under every induced map to `FreeGroup (X s)`
(`Cancels p w`).

- `Omod_le_Kmod`: `Omod p ≤ Kmod p`.
- `multiple_of_balanced`: every `v ∈ Kmod p` has a positive multiple `d • v ∈ Omod p`.
- `finite_Kmod_quot_Omod`: `Kmod p ⧸ Omod p` is finite.
- `span_realO_eq_KR`: the real span of `Omod p` is the real kernel `KR p` of the margin map.
- `productWords_section1`: the four statements together.
- `liftBalanced`, `liftMatched`, `signedList`: the lifting with an explicit weight identity
  `weight f w = d * ∑ e, v e * f e` for all `f : E → ℤ`, for balanced vectors, matched
  pairs of lists and signed lists respectively.

The family `S` and the alphabets `X s` need not be finite. Only rational lifting is
proved; a multiple may be necessary and no integral lifting is claimed.

## Why it works

For the regular action of `Perm I`, induct on `|I|`: the point-stabilizer case gives a term
constant on each coset of a stabilizer, and a second induction on the number of unequal
pairs of values merges cosets by inserting constants (`sameAtPoint`, `merge`, `template`,
`regularStep`). Running `equalize` on the free generators of `FreeGroup I` and testing the
resulting term against the indicator weight of one letter, before and after a transposition,
forces all occurrence counts to agree. Mapping through `FreeGroup.lift b` places the
constants in the generated subgroup.

For lifting, write a balanced vector as a signed list of letters. Each projection matches
the positive and negative occurrences on every fibre, so applying `equalize` to tagged
letters produces a word that cancels in every projection with exponent vector `d • v`. Finite
index follows because the quotient is finitely generated and torsion
(`Module.finite_of_fg_torsion`). For the real span, choose a rational basis of the span of the
coordinates of a real kernel vector; each coordinate vector is a rational balanced vector,
and clearing denominators puts a multiple of it in `Omod p`.

## Examples

- `productWordsDemo`: for any `a b` in a group, a term using each variable equally often,
  with constants in `Subgroup.closure {a, b}`, takes the same value on `(a, b)` and `(b, a)`.
- `checkerboardDemo`: on the 2 × 2 grid with row and column maps, a positive multiple of the
  checkerboard sign pattern is the exponent vector of a word that cancels in both projections.

## Scope and related work

The free-lifting conclusion also appears as Theorem 2.1 of Simone Costa, *A proof of
Hązła's conjecture on same-set hitting* (the text labelled v4), by a different route through
balanced partitions and the derived series. This module follows the exact-product route of
the source note. No priority claim is made. The analytic hitting application that motivates
the source note (density Hales–Jewett and hypergraph removal) is not formalized here.

## Attribution

The mathematical argument is from JasperHuwww,
[*Exact products on permutation orbits and rational free lifting*, §§1–4](https://github.com/JasperHuwww/Jasper-Math-Notes/blob/edeb2cfa1e1eb6685e4039da9035d9326a20aa8940ce8e6fa4f846635bfe44fc/L-erdos-p1157/ramsey/product-words.md)
in [Jasper-Math-Notes](https://github.com/JasperHuwww/Jasper-Math-Notes) (Apache-2.0). The
source credits Pálvölgyi, Lemma 3.1 and Theorem 3.2 (arXiv 2611.00890), as the inspiration
for splitting a multiplicity and the point-stabilizer step; the cited result concerns
colourings, and the free-group conclusion is not attributed to it.

JasperHuwww, Apache-2.0. Original formalization. The base (`equalize`, `liftMatched`,
`liftBalanced`, `signedList` and their helpers) is the contributor's own
[ProductWords.lean](https://github.com/JasperHuwww/Jasper-Math-Notes/blob/edeb2cfa1e1eb6685e4039da9035d9326a20aa8940ce8e6fa4f846635bfe44fc/L-erdos-p1157/ramsey/ProductWords.lean),
developed with OpenAI Codex (version not recorded), with namespaces renamed and
`#print axioms` lines removed. The completion to the full §1 statement (`ab`, `Kmod`, `Omod`,
`finite_Kmod_quot_Omod`, `span_realO_eq_KR`, `productWords_section1`, `Tm`,
`equalizeCount`) and the examples were developed with Claude Opus 5.5 (claude-opus-5-5,
Claude Code desktop). No third-party proof code was copied or adapted. The module and
examples add no axioms; every declaration was checked against the standard allowance of
`propext`, `Classical.choice` and `Quot.sound`. No independent human review of the proofs
is claimed.
