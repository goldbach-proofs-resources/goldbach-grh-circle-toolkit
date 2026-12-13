# Attribution Shard: `PrimitiveRootsSumKit`

- **Component paths**: `lean/GoldbachCircleToolkit/PrimitiveRootsSumKit.lean` and
  `lean/Examples/PrimitiveRootsSumKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving the
  sum of the primitive `n`-th roots of unity, released under Apache-2.0.
- **Content**: for every `n`, `∑ z ∈ primitiveRoots n ℂ, z = (μ n : ℂ)`, proved first in the
  general form `∑ z ∈ primitiveRoots n R, z = (μ n : R)` for any integral domain `R` containing
  a primitive `n`-th root of unity, and then specialised to `ℂ` via
  `Complex.isPrimitiveRoot_exp`. The proof stratifies the `n`-th roots of unity by exact order,
  applies Möbius inversion to `∑ d ∈ n.divisors, ∑ z ∈ primitiveRoots d R, z`, and uses the
  geometric-sum vanishing of a primitive root to keep only the term `d = n`. The module
  deliberately does not restate the cardinality identity for `primitiveRoots`: that is already
  `Complex.card_primitiveRoots` in Mathlib, and a renamed copy would add nothing. The module
  contains no Goldbach statement, no platform task proof and no third-party mathematical
  source.
- **Sources and duplicate check**: the only inputs are Mathlib lemmas
  (`IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots`, `IsPrimitiveRoot.geom_sum_eq_zero`,
  `IsPrimitiveRoot.disjoint`, `IsPrimitiveRoot.pow_of_dvd`, `IsPrimitiveRoot.pow_inj`,
  `IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `Polynomial.mem_nthRootsFinset`,
  `Complex.isPrimitiveRoot_exp`, `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`,
  `Nat.sum_divisorsAntidiagonal`, `Finset.sum_biUnion`, `Finset.sum_eq_single`). No third-party
  source was copied. Mathlib already has the **cardinality** statement for this finset,
  `Complex.card_primitiveRoots` (`Mathlib/RingTheory/RootsOfUnity/Complex.lean:132`):
  `#(primitiveRoots k ℂ) = φ k`. That counts the elements of the finset; it is not a sum over
  them and does not imply the Möbius identity proved here. What Mathlib does **not** have is any
  lemma about the **sum** over the whole finset `primitiveRoots n R` (only the single-root
  geometric sum `IsPrimitiveRoot.geom_sum_eq_zero`), and a keyword search of `lean/` for
  `primitiveRoots` found no existing module proving such a sum statement, so the closest modules
  are the three in Mathlib that mention `primitiveRoots` (`KummerExtension`, `MahlerMeasure`,
  `Frobenius`). The upstream research bench hand-proved this identity in 42 files under four
  naming variants; that material was used only as a statement cross-check, not as a source of
  code.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement comparison against the intended identity,
  an independent re-run of the compile, and an axiom audit. The submitter
  (@Dr-HeartBeat) is responsible for the content.
