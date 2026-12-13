# Attribution Shard: `PadicValSumMinKit`

- **Component paths.** `lean/GoldbachCircleToolkit/PadicValSumMinKit.lean` (module) and
  `lean/Examples/PadicValSumMinDemo.lean` (examples of use).
- **Nature and licence.** The module is an independently written pure-Mathlib Lean 4.36.0
  development, released under Apache-2.0. It depends on Mathlib only, with no extra dependency,
  no generated code and no imported project file.
- **Content.** The module relates the `p`-adic valuation of a finite rational sum to the
  valuations of its terms. When the minimum of the term valuations is attained at exactly one
  index, the valuation of the sum equals the value at that index; the statement is derived from
  the two-term ultrametric law by induction on the finite set, handling the vanishing of partial
  sums separately. A companion lower-bound lemma, an interval form over `Finset.Icc`, and two
  consequences for the numerator and the denominator at a nonnegative valuation are included.
  The module contains no Goldbach statement, no platform task proof and no third-party
  mathematical source.
- **Sources and duplicate check.** Only Mathlib lemmas are used, chiefly
  `padicValRat.add_eq_of_lt`, `padicValRat.min_le_padicValRat_add`, `padicValRat_def`,
  `padicValInt.eq_zero_iff`, `Rat.num_or_den_zero_padicVal` and `padicValInt_dvd_iff`. A keyword
  search of `lean/` for `padicValRat` returned no occurrence, so no existing module states this
  result. The closest existing modules are `PadicOrbitIndexKit`, `PadicThreeKit` and
  `CyclicValuationKit`, none of which treats the valuation of a finite sum. The nearest Mathlib
  result is `padicValRat.lt_sum_of_lt`: it gives only a strict lower bound, is indexed by
  `Finset ℕ`, and requires the global positivity of all terms; the equality over an arbitrary
  finite index type stated here is not a restatement of it.
- **Generation and review statement.** Generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: a statement-by-statement comparison with the Mathlib lemmas listed
  above, an independent re-run of the compile, and an axiom audit. The submitter
  (@Dr-HeartBeat) is responsible for the content.
