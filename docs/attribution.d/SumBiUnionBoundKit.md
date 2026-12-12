# Attribution Shard: `SumBiUnionBoundKit`

- **Component paths**: `lean/GoldbachCircleToolkit/SumBiUnionBoundKit.lean` and
  `lean/Examples/SumBiUnionBoundKitDemo.lean`, together with a declaration-by-declaration axiom
  audit performed locally on that build (standard axioms `[propext, Classical.choice,
  Quot.sound]` only). The audit script is a local artifact and is deliberately not part of this
  shard.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module, released under
  Apache-2.0, with Mathlib as its only dependency. Independently authored by @Dr-HeartBeat.
- **Content**: one-line summary: the sum over a `Finset.biUnion` is bounded by the sum of the
  per-block sums, for values in any ordered additive commutative monoid. Concretely, for
  `[DecidableEq β]`, `(s : Finset α)`, `(t : α → Finset β)`, an ordered additive commutative
  monoid `N` and `f : β → N` with `∀ b, 0 ≤ f b`, the module proves
  `∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b`; overlapping elements are counted once on the
  left and once per containing block on the right. It also proves the two-set bound
  `∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x` and, for `g : β → ℕ`, the natural-number
  corollary `∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b`, which needs no nonnegativity
  hypothesis. The codomain `N` is arbitrary, so the same theorem covers `ℕ`, `ℤ`, `ℚ`, `ℝ`,
  `ℝ≥0` and `ℝ≥0∞`. The proof is a `Finset.induction` on `s`; the insert step rewrites
  `(insert a s).biUnion t` to `t a ∪ s.biUnion t` and applies the two-set bound together with the
  induction hypothesis. The module contains no Goldbach statement, no platform task proof and no
  third-party mathematical source.
- **Sources and duplicate check**: the only inputs are Mathlib lemmas.
  `Finset.sum_sdiff` (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:191`, additive form of
  `prod_sdiff`) splits the union sum; `Finset.sum_le_sum_of_subset_of_nonneg`
  (`Mathlib/Algebra/Order/BigOperators/Group/Finset.lean:180`, additive form of
  `prod_le_prod_of_subset_of_one_le`) bounds the difference sum; `Finset.biUnion_insert`
  (`Mathlib/Data/Finset/Union.lean:210`) and `Finset.sum_insert`
  (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:49`, additive form of `prod_insert`) drive
  the induction step. The demo additionally uses `Finset.singleton_biUnion`
  (`Mathlib/Data/Finset/Union.lean:224`) and `Finset.sum_const`
  (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:661`, additive form of `prod_const`). No
  third-party source was copied; the statement was distilled from repeated hand-written special
  cases in an external project, but the auxiliary bound and the formal proof are original here.
  Mathlib already has the cardinality bound `Finset.card_biUnion_le`
  (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:1008`), the density bound
  `dens_biUnion_le` (`Mathlib/Algebra/BigOperators/Field.lean:44`) and the infinite-sum bound
  `tsum_biUnion_le` (`Mathlib/Topology/Algebra/InfiniteSum/Order.lean:481`), but no polymorphic
  finite-sum version. The equality `Finset.sum_biUnion`
  (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:230`, additive form of `prod_biUnion`)
  requires `Set.PairwiseDisjoint (↑s) t`, so it cannot handle overlapping blocks. The names
  `Finset.sum_biUnion_le` and `Finset.sum_union_le` do not exist in this Mathlib revision (only
  `tsum_union_le` at `Mathlib/Topology/Algebra/InfiniteSum/Order.lean:342` does).
- **Relation to `FiniteCoveringPigeonholeKit`**: the repository already proves the `ℝ`-valued case
  as `GoldbachCircleToolkit.FiniteCoveringPigeonhole.sum_biUnion_le`
  (`lean/GoldbachCircleToolkit/FiniteCoveringPigeonholeKit.lean:29`), with `w : α → ℝ` and
  `∀ x, 0 ≤ w x`. That declaration is the `N = ℝ` instance of `sum_biUnion_le_of_nonneg` here, not
  a different theorem: this module generalises it to an arbitrary ordered additive commutative
  monoid, so `FiniteCoveringPigeonhole.sum_biUnion_le` follows from it. The block-level companion
  results there (`sum_le_sum_biUnion_of_subset`, `card_sdiff_biUnion_ge`) are different statements
  about subsets and cardinalities. This relation was added in review; an earlier revision of this
  shard wrongly claimed that no module in `lean/` proved the inequality, and the earlier revision of
  the kit exported only the `ℝ` restatement of the existing lemma.
- **Reusable declarations**: `sum_union_le_of_nonneg` is a generally useful two-set union bound for
  nonnegative functions with values in any ordered additive commutative monoid;
  `sum_biUnion_le_of_nonneg` is the advertised `Finset.biUnion` inequality and strictly generalises
  the existing real-valued lemma; `sum_biUnion_le_nat` is the hypothesis-free `ℕ` corollary of it.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement comparison against the intended display, an
  independent re-run of all three compiles, a `#print axioms` audit, and the reviewer-driven
  revision that promoted the polymorphic forms to the public theorems and removed the monomorphic
  `ℝ` restatements. The submitter (@Dr-HeartBeat) is responsible for the content.
