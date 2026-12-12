# Attribution Shard: `SumBiUnionBoundKit`

- **Component paths**: `lean/GoldbachCircleToolkit/SumBiUnionBoundKit.lean` and
  `lean/Examples/SumBiUnionBoundKitDemo.lean`, together with a declaration-by-declaration axiom
  audit performed locally on that build (standard axioms `[propext, Classical.choice,
  Quot.sound]` only). The audit script is a local artifact and is deliberately not part of this
  shard.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module, released under
  Apache-2.0, with Mathlib as its only dependency. Independently authored by @Dr-HeartBeat.
- **Content**: one-line summary: the sum over a `Finset.biUnion` is bounded by the sum of the
  per-block sums, with a natural-number corollary. Concretely, for `[DecidableEq β]`,
  `(s : Finset α)`, `(t : α → Finset β)` and `f : β → ℝ` with `∀ b, 0 ≤ f b`, the module proves
  `∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b`; overlapping elements are counted once on the
  left and once per containing block on the right. It also proves the two-set auxiliary bound
  `∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x` and the natural-number version
  `∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b` for `g : β → ℕ`, which needs no
  nonnegativity hypothesis. The proof is a `Finset.induction` on `s`; the insert step rewrites
  `(insert a s).biUnion t` to `t a ∪ s.biUnion t` and applies the two-set bound together with the
  induction hypothesis. Private generalized versions over an arbitrary ordered additive commutative
  monoid share the proof between `ℝ` and `ℕ`. The module contains no Goldbach statement, no
  platform task proof and no third-party mathematical source.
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
  `tsum_biUnion_le` (`Mathlib/Topology/Algebra/InfiniteSum/Order.lean:481`), but no finite-sum
  version. The equality `Finset.sum_biUnion`
  (`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:230`, additive form of `prod_biUnion`)
  requires `Set.PairwiseDisjoint (↑s) t`, so it cannot handle overlapping blocks. The names
  `Finset.sum_biUnion_le` and `Finset.sum_union_le` do not exist in this Mathlib revision (only
  `tsum_union_le` at `Mathlib/Topology/Algebra/InfiniteSum/Order.lean:342` does). A keyword search
  of `lean/` for `sum_biUnion_le` found no existing module proving this inequality.
- **Reusable declarations**: `sum_union_le_of_nonneg` is a generally useful two-set union bound for
  nonnegative real-valued functions; `sum_biUnion_le_of_nonneg` is the advertised `Finset.biUnion`
  inequality; `sum_biUnion_le_nat` is the same bound over `ℕ`, where nonnegativity is automatic.
  The proof is shared through private generalized lemmas over an arbitrary ordered additive
  commutative monoid, so the kit can be extended to other ordered codomains without redoing the
  induction.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: statement-by-statement comparison against the intended display, an
  independent re-run of all three compiles, and a `#print axioms` audit. The submitter
  (@Dr-HeartBeat) is responsible for the content.
