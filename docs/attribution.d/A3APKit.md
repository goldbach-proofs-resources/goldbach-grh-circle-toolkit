# Attribution Shard: `A3APKit`

- **Summary**: an independently written pure-Mathlib Lean 4.36.0 module formalizing the
  combinatorial kernel of the three-wire diagonal argument for the triangle semiperimeter
  bound (arXiv family 379, `ew.tex:120-138` and `prices.tex:23-48`). Component paths:
  `lean/GoldbachCircleToolkit/A3APKit.lean` and `lean/Examples/A3APKitDemo.lean`. Three
  identity wires of dimension `n` carry labels `i`, `j`, `k` in `{1, ..., n}`; the
  restriction keeps the triples with `j - i` and `k - j` in a set `B` and with `k - i` in
  `2 * B`. If `B` contains no nonconstant three-term arithmetic progression then the two
  successive differences must be equal, so the surviving triples are exactly the diagonal
  triples `(i, i + u, i + 2u)` with `u` in `B`: they number `sum over u in B of (n - 2 * u)`,
  hence at least `floor(n/3) * card B` when `B` is contained in `{1, ..., floor(n/3)}`, and
  every one of them is determined by any one of its three pairs (`determined_by_first_two`,
  `determined_by_last_two`, `determined_by_first_and_last`). A nonnegative quantity `delta`
  that is restriction-monotone on that diagonal then obeys
  `delta * log2 (floor(n/3) * card B) <= S * log2 n` (`semiperimeter_bound`), and
  `3 * delta <= 2 * S` as soon as `(floor(n/3) * card B)^2 >= n^3`
  (`three_delta_le_two_mul_of_sq_ge_cube`). The module contains no Goldbach statement, no
  platform task proof and no third-party mathematical source; the spectral, tensor and
  asymptotic parts of the source argument are deliberately not formalized and not claimed,
  the price step is the single explicit hypothesis `hrestrict`.

- **Independent authorship**: Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib
  only. The module contains no `sorry`, `axiom`, `native_decide` or `opaque`; `#print
  axioms` on all thirteen public declarations reports only
  `[propext, Classical.choice, Quot.sound]`, and the six worked-example declarations of the
  demo report the same set. Independent writing, referring to the argument structure of
  the arXiv paper family 379 but formalizing only its combinatorial core (「独立编写，参考了
  arXiv 论文 family 379 的论证结构，但只形式化了其组合核」). The derivation note that
  compares the statement with the source lines travels with the pull request description;
  it is not part of this repository.

- **Direct imports** (verbatim, in order): `Mathlib.Data.Finset.Interval`,
  `Mathlib.Algebra.BigOperators.Group.Finset.Basic`,
  `Mathlib.Analysis.SpecialFunctions.Log.Base`,
  `Mathlib.Combinatorics.Additive.AP.Three.Defs`, `Mathlib.Tactic`. The demo imports only
  `GoldbachCircleToolkit.A3APKit`.

- **Mathlib lemmas used** (Mathlib v4.36.0, paths relative to `Mathlib/`):
  `Nat.card_Icc` (`Order/Interval/Finset/Nat.lean:86`),
  `Finset.mem_Icc` (`Order/Interval/Finset/Defs.lean:294`),
  `Finset.card_biUnion` (`Algebra/BigOperators/Group/Finset/Basic.lean:1005`),
  `Finset.mem_biUnion` (`Data/Finset/Union.lean:202`),
  `Finset.card_image_of_injective` (`Data/Finset/Card.lean:257`),
  `Finset.card_pos` (`Data/Finset/Card.lean:78`),
  `Finset.disjoint_left` (`Data/Finset/Disjoint.lean:46`),
  `Real.logb_self_eq_one` (`Analysis/SpecialFunctions/Log/Base.lean:68`),
  `Real.logb_pow` (`Analysis/SpecialFunctions/Log/Base.lean:128`),
  `Real.logb_le_logb` (`Analysis/SpecialFunctions/Log/Base.lean:193`),
  `Real.logb_le_logb_of_le` (`Analysis/SpecialFunctions/Log/Base.lean:197`),
  `Real.logb_pos` (`Analysis/SpecialFunctions/Log/Base.lean:226`),
  `Real.log_le_log` (`Analysis/SpecialFunctions/Log/Basic.lean:150`),
  `Real.log_pow` (`Analysis/SpecialFunctions/Log/Basic.lean:287`),
  `mul_le_mul_of_nonneg_left` (`Algebra/Order/GroupWithZero/Defs.lean:225`),
  `le_of_mul_le_mul_right` (`Algebra/Order/GroupWithZero/Defs.lean:249`),
  `Nat.cast_mul` (`Data/Nat/Cast/Basic.lean:55`), plus core lemmas used without a pinned
  line (`Nat.div_mul_le_self`, `Finset.sum_le_sum`, `Finset.mem_filter`,
  `Finset.mem_product`) and the tactics `simp`, `omega`, `linarith`, `norm_num`, `decide`,
  `rw`, `exact`, `intro`, `constructor`, `obtain`, `ext`, `rwa`.

- **Relation to nearest kits**: Mathlib already has a root-level `ThreeAPFree` for `Set α`
  (`Combinatorics/Additive/AP/Three/Defs.lean:73`), a `Decidable` instance for finsets
  there, and a Behrend construction (`Combinatorics/Additive/AP/Three/Behrend.lean:176-187`);
  this kit does not duplicate any of them. The present `ThreeAPFree` is the `Finset ℕ`
  specialization and `threeAPFree_iff_root` is the explicit bridge to the Mathlib
  predicate, so a reader can move between the two dialects. No existing kit in the
  repository counts arithmetic-progression-restricted label triples or proves a
  semiperimeter inequality of this shape: the sibling `distinct-ratio` and product kits
  bound finite products, and the analytic kits bound zero-free logarithmic derivatives,
  none of which implies or is implied by the count `sum over u in B of (n - 2 * u)` or by
  `3 * delta <= 2 * S`. The construction of `B` (Behrend, base-three digits) is taken from
  Mathlib and from the source paper; this kit only consumes the hypothesis `ThreeAPFree B`.

- **Verification evidence**: both modules compile with `lean` 4.36.0 under the repository
  layout with zero warnings, and every `#print axioms` line in the build log lists exactly
  `[propext, Classical.choice, Quot.sound]`; the `.olean` artifacts are produced outside
  the repository. An independent Python enumeration (`numcheck.py`, standard library only,
  not shipped with the pull request) checks the equality of the two triple sets against the
  three-AP-freeness of `B` for all `(n, B)` with `n` up to 24, the cardinality formula, the
  `floor(n/3) * card B` bound, and the "determined by a pair" property; it also reproduces
  the constant `log 3 / log 6 = 0.6131...` of the base-three digit construction and exhibits
  the witness `n = 3^13`, `card B = 4096`, `(floor(n/3) * card B)^2 / n^3 = 1.169` for the
  cubic corollary.
