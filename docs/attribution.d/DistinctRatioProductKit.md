# Attribution Shard: `DistinctRatioProductKit`

- **Summary**: an independently written pure-Mathlib Lean 4.36.0 module giving a sharp upper
  bound for the distinct-ratio product `∏ p ∈ S, p / (p - 1)` over a finite set `S` of natural
  numbers. Component paths: `lean/GoldbachCircleToolkit/DistinctRatioProductKit.lean` and
  `lean/Examples/DistinctRatioProductKitDemo.lean`. For `2 ≤ m` and every `p ∈ S` with `m ≤ p`,
  the product is at most `((m : ℝ) + S.card - 1) / ((m : ℝ) - 1)`; the case `m = 2` is the
  headline bound `∏ p / (p - 1) ≤ S.card + 1`, which is sharp on the initial segment
  `S = {2, 3, …, k + 1}`. The proof is an induction on the maximum element
  (`Finset.induction_on_max`): for `S = insert a s`, every element of `s` lies in
  `Icc m (a - 1)`, so `m + s.card ≤ a`, and antitonicity of `t ↦ t / (t - 1)` on `[2, ∞)`
  (`div_sub_one_antitone`) pushes the new factor down to `(m + s.card) / (m + s.card - 1)`,
  which cancels with the inductive bound. Only distinctness, integrality and `2 ≤ p` are used:
  no primality, no coprimality, no prime number theorem and no exponential bound enters. The
  module contains no Goldbach statement, no platform task proof and no third-party mathematical
  source.
- **Independent authorship**: Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
  The module contains no `sorry`, `axiom`, `native_decide` or `opaque`; `#print axioms` on all
  public declarations reports only `[propext, Classical.choice, Quot.sound]`.
- **Mathlib lemmas used** (Mathlib v4.36.0, paths relative to `Mathlib/`):
  `Finset.induction_on_max` (`Data/Finset/Max.lean:335`),
  `Finset.card_le_card` (`Data/Finset/Card.lean:66`),
  `Nat.card_Icc` (`Order/Interval/Finset/Nat.lean:86`),
  `Finset.mem_Icc` (`Order/Interval/Finset/Defs.lean:294`),
  `Finset.prod_nonneg` (`Algebra/Order/BigOperators/GroupWithZero/Finset.lean:34`),
  `div_le_div_iff₀` (`Algebra/Order/GroupWithZero/Basic.lean:1440`),
  `div_pos` (`Algebra/Order/GroupWithZero/Basic.lean:891`),
  `Finset.mem_insert_self` (`Data/Finset/Insert.lean:374`),
  `Finset.mem_insert_of_mem` (`Data/Finset/Insert.lean:377`),
  `Finset.card_insert_of_notMem` (`Data/Finset/Card.lean:104`),
  `Nat.cast_add` (`Data/Nat/Cast/Defs.lean:100`),
  plus the demo-only `Finset.prod_insert` (`Algebra/BigOperators/Group/Finset/Basic.lean:49`)
  and `Finset.prod_singleton` (`Algebra/BigOperators/Group/Finset/Basic.lean:75`); the
  remaining inputs are core lemmas (`mul_le_mul`, `le_trans`, `absurd` / `lt_irrefl`) and the
  tactics `norm_num`, `linarith`, `nlinarith`, `positivity`, `field_simp`, `ring`, `omega`,
  `exact_mod_cast`.
- **Relation to nearest kits**: neither `GoldbachCircleToolkit.OddFactorProductKit` nor
  `GoldbachCircleToolkit.EulerProductSecondOrderKit` implies this bound.
  `OddFactorProductKit.lean:22-23` (`product_sq_le_four_card_add_one`) bounds a **different,
  shifted and squared** factor, `(∏ p ∈ s, (1 + 1/((p : ℝ) - 2)))^2 ≤ 4 * s.card + 1`, and only
  under `Odd p ∧ 3 ≤ p`; the present module bounds the **un-squared** `p / (p - 1)` with the
  sharp constant `card + 1` and without the oddness restriction.
  `EulerProductSecondOrderKit.lean:180-181` (`prod_one_sub_inv_sandwich`) is a two-sided
  exponential sandwich `exp (-(1 + ∑ 1/p)) ≤ ∏ (1 - 1/p) ≤ exp (-∑ 1/p)` over **prime** sets,
  i.e. a bound on the reciprocal product from the other side and with analytic input; the
  present module bounds the reciprocal `∏ p / (p - 1) = (∏ (1 - 1/p))⁻¹` by the purely
  combinatorial quantity `card + 1` for **arbitrary distinct naturals** `≥ 2` — no primality, no
  `exp`, no prime number theorem, and no two-sided estimate. A keyword search of the sibling
  repository for `prod_div_sub_one`, `fractionProduct`, `harm_prod` and `compare_prod_ratio_le`
  found no existing module proving such a statement, so this shard is not a duplicate.
- **Reusable declarations**: `div_sub_one_antitone` (`2 ≤ b ≤ a` implies
  `a / (a - 1) ≤ b / (b - 1)`, i.e. antitonicity of `t ↦ t / (t - 1)` on `[2, ∞)`),
  `prod_div_sub_one_le` (the general lower-bound form with `2 ≤ m`), and
  `prod_div_sub_one_le_card_add_one` (the headline `card + 1` bound). These can be reused
  directly by later shards estimating `∑ 1/p` or Mertens-type products.
