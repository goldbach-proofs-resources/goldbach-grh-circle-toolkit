# HarmanBuchstabSieveKitCore

## Summary

`GoldbachCircleToolkit.HarmanBuchstabSieveKitCore` is a pure-Mathlib finite
sieve kit in the namespace `GoldbachCircleToolkit.HarmanBuchstabSieve`. It
formalizes the finite weighted Buchstab identity on an arbitrary finite set of
natural numbers, its explicit two-step expansion, the Harman role split into
`good` and `¬ good` primes with an explicitly positive discarded remainder, the
resulting "discard the nonnegative remainder" lower bound, and the comparison
principle between two real weights. The module imports only
`Mathlib.Algebra.BigOperators.Intervals`, `Mathlib.Data.Nat.Prime.Basic` and
`Mathlib.Tactic`; it imports no other toolkit module, no analytic hypothesis,
and no full `Mathlib`.

## Mathematical content

1. **Finite weighted sieve sum.**
   - `rough z n` is `∀ p, p.Prime → p < z → ¬ p ∣ n`. A computable
     `Decidable` instance (`roughDecidable`) is obtained by restricting the
     quantifier to `Finset.range z`; this is what makes the concrete
     `decide`-checked numerical examples in the demo work.
   - `sieveSum A w z = ∑ n ∈ A, if rough z n then w n else 0`.
   - `siftedPart A z = A.filter (rough z ·)` and
     `multiplesPart A p = A.filter (p ∣ ·)` (the set `A_p`).
   - `rough_iff` identifies `rough z n` with `n = 1 ∨ z ≤ n.minFac`. This
     holds also for `n = 0` (`minFac 0 = 2`), so no separate junk-value case is
     needed.

2. **Finite Buchstab identity (`buchstab_identity_finset`).** For `z₁ ≤ z₂`,
   `S(A, w, z₂) = S(A, w, z₁) - ∑_{p prime, z₁ ≤ p < z₂} S(A_p, w, p)`.
   The proof groups the newly sifted elements by `n.minFac` and uses
   `rough p n ∧ p ∣ n ↔ n.minFac = p` for prime `p`; this is the unique
   minimal-prime-factor partition. Helper lemmas:
   `sieveSum_eq_sum_filter`, `sieveSum_sub_sieveSum`, `rough_sdiff_iff`,
   `sum_rough_diff_eq_prime_fibers`, `sieveSum_multiplesPart_prime`.

3. **Two-step Buchstab expansion (`buchstab_two_step_identity`).** For
   `z₁ ≤ z₂`,
   `S(A, w, z₂) = S(A, w, z₁)
      - ∑_{p prime, z₁ ≤ p < z₂} S(A_p, w, z₁)
      + ∑_{q prime, z₁ ≤ q < z₂} ∑_{p prime, z₁ ≤ p < z₂, q < p} S(A_{pq}, w, q)`.
   `sum_step_expand` applies the Buchstab identity to each `A_p` at thresholds
   `(z₁, p)`; `multiplesPart_multiplesPart` identifies `(A_p)_q` with `A_{pq}`
   for distinct primes `p, q`; `two_step_double_sum_reindex` swaps the
   triangular double sum. The first-order negative term is
   `S(A_p, w, z₁)` (not `S(A_p, w, p)`): that is precisely the form produced by
   the second layer, and the second-order term `S(A_{pq}, w, q)` is stated with
   `q < p` as its threshold. The identity was checked numerically on
   `A = {0, …, 30}`: `10 = 31 - (16 + 11) + 6`. A naive first-order term
   `S(A_p, w, p)` would not be the output of expanding `S(A_p, w, p)` one more
   layer, so the prompt's shorthand is realized by the exact formula above.

4. **Harman role split and discarded remainder.** For an arbitrary decidable
   `good : ℕ → Prop`, `goodPrimes z₁ z₂ good` and `badPrimes z₁ z₂ good` split
   the primes in `[z₁, z₂)`, and
   `harmanDiscarded A w z₁ z₂ good
      = ∑_{p bad} ∑_{q prime, z₁ ≤ q < p} S(A_{pq}, w, q)`.
   `harman_role_split_identity` proves the exact identity
   `S(A, w, z₂) = S(A, w, z₁)
      - ∑_{p good} S(A_p, w, p)
      - ∑_{p bad} S(A_p, w, z₁)
      + harmanDiscarded A w z₁ z₂ good`.
   Good roles keep their full one-step value; bad roles are expanded one more
   Buchstab layer and the positive second-order sum is recorded.

5. **Lower bound (`harman_role_decomposition_lower_bound`).** If
   `∀ n ∈ A, 0 ≤ w n`, then `harmanDiscarded_nonneg` gives
   `0 ≤ harmanDiscarded`, and therefore
   `S(A, w, z₂) ≥ S(A, w, z₁)
      - ∑_{p good} S(A_p, w, p)
      - ∑_{p bad} S(A_p, w, z₁)`.
   This is the "discard the nonnegative remainder" step of Harman's sieve.

6. **Comparison principle (`harman_comparison_lower_bound`).** Let `w` be
   nonnegative on `A`, `wstar` any real comparison weight, and let `egood`,
   `ebad : ℕ → ℝ` and `Ebase`, `E` be reals such that
   - `S(A, wstar, z₁) - Ebase ≤ S(A, w, z₁)`;
   - `S(A_p, w, p) ≤ S(A_p, wstar, p) + egood p` for every good prime;
   - `S(A_p, w, z₁) ≤ S(A_p, wstar, z₁) + ebad p` for every bad prime;
   - `Ebase + ∑_{good} egood + ∑_{bad} ebad ≤ E`.
   Then
   `S(A, wstar, z₂) - harmanDiscarded A wstar z₁ z₂ good - E ≤ S(A, w, z₂)`.
   The proof combines the role lower bound for `w`, the exact role identity
   for `wstar`, and termwise error summation. Nonnegativity of `wstar` is not
   required for the algebraic inequality; when `wstar` is nonnegative,
   `harmanDiscarded_nonneg` exhibits the subtracted discarded term as a
   nonnegative loss.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0. The module was
written from scratch for this repository, with targeted Mathlib imports only.
No proof bodies were copied from external repositories. It assumes no unproved
conjecture or hypothesis, does not import the full `Mathlib`, and uses no
`sorry`, `admit`, custom axioms, `native_decide`, or global `@[simp]`
attribute. The `#print axioms` audit covers every public theorem.

## Relation to nearest kits

- `BuchstabLevelKit` works with the specific middle-third window
  `surv n z` and unweighted cardinalities (`surv_card_buchstab`,
  `surv_sdiff`). The present kit treats an arbitrary finite set `A` with an
  arbitrary real weight `w`, uses the threshold `p` in `S(A_p, w, p)`, and
  proves the weighted two-step, role-split and comparison theorems; none of
  those results exist there.
- `DisjointBuchstabClosureKit` partitions `roughComposite` numbers by
  `minFac` inside a fixed window and proves disjoint-layer energy bounds. The
  present partition fibration is applied to a general weighted sum over an
  arbitrary `A` and yields exact identities rather than energy estimates.
- `ReflectionParityGramKit` has a specific `buchstab_k1_goldbach_extraction`
  and `rough_three_layer_parity_bridge` for its reflection/Gram setup; it is
  unweighted and specific to that context. The general weighted finite
  Buchstab machinery here is not a restatement of it.
- `BinaryBridgeAndRecentGoldbachKit.harman_signed_minorant_sum_le` and the
  surrounding results handle signed majorant/minorant AP sandwiches; they do
  not provide a finite Buchstab identity or the present role split/comparison.
- `BuchstabK2Kit`, `BuchstabSquareKit` and `DickmanBuchstabDualityKit` concern
  the analytic delay-equation constants and functions; they share no
  definitions or lemmas with this finite weighted kit.
- `RoughHarmonicKit.roughUpTo` is a prefix-counting set; `rough_iff` here is
  the threshold/minFac characterization used for the weighted sieve sum.

## Companion example

`lean/Examples/HarmanBuchstabSieveKitCoreDemo.lean` contains concrete
instances on `A = {0, …, 30}` with small primes `2, 3, 5`, the role predicate
`good p := (p = 2)`, and the computed values `S(A, 1, 2) = 31`,
`S(A, 1, 3) = 15`, `S(A, 1, 5) = 10`, `S(A_2, 1, 2) = 16`,
`S(A_3, 1, 2) = 11`, `S(A_3, 1, 3) = 5`, `S(A_6, 1, 2) = 6` and
`harmanDiscarded = 6`. It instantiates all five main identities/bounds,
checks the first- and second-order sums (`21`, `27`, `6`), and prints
`#print axioms` for every public theorem.

## Verification

- Compiled the module and the demo under Lean 4.36.0 with the pinned Mathlib
  (`leanprover/lean4:v4.36.0`, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), with zero compiler errors and
  zero warnings.
- All 18 public `#print axioms` outputs use only the standard axioms
  `[propext, Classical.choice, Quot.sound]` (`rough_mono` uses `[propext]`).
- Passed `scripts/audit_statements.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`,
  `scripts/olean_budget.py check`, `.github/scripts/main_guard.py`, the
  repository unittest suite with a clean temporary directory, and
  `scripts/ci_pr_gate.py evaluate` with `near_dups=0`.
