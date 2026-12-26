# SparseRangeSumKit

[Module](../../lean/GoldbachCircleToolkit/SparseRangeSumKit.lean) · [Worked examples](../../lean/Examples/SparseRangeSumKitDemo.lean) · [Catalog](../catalog.d/SparseRangeSumKit.json)

## When to use it

A large arithmetic sum can have many empty keys. A list of witnesses for the nonempty keys is useful only if the checker also detects omitted rows. `scan active decode lo len` visits the half-open interval $[\mathrm{lo},\mathrm{lo}+\mathrm{len})$ once. It consumes exactly one matching row at an active key, even when its contribution is zero. A missing key, unexpected row, invalid witness or leftover row causes failure.

* `keys_of_scan` identifies the full ordered key list. Applications choose and justify the support predicate.
* `scan_append` combines already proved equalities for adjacent intervals without rerunning either check. The second start must be the first start plus its length.
* `sum_rel_of_scan` lifts a row invariant preserved by zero and addition. `sum_eq_of_scan` and `sum_le_of_scan` specialize this to additive projections. The certificate can use exact integers while the bound is stated over the reals.

The design comes from our internal arithmetic-table verification workflow. This is a new generic implementation of the scan and composition argument, independent of any particular data table or number-theoretic estimate. It still visits inactive keys. For expensive predicates, bound the cost of a single reduction by choosing smaller pieces and combining their proofs.

The worked example checks two integer certificates, derives a bound for a real sum of square roots and rejects malformed inputs with kernel reduction.

## Provenance and verification

PrussianBlueCN contributes this module and its examples under Apache-2.0. The sole direct library dependency is Mathlib. They introduce no extra axioms or conjectural inputs. No code from another contributor’s proof was copied.

GPT-6 with Codex CLI 0.180.0-alpha.5.1 prepared this generalization, its examples and the catalog entry. Verification was mechanical with Lean 4.36.0. No independent line-by-line human proof review is claimed.
