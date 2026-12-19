# Attribution for `MobiusPrimeKit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (`CONTRIBUTING.md:277` — same licence as upstream `CGandGameEngineLearner/goldbach-proofs`). The full copyright and licence notice is kept in the module header, as `CONTRIBUTING.md:279` requires; `scripts/to_delivery_fragment.py --drop-header` strips that header when a delivery fragment is cut (`CONTRIBUTING.md:280`).
- **Module.** [MobiusPrimeKit.lean](../../lean/GoldbachCircleToolkit/MobiusPrimeKit.lean) — 177 lines, module-local namespace `GoldbachCircleToolkit.MobiusPrime`, six declarations. Pure Mathlib: one `import Mathlib`, nothing else.
- **Worked example.** [MobiusPrimeKitDemo.lean](../../lean/Examples/MobiusPrimeKitDemo.lean) — `mobiusPrimeDemo` states the prime divisor table together with the two-term divisor formula as one conjunction, assembled from `prime_divisors_two` and `sum_divisors_prime`.

## Provenance — independent development, one upstream identity cited

- **Nature: independent.** Every declaration in this module is new code written against `Mathlib`. The module contains **no** copied, adapted or reformatted upstream text, so there is no byte-identity block to hash and none is claimed here.
- **Upstream identity cited as the combinatorial pattern.** `CGandGameEngineLearner/goldbach-proofs`, [`lean/Conjectures/QuadraticPrimes/RedAForcedCompositeLargeFactor.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs), **line 8234**, theorem `class_typeI_moebius_coprime_identity`, writes the outer sum as `∑ g ∈ d₀.divisors, μ g * (∑ k ∈ Q.filter (fun k => g * d ∣ k), …)` under the constraint `q₀ = 2 * d₀ ^ 2`. That is the pattern this kit lifts to a prime modulus: `q.divisors = {1, q}` makes the two terms explicit (`g = 1` gives `+1`, `g = q` gives `-1`), and the two roots of `x ^ 2 + 1` in `ZMod q` take over the explicit root supply that `2 * d₀ ^ 2` provided upstream. Upstream tree read at `8a6f4068`; the file was last touched by `558fb0971` (`Merge proof train #8565`, 2026-12-07Z). The upstream statement was verified at that line while preparing this module.
- **Not a formalisation of the upstream identity.** The analytic content (`hybridClassError`, `classSmoothedDiscrepancy`, the smoothed weight `W` and the circle-method decomposition) is **not** reproduced; this module is a self-contained arithmetic-function and residue kit, usable on its own.
- **Name check.** None of the six declaration names is declared anywhere in `Mathlib` or in the upstream `goldbach-proofs` tree (word-boundary search: 0 hits for `prime_divisors_two`, `sum_divisors_prime`, `prime_moebius_indicator`, `prime_moebius_two_term_mass`, `roots_card_two`, `roots_card_one_at_two`; Mathlib's `Nat.sum_divisors_prime_pow` is a different lemma about prime powers).

## New in this contribution

All six declarations are in `GoldbachCircleToolkit.MobiusPrime`:

- `prime_divisors_two` — `q.divisors = {1, q}` for a prime `q`; it is a one-line restatement of Mathlib's `Nat.Prime.divisors`, kept so the rest of the kit reads without reaching into `Nat.Prime`.
- `sum_divisors_prime` — `∑ g ∈ q.divisors, μ g * f g = f 1 - f q` for a prime `q` and any `f : ℕ → ℤ`, from `ArithmeticFunction.moebius_apply_one` / `moebius_apply_prime` plus `Finset.sum_insert`.
- `prime_moebius_indicator` — the same sum with `f k = if g ∣ k then 1 else 0` equals `if q ∣ k then 0 else 1`, i.e. the divisor sum of `μ` is the coprimality indicator.
- `prime_moebius_two_term_mass` — the filtered two-term mass identity: the `q.divisors`-sum over `Q.filter (fun k => g * d ∣ k)` splits into the `d ∣ k` block minus the `q * d ∣ k` block.
- `roots_card_two` — for `[Fact q.Prime]`, `q ≠ 2` and `q ∣ r ^ 2 + 1`, the roots of `x ^ 2 + 1 = 0` in `ZMod q` are exactly `{r, -r}`, so there are two of them; closed by factoring `x ^ 2 - r ^ 2` and using that `r = -r` would force `q ∣ 1`.
- `roots_card_one_at_two` — at `q = 2` there is exactly one root, so the hypothesis `q ≠ 2` in `roots_card_two` cannot be dropped; closed by `decide` on `Finset.univ : Finset (ZMod 2)`.

Kernel footprint: `[propext, Classical.choice, Quot.sound]` for all six declarations and for `mobiusPrimeDemo` — the output of `#print axioms` is pasted in the PR body. The module body intentionally carries **no** `#print axioms` command (the axiom audit is run from a probe file outside the module, as none of the existing kits keeps the command in its body).

## Model and harness (`CONTRIBUTING.md:289-292` format)

```
生成模型: DeepSeek-V4.1-Flash-1017
Harness: deepseek harness 0.3.0-rc.1
```

- Prepared inside a DeepSeek Harness session, with the model id and harness version above. Both files were built in a standalone Lake project mirroring the pinned CI workspace (`lean-toolchain` `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LEAN_NUM_THREADS=1`): `lake build GoldbachCircleToolkit.MobiusPrimeKit` and `lake build Examples.MobiusPrimeKitDemo`, exit code 0 for each; the demo target is only buildable inside a tree where the `GoldbachCircleToolkit` module prefix exists. The single-file build `lake env lean lean/GoldbachCircleToolkit/MobiusPrimeKit.lean` also reports exit code 0. `#print axioms` covers the six module declarations and `mobiusPrimeDemo`, all `[propext, Classical.choice, Quot.sound]`.

## PR shard status

1. `lean/GoldbachCircleToolkit/MobiusPrimeKit.lean` — present.
2. `lean/Examples/MobiusPrimeKitDemo.lean` — present, and listed in `references` of `docs/catalog.d/MobiusPrimeKit.json`.
3. `docs/catalog.d/MobiusPrimeKit.json` — present (`id` / file name / `import` all `MobiusPrimeKit`; `imports` is `["Mathlib"]`, matching the single direct import of the source).
4. `docs/attribution.d/MobiusPrimeKit.md` — this file.

PR-time checks, all run at `ca5a019` + this shard, with the outputs pasted in the PR body: `python .github/scripts/main_guard.py` (PASS, exit 0), `python scripts/check_tool_catalog.py` (PASS, schema_version 1, exit 0), `python scripts/check_links.py` (4,080 links in 756 files, broken 0, exit 0). `verify.py` rebuilds every Tier-1 module and was therefore not run end to end here; the per-declaration axiom audit above is the substitute, and CI gate G1 re-runs the full tree.
