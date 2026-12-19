# Attribution for `BuchstabK2Kit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (`CONTRIBUTING.md:277` — same licence as upstream `CGandGameEngineLearner/goldbach-proofs`). The full copyright and licence notice is kept in the module header, as `CONTRIBUTING.md:279` requires for adapted code; `scripts/to_delivery_fragment.py --drop-header` strips that header when a delivery fragment is cut (`CONTRIBUTING.md:280`).
- **Module.** [BuchstabK2Kit.lean](../../lean/GoldbachCircleToolkit/BuchstabK2Kit.lean) — 1,798 lines / 85,305 B: 91 new declarations (78 theorems, 13 `noncomputable def`s) in the module-local namespace `GoldbachCircleToolkit.BuchstabK2`. The `ChenSections.EulerGamma` enclosures this kit consumes are **not** declared here; they are imported from [BuchstabSquareKit.lean](../../lean/GoldbachCircleToolkit/BuchstabSquareKit.lean).
- **Worked example.** [BuchstabK2KitDemo.lean](../../lean/Examples/BuchstabK2KitDemo.lean) — `buchstabK2Demo` and `buchstabK2SixDemo` instantiate the conditional enclosures for `f_2(5)` and `f_2(6)` at the decimal value `beta_2 = 4.26645`, discharging both hypotheses with `norm_num`.

## Imported block — re-exported by `import`, not re-declared

- **Origin.** `ChenSections.EulerGamma.exp_gamma_bounds` (with the underlying `log_step`, `lowerApprox`, `upperApprox`, `lower_mono`, `upper_anti`, `harmonic_enclosure`, `harmonic_512`, `gamma_bounds`) is **imported** from [BuchstabSquareKit.lean](../../lean/GoldbachCircleToolkit/BuchstabSquareKit.lean) lines 27–127; `import GoldbachCircleToolkit.BuchstabSquareKit` is the module's only non-`Mathlib` dependency and is advertised as such in `docs/catalog.d/BuchstabK2Kit.json` (`"imports": ["Mathlib", "GoldbachCircleToolkit.BuchstabSquareKit"]`). No line of that block is re-declared, re-exported or duplicated in this module.
- **Why `import` and not a second copy.** PR #736 review `G4` (`#162` Tier-1 coexistence gate) reported that the previous revision re-declared `ChenSections.EulerGamma.harmonic_enclosure`, `.gamma_bounds` and `.exp_gamma_bounds` here at lines 42–142, exactly as `BuchstabSquareKit.lean` declares them at lines 86 / 103 / 116. Tier-1 kits must be co-importable into a single Lean environment, so the duplicate 101-line block was deleted and replaced by the import above; the module now compiles against the merged declarations instead of shadowing them.
- **Licence chain stays where the block lives.** The upstream provenance, the byte audit (`sha256 86f160c5bad849a1229f85a6fed07eb83d74c7d062fd78b2221d5bc30933105b`, 101 lines / 4,505 B, LF-normalised, 0 differing lines against `goldbach-proofs` `lean/Conjectures/TwinPrimes/ChenTailGrh.lean` lines 7–107 at revision `722abc6c`) and the Apache-2.0 notice obligation are documented once, in [BuchstabSquareKit.md](./BuchstabSquareKit.md). This module adds no adapted text of its own, so it repeats no upstream notice.
- **Deliberate scaling wrapper.** `GoldbachCircleToolkit.BuchstabK2.two_exp_gamma_bounds` converts the imported `exp_gamma_bounds` (`1.78107 < e^γ < 1.78108`) into the `2 e^γ` form (`3.56214 < 2 e^γ < 3.56216`) that `A2 = (2 e^γ)^2 * 2` needs; it is a rescaling, not a restatement, and its docstring says so for `G4`'s near-duplicate scanner.

## New in this contribution

- 86 declarations in `GoldbachCircleToolkit.BuchstabK2`, all downstream of the imported `exp_gamma_bounds`:
  - `A2` / `A2_bounds` — `A2 = 8 exp (2 gamma)`, `25.3776 < A2 < 25.378`;
  - two self-contained rational logarithm enclosures `log_16332_bounds` (`log (4083/2500) ∈ (0.4905, 0.4906)`) and `log_9_5_bounds` (`log (9/5) ∈ (0.5877, 0.5879)`), both from `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add` (geometric series plus tail term);
  - `sigma2`, `sigma2_at_two`, `bPoly` and its continuity / derivative / two lower bounds;
  - `integrand`, its continuity and derivative, `integrand_deriv_nonpos_A/B`, `integrand_antitoneOn_A/B` (on `[3.2664, 3.6]` and `[3.6, 4]`), four endpoint enclosures;
  - the main theorem `f2_five_bounds` (slab 2);
  - slab-3 additions: further rational log enclosures (`log_3_2_bounds`, `log_17_10_bounds`, `log_19_10_bounds`, `log_1075_716_bounds`, `log_45_31_bounds` and the `log_*_half_bounds` / `log_*_bounds` endpoint forms), `bPoly_continuousOn_24` / `bPoly_antitoneOn` / endpoint values, `integrand_intervalIntegrable`, `integral_rat`, the interval squeezes `slab2_upper` / `slab2_lower`, the slab-3 solution `g3`, `C3`, `integrand3`, and `integrand6 s = if s ≤ 4 then integrand s else integrand3 s`;
  - rational envelopes `upperEnv`, `lowerEnv`, their primitives `U3`, `L3`, the derivative and integral certificates `hasDerivAt_U3`, `hasDerivAt_L3`, `upperEnv_integral_value`, `lowerEnv_integral_value`, the bounds `integrand3_le_upperEnv`, `lowerEnv_le_integrand3`, and the division helpers `A2_div_ge`, `A2_div_le`;
  - the main theorem `f2_six_bounds` (slabs 2 and 3);
  - `delay_identity_k2` (the literal slab-2 delay identity, merged from `DelayOdeK2.lean`), `F2 u = A2 / (u^2 * bPoly u)`, `integrand_eq_shift`, `integral_shift_eq` (the formal `s = t - 1` change of variable), and the `t`-form main theorem `f2_five_bounds_orig`.
- **The main theorems are conditional.** `f2_five_bounds (β : ℝ) (hβ1 : 4.2664 < β) (hβ2 : β < 4.2665)` bounds `(2 / 25) * (∫ s in (β - 1)..4, integrand s)` between `0.539` and `0.631`, and `f2_six_bounds` under the same hypotheses bounds `(1 / 18) * (∫ s in (β - 1)..5, integrand6 s)` between `0.874` and `0.897`. `β` plays the second branch point `β₂ = 4.266450`, which the literature (Diamond–Halberstam–Richert 1988, Appendix III p. 345; cf. Li–Liu, arXiv:2501.15033, Lemma 3.1) gives only as a decimal, with **no defining equation**, so it cannot be discharged here and appears as a hypothesis.
- **The proof goes strictly tighter than the statement.** The two-block endpoint enclosure gives `6.962 ≤ ∫ ≤ 7.547`, i.e. `0.55696 < (2/25)∫ < 0.60376`; the statement keeps the wider `0.539 / 0.631` for downstream slack. The naive reading `F = A2 / u²` would give only `0.5252856506`, so the `1/σ₂` branch is load-bearing.
- **Scope.** Slabs 2 and 3 of the `kappa = 2` pair are covered (`f₂(5)` and `f₂(6)`); `α₂` is out of scope. The change of variable `s = t - 1` is formalised by `integral_shift_eq` (with `F2 u = A2 / (u^2 * bPoly u)`), and `f2_five_bounds_orig` states the `t`-form main theorem. Dependencies: `Mathlib` and `GoldbachCircleToolkit.BuchstabSquareKit`.
- Axiom footprint: `#print axioms` on `f2_five_bounds`, `f2_six_bounds` and `A2_bounds` reports `[propext, Classical.choice, Quot.sound]` in the development copy; the module body intentionally carries **no** `#print axioms` (261 modules in the repo, 0 of them keep one). `verify.py` / `scripts/verify_full_mathlib.py --allowed-axioms propext,Classical.choice,Quot.sound` re-establish this at PR time and the output is pasted in the PR body.

## Model and harness (`CONTRIBUTING.md:265` format)

```
生成模型: DeepSeek-V4.1-Flash-1017
Harness: deepseek harness 0.3.0-rc.1
```

- Both Tier-1 modules were built in a standalone Lake project mirroring the pinned CI workspace (`lean-toolchain` `leanprover/lean4:v4.36.0`) through a junction to `lean/`: `lake build Examples.BuchstabK2KitDemo` → exit 0; `lake env lean --json -R lean -o <olean> …` on `BuchstabSquareKit`, `BuchstabK2Kit` and the demo → exit 0 with **0 warnings and 0 errors** each (the invocation `scripts/ci_pr_gate.py` uses, so the `[LEAN_COMPILER_WARNING]` gate sees nothing). `lake build` additionally prints the project-wide `imports Mathlib … consider adding module` notice; that one is not specific to this shard — the imported, untouched `BuchstabSquareKit` emits it identically, so it is a Lake notice about the toolchain, not a diagnostic on this module.

## PR shard status

1. `lean/GoldbachCircleToolkit/BuchstabK2Kit.lean` — present.
2. `lean/Examples/BuchstabK2KitDemo.lean` — present, and listed in `references` of `docs/catalog.d/BuchstabK2Kit.json`.
3. `docs/catalog.d/BuchstabK2Kit.json` — present (`id` / file name / `import` all `BuchstabK2Kit`).
4. `docs/attribution.d/BuchstabK2Kit.md` — this file.

PR-time checks, all run at `88bbc5a` (rebased `main`) + this shard, with the outputs pasted in the PR body: `python .github/scripts/main_guard.py` (PASS, 2,778 files scanned), `python scripts/check_tool_catalog.py` (PASS, schema_version 1), `python scripts/check_links.py` (0 broken of 4,428 links in 788 files). `verify.py` rebuilds all Tier-1 modules and was therefore not run end to end here; the per-declaration axiom audit above is the substitute, and CI gate G1 re-runs the full tree.
