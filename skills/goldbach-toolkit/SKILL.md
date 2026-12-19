---
name: goldbach-toolkit
description: Use when proving, auditing, decomposing, or packaging Lean 4.36.0 / Mathlib formalizations for goldbach-proofs (or circle-method, sieve, analytic number theory, combinatorics, and explicit-bounds tasks) in Claude Code, Codex, Gemini, Antigravity, ProofMesh, or LoomMode-Math. Enforces a 4-step workflow: 0-token statement sanity audit, on-demand catalog/attempt index & .olean budget checks, #8181 async/multi-file compilation hygiene via goldbach-web CLI, and zero-conflict 4-shard toolkit contribution.
---

# Goldbach Toolkit — Autonomous Lean 4 Proving & Contribution Workflow

Compatible out of the box with **Claude Code**, **Codex**, **Gemini**, **Antigravity**, **`ProofMesh`**, and **`LoomMode-Math`**. Follow the 4 steps below in order on every proving, decomposition (`cut`), or library-extraction session.

---

## Step 1 — Statement & Subgoal Sanity Check (`0` LLM Tokens)

**Never spend tokens or Lean elaborator minutes before auditing the frozen statement and any proposed subgoal `.lean` files.** Lean/Mathlib totalizes partial operations with silent junk values, and malformed quantifier bounds produce vacuous truths or false premises.

```bash
# Scan one or more Lean files (hard-fail on HIGH findings)
python3 scripts/audit_statements.py --fail-on high file <target.lean>

# Preflight a multi-agent cut/subgoal DAG (JSON manifest or .lean directory)
python3 scripts/audit_statements.py cut-tree <cut_manifest_or_dir> --fail-on high

# Scan a single inline Lean proposition or audit proof bodies for junk lemmas
python3 scripts/audit_statements.py text '∀ x : ℝ, ...'
python3 scripts/audit_statements.py proofs <target.lean>

# Audit Cut/Task/Refute statements across a local goldbach-proofs checkout
python3 scripts/audit_statements.py repo <path/to/goldbach-proofs>
```

Stop immediately and inspect manually (see [`docs/guides/JUNK_VALUES.md`](../../docs/guides/JUNK_VALUES.md)) if any rule triggers:
- **Vacuity (`V1`–`V3`)**: `V1` existential threshold above a fixed upper cap (`∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ C → …`); `V2` contradictory constant bounds (`10^15 ≤ x → x ≤ 10^10`); `V3` `ContDiff ℝ ⊤ f` + `HasCompactSupport f` (analytic + compact support on `ℝ`/`ℂ` forces `f = 0`; smooth is `ContDiff ℝ ∞ f`).
- **Mathlib Junk Values (`J1`–`J5`, `J6`–`J13`)**: `J1` unguarded `∑'` (`0` if divergent); `J2` unguarded `∏'` (`1` if non-multipliable); `J3` `∫` without `Integrable` (`0`); `J4` `deriv`/`logDeriv` where non-differentiable (`0`); `J5` pole constants (`riemannZeta 1`, `Gamma 0`); `J6`–`J9` natural subtraction `(a - b : ℕ) = 0`, division by zero, or `Real.log` on `≤ 0`.
- **Premise Refutation (`P1`)**: Closing a theorem by refuting its own hypothesis—verify the contradiction is mathematical rather than a junk-value artifact.

---

## Step 2 — Query Verified Arsenal, Read Attempt Notes & Budget `.olean`

[`README.md`](../../README.md) and [`docs/tool_catalog.json`](../../docs/tool_catalog.json) are frozen against feature appends to prevent parallel PR merge conflicts. Generate the live 8-category catalog and attempt-notes view **on demand** with [`scripts/build_catalog_index.py`](../../scripts/build_catalog_index.py) (do not commit generated monolith copies into `docs/`):

```bash
# Render the live 8-category catalog + attempt notes index to stdout (or --json, or --out /tmp/catalog_index.md)
python3 scripts/build_catalog_index.py
python3 scripts/build_catalog_index.py --json
```

1. **Consult Attempt Notes & Barrier Ledgers Carefully**:
   - Inspect the **`Attempt & Route Notes Index`** emitted by `build_catalog_index.py` (indexing [`docs/attempts/`](../../docs/attempts/README.md) and [`docs/attempts/index.d/`](../../docs/attempts/index.d/README.md)) and query [`scripts/route_barriers.py`](../../scripts/route_barriers.py) (`python3 scripts/route_barriers.py --query "<topic>" --brief`).
   - Attempt entries reflect contributor notes (conditional reductions, constant/capacity calculations, candidate counterexamples, or open gaps)—not kernel-verified route bans. **Always read the cited attempt write-up and verify its exact hypotheses and constants before ruling out a route.**
2. **Search Verified Lean Kits & Literature Digests**:
   ```bash
   python3 scripts/tool_catalog.py --query "<keyword_or_symbol>"
   python3 scripts/lit_index.py --query "<topic>" --brief
   ```
   - Need pointwise GRH twisted prime sums `∑ χ(n)Λ(n)e(nη)` or major-arc integrals `∫_𝔐 S(α)² Φ(α)`? Load [`skills/twisted-prime-sums/SKILL.md`](../twisted-prime-sums/SKILL.md).
   - Need single-file inline extraction of a `Pure-Mathlib` kit? Run [`scripts/plan_fragments.py`](../../scripts/plan_fragments.py) and [`scripts/to_delivery_fragment.py`](../../scripts/to_delivery_fragment.py):
     ```bash
     python3 scripts/plan_fragments.py --module <KitName>
     python3 scripts/to_delivery_fragment.py --module <KitName> --out ./out/fragments
     ```
   - Orchestrating parallel subgoals in **`ProofMesh`** or **`LoomMode-Math`**? Build and search a lemma index via [`scripts/lemma_index.py`](../../scripts/lemma_index.py) (`python3 scripts/lemma_index.py build . --out /tmp/tk-lemmas.json.gz` then `search` / `related`) and inspect task premises with [`scripts/premise_probe.py`](../../scripts/premise_probe.py) (`--repo <goldbach-proofs> --tasks <tasks.json>`).
3. **Respect Fast-Track Import & `.olean` Budgets**:
   - Check each module's **Import Scope** (`Pure-Mathlib (import-prefix)` vs `GRH-Conditional (import-prefix)`) and **Weight Tier** (`Light (<250L)`, `Medium (250-800L)`, `Heavy (>800L)` across catalogued local dependencies) in `build_catalog_index.py` output.
   - **Never pull upstream GRH `Main` / `TwistedPrimeSumGRH` or an unneeded `Heavy (>800L)` closure into a 30s Fast-Track pure-Mathlib task!**
   - For packed numeric/certificate tables, check the 512 MiB `.olean` ceiling offline with [`scripts/olean_budget.py`](../../scripts/olean_budget.py):
     ```bash
     python3 scripts/olean_budget.py check --olean <compiled.olean>
     python3 scripts/olean_budget.py budget --lanes 4096 --residues 8 --widths 12,12,11,11
     ```

---

## Step 3 — Multi-File `#8181` Compilation & Guard Hygiene

Keep Lean 4.36.0 elaboration parallel and compliant with the upstream `goldbach-proofs` static guard:

1. **Unlock `Elab.async` (`<= 250` Lines per Proof Block)**:
   - Split any proof exceeding ~250 lines into `private lemma`s with explicit, fully-typed signatures (`:= by ...`). Lean 4 elaborates independent `private lemma`s concurrently under `Elab.async`, cutting latency and avoiding `maxHeartbeats` spikes.
2. **Prepare the actual desk target**
   - Install the [official CLI wheel](https://github.com/Goldbach-Proofs/goldbach-proofs-cli/releases/tag/v2.12.0), then run `goldbach-cli doctor` and `goldbach-cli skills show goldbach-cli`. Use real ID and DESK values in each command.
   - Read `goldbach-cli prepare ID --problem DESK` for the target and applicable limits. For a new standalone file add `--out proof.lean`. Never redirect the JSON response to a Lean file.
   - For directory or archive submissions, preserve the relative entry path from `gap.file`. Put helpers under its same-name directory and import them from the entry point. Preflight the complete package with `goldbach-cli submit PATH --gap ID --problem DESK --dry-run`. Keep `--kind refute` on every step of a refutation. Upload privately only with permission, then use the returned `status_cmd`.
3. **Pass Static Desk Guards & Axiom Audit Locally Before Submitting**:
   - Desk guard bans: strict LF (`\n`) only; **no** `"` anywhere; **no** `x%y` (write `x % y`); **no** line starting with `add_`; only `set_option maxHeartbeats N in`; **none** of `Lean`, `IO`, `System`, `Meta`, `Elab`, `partial`, `axiom`, `native`, `macro`, `syntax`, `notation`, `attribute`, `prefix`, or `import` after the header—even inside comments or docstrings!
   - Verify `#print axioms` shows only `[propext, Classical.choice, Quot.sound]` and run [`scripts/check_guards.py`](../../scripts/check_guards.py) with a matching CLI **source checkout** outside the proof repository. The wrapper loads `goldbach_cli/lean_guard.py` directly.
     ```bash
     python3 scripts/check_guards.py <Proof.lean> \
       --repo <path/to/goldbach-proofs> \
       --cli-repo <path/to/goldbach-proofs-cli> \
       --module Conjectures.Goldbach.<TargetMod> \
       --rel-path lean/Conjectures/Goldbach/<TargetMod>.lean
     ```

---

## Step 4 — Zero-Conflict Drop-In Contribution Back to Toolkit

Upstream general, task-independent `Pure-Mathlib` lemmas to `goldbach-grh-circle-toolkit` via **4 isolated drop-in shards** ([`docs/tooling/DROPIN_SHARDING.md`](../../docs/tooling/DROPIN_SHARDING.md)):

1. `lean/GoldbachCircleToolkit/<Name>Kit.lean` — Pure `Mathlib` (`Lean 4.36.0`), zero `sorry`/`axiom`/`native_decide`, strict LF, scoped sub-namespace for short helper names.
2. `lean/Examples/<Name>KitDemo.lean` — Standalone end-to-end `theorem <name>KitDemo` exercising the main exported theorem.
3. `docs/catalog.d/<Name>Kit.json` — Single JSON object (`"id": "<Name>Kit"`, `"kind": "lean"`, exact `"import"` and ordered `"imports"`):
   ```json
   {
     "id": "ExampleNewKit",
     "kind": "lean",
     "stage": "sieve-linnik",
     "summary": "Concise description of the reusable pure-Mathlib theorem family",
     "path": "lean/GoldbachCircleToolkit/ExampleNewKit.lean",
     "symbols": ["main_theorem_a", "main_theorem_b"],
     "references": ["docs/attribution.d/ExampleNewKit.md"],
     "import": "GoldbachCircleToolkit.ExampleNewKit",
     "imports": ["Mathlib"]
   }
   ```
4. `docs/attribution.d/<Name>Kit.md` — License (`Apache-2.0`), authorship/model harness declaration, and mathematical provenance.

*(For attempt notes or negative results, add `docs/attempts/YYYY-MM-DD-<slug>.md` + `docs/attempts/index.d/YYYY-MM-DD-<slug>.md` with zero unaccepted-task proof spoilers.)*

**Strict Zero-Conflict Rule**: **Never** edit frozen shared monoliths (`README.md`, `docs/tool_catalog.json`, `ATTRIBUTION.md`, `lean/Examples.lean`, `docs/attempts/README.md`) or commit generated catalog monoliths. Before opening a PR, run all offline gates (each must exit `0`):

```bash
python3 .github/scripts/main_guard.py
python3 scripts/check_tool_catalog.py
python3 scripts/check_links.py
python3 -m unittest discover -s tests
```
