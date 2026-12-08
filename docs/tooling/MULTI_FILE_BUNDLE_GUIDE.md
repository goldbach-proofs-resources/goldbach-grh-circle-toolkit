# Multi-File Folder Submission Validation (`#8181`) & Pre-Commit Memory Check Guide

Upstream `goldbach-proofs#8181` and `goldbach-web#26` allow private `prove` submissions to be uploaded as a multi-file folder (`2..64` `.lean` files, `<= 2 MiB` per file, `<= 8 MiB` total) and raise the outside community dependency closure limit from `16` to `32` (`#8147`). Single-file submissions, `cut` / `refute` / `assembly` tasks, and PR submissions remain single-file (`<= 2 MiB`).

This guide covers the two offline pre-submission checks in this repository:

1. [`scripts/bundle_packager.py`](../../scripts/bundle_packager.py) (`validate` subcommand) — offline validator verifying that a staged folder or `goldbach-proofs` checkout obeys the exact `#8181` entry/helper path layout, size caps, plain-import header rules, acyclic DAG reachability, and `<= 32` community closure cap before submission.
2. [`skills/lean-ci-memory-precommit/scripts/precheck.py`](../../skills/lean-ci-memory-precommit/scripts/precheck.py) (introduced in `#310`, extended here) — unified static pre-commit scanner for Lean 4 memory, stack-overflow, and elaboration hazards (`whnf` power/shift unfolding, `PLift` async barrier hygiene, global `maxHeartbeats`, giant literals, monolithic proof bodies, broad `Mathlib` + unbounded `simp`, and GRH closure imports).

> **Important — How Folder Submissions Are Packed & Uploaded (`goldbach-web#26`)**:
> `bundle_packager.py` is **strictly a local preflight validator**. It does **not** produce submission archives. Actual packing into a `GBDL\x02` gzip frame, canonical `files` manifest registration, and `v=2` upload ticket delivery are performed directly by the official **`goldbach-web` CLI** (`goldbach submit` on a clean task branch commit that adds `lean/Conjectures/<C>/<L>.lean` and its helpers under `lean/Conjectures/<C>/<L>/**/*.lean`).

Related single-file & `.olean` utilities: [`scripts/inline_imports.py`](../../scripts/inline_imports.py), [`scripts/prune_decls.py`](../../scripts/prune_decls.py), [`scripts/assemble_module.py`](../../scripts/assemble_module.py), [`scripts/desk_capacity.py`](../../scripts/desk_capacity.py), and [`scripts/olean_budget.py`](../../scripts/olean_budget.py).

---

## 1. `#8181` Folder Submission Rules & Local Validation (`bundle_packager.py validate`)

Upstream `prepare_proof.py`, `receive-webhook.py`, `.github/scripts/outside-guard.mjs`, and `goldbach-web` `tools/cli/lean_guard.py` enforce the following exact rules on folder submissions:

- **Entry & Same-Name Helper Directory (`bundle_path_valid`)**:
  - The entry file must be `lean/Conjectures/<C>/<L>.lean` (module `Conjectures.<C>.<L>`), where `<C>` and `<L>` match `[A-Z][A-Za-z0-9]*` (ASCII PascalCase alphanumeric, no underscores).
  - Every helper file must reside strictly inside the entry's **same-name directory**:
    `lean/Conjectures/<C>/<L>/<Sub>/.../<Helper>.lean`, with every directory and file stem matching `[A-Z][A-Za-z0-9]*`.
  - No files outside `lean/Conjectures/<C>/<L>.lean` and `lean/Conjectures/<C>/<L>/**` (and no non-`.lean` files) may be added.
- **File Count & Byte Caps**:
  - `2 <= file_count <= 64` `.lean` files for `v=2` folder submissions (`1` file uses the `v=1` single-file route);
  - `1 <= file_bytes <= 2 MiB` (`2,097,152` bytes) for **each** `.lean` file;
  - `total_bytes <= 8 MiB` (`8,388,608` bytes) across all files in the submission;
  - Regular files only (`100644`, zero symlinks), strict UTF-8, strict LF (`\n`), zero control or invisible/bidirectional Unicode characters.
- **Plain Top-of-File Imports & Entry Theorem**:
  - Every `.lean` file must start with plain `import <Module>` lines (one module per line; blank lines allowed). Once the first non-import line appears — including a comment — the word `import` may **not** appear anywhere later in the file (even inside comments).
  - The entry file `lean/Conjectures/<C>/<L>.lean` must keep the frozen target `theorem` declaration.
- **Intra-Bundle DAG & `<= 32` Outside Closure**:
  - No intra-bundle `import` cycles, and every helper module must be transitively imported by the entry module (`Conjectures.<C>.<L>`).
  - Every `Conjectures.<C>.<L>.*` import referenced by any file in the submission must be included in the helper directory.
  - The deduplicated external `Conjectures.*` community closure (`^Conjectures(\.[A-Z][A-Za-z0-9]*){2,}$`) is capped at **`MAX_OUTSIDE = 32`**.

### Validation Commands

```bash
# 1. Validate an in-place task branch inside a local goldbach-proofs checkout
#    (computes full transitive Conjectures.* closure across <goldbach-proofs>/lean)
python scripts/bundle_packager.py validate /path/to/goldbach-proofs \
  --checkout \
  --entry lean/Conjectures/Goldbach/MyTask.lean \
  --require-folder

# 2. Validate a standalone staging directory containing lean/Conjectures/<C>/<L>.lean + helpers
python scripts/bundle_packager.py validate path/to/staged_root --json
```

`validate` prints the topological build waves (`Wave 0`, `Wave 1`, ...), critical-path depth, outside community closure count, and the canonical `source_sha256` digest matching `goldbach-web`'s `v=2` ticket registration, then exits `0` (`valid: true`) or `1` (`valid: false`).

### Submitting via `goldbach-web`

Once `bundle_packager.py validate` and local `lake build` succeed on your task checkout:

1. Commit `lean/Conjectures/<C>/<L>.lean` and `lean/Conjectures/<C>/<L>/**/*.lean` cleanly on the task branch (`git status` must be clean).
2. Run the official `goldbach` CLI `submit` command (`goldbach-web#26`), which registers the sorted `files` manifest, obtains a `v=2` upload ticket, packs the `GBDL\x02` stream, and uploads it to the judge.

---

## 2. Unified Static Memory & Elaboration Precheck (`precheck.py`)

Before compiling large certificates or multi-file bundles, run [`skills/lean-ci-memory-precommit/scripts/precheck.py`](../../skills/lean-ci-memory-precommit/scripts/precheck.py) (see full workflow and Windows Job Object memory-wall compilation gate in [`skills/lean-ci-memory-precommit/SKILL.md`](../../skills/lean-ci-memory-precommit/SKILL.md)):

```bash
# Scan a single Lean file or an entire #8181 helper directory (no Lean process started)
python -B skills/lean-ci-memory-precommit/scripts/precheck.py \
  /path/to/goldbach-proofs/lean/Conjectures/Goldbach/MyTask.lean \
  /path/to/goldbach-proofs/lean/Conjectures/Goldbach/MyTask

# Escalate GRH closure imports to ERROR when targeting pure-Mathlib unconditional tasks
python -B skills/lean-ci-memory-precommit/scripts/precheck.py path/to/Proof.lean --fast-track --json
```

### Key Checks Summary

| Tag | Severity | Pitfall & Remedy |
| :--- | :--- | :--- |
| `exp-threshold` | `ERROR` | Raising `set_option exponentiation.threshold` materializes huge powers in `MetaM` `m_whnf_cache`. Keep the default (`256`). |
| `shl-literal` / `pow-literal` | `ERROR` / `WARN` | Closed `1 <<< N` (`N > 1024`, or `>= 2^20` inside `def`/`abbrev`) and closed `b ^ N` / towers above `256` outside `decide +kernel`. Parameterize shifts in `def`s and keep large powers symbolic in Meta tactics. |
| `no-barrier` / `heavy-plift` | `ERROR` / `WARN` | `>= 8` `decide +kernel` theorems with zero `PLift` sync barriers can burst-OOM across async kernel threads, while running `decide +kernel` / `reduce` directly *inside* a `def : PLift ...` risks overflowing the 8 MiB Linux main-thread stack. Keep heavy `decide +kernel` inside `theorem` workers and add periodic shallow `PLift` barriers (`⟨⟨h₁, ..., hₖ⟩⟩`). |
| `elab-async` | `ERROR` | `set_option Elab.async false` forces all elaboration onto the 8 MiB main stack. |
| `reduce-rfl` | `ERROR` | Mathlib `reduce; rfl` double-traverses reduced terms; prefer `decide +kernel` or `conv => rhs; reduce; try exact rfl`. |
| `heartbeats` / `heartbeats-high` / `recdepth` | `ERROR` / `WARN` | Bare file-level `set_option maxHeartbeats` is an `ERROR` (always scope with `in` per declaration); `maxHeartbeats >= 800000` (or `0`) and `maxRecDepth >= 10000` warn of masked runaway `whnf`. |
| `hex-total` / `hex-single` / `dec-single` | `ERROR` / `WARN` | Giant `0x...` hex blobs or `>= 4,300`-digit decimal numerals bloat RSS and `.olean` artifacts; prefer compact bit-packed or in-kernel constructions. |
| `monolithic-proof` | `WARN` | Single `theorem`/`lemma` proof body exceeding `--max-thm-lines` (default `250`); split intermediate `have` blocks into top-level `private lemma` declarations so `Elab.async` elaborates them concurrently. |
| `broad-mathlib-simp` | `WARN` | Bare `import Mathlib` paired with `>= 10` unbounded `simp`/`simpa`/`dsimp`/`aesop` calls; prefer `simp only [...]` and targeted `Mathlib.*` imports. |
| `grh-import` | `WARN` (`ERROR` with `--fast-track`) | Direct imports of `Main`, `New.*`, `Conjectures.Goldbach.Main`, or `TwistedPrimeSumGRH.*` pull the full GRH dependency closure rather than pure `Mathlib`. |
