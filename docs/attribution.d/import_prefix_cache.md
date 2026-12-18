# Lean import-prefix cache

The CLI compiles trusted legacy Lean 4.36.0 files in dependency order. It is useful when several source files share a large transitive import and opening the imported artifacts dominates elaboration time. One compiler process writes the batch and reports the number of cached prefix steps, import time, and total time for each module. The compiler release is pinned to 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. [CLI](../../scripts/import_prefix_cache.py) · [Lean driver](../../scripts/lean/ImportPrefixCache.lean)

## Running a batch

Put sources under a common root using their module names as paths. Supply every batch dependency before its consumers. From an already built project whose Lean dependencies are on its Lake search path, run the following command with the toolkit script and example paths adjusted for that project.

```sh
lake env python scripts/import_prefix_cache.py --source-root example-src --out build/example-oleans Example.Common Example.Left Example.Right
```

The output directory must be new. The CLI builds in a sibling temporary directory and publishes the completed directory only after the driver succeeds. Existing output is preserved. External dependencies come from the caller's `LEAN_PATH` and the compiler sysroot. Lean resolves a module's root package to one search-path directory. Include pre-existing dependencies with the same root package in the batch when they would be shadowed by the new output.

The driver supports the legacy header syntax and the standalone compiler's default options. It uses one Lean worker thread. Source-level options are elaborated normally. Inputs and imported artifacts must stay fixed during a run. Use a stock CLI or Lake build for files using the `module` header, package-specific setup, plugins, or alternate compiler options. Keep batches small enough for the available memory. A fresh invocation releases the previous process's mappings and cached import state.

## What is reused

Each cache key is the ordered array of Lean `Import` records, including the import flags. The value is the immutable state returned by Lean's `importModulesCore` for that exact prefix. A header change rebuilds its environment using `finalizeImport`, with environment extensions enabled and kernel trust level zero. Consecutive equal headers can reuse the post-import environment. Each file gets its own main module name, command state and scopes. The driver runs Lean's command processor, waits for diagnostics, and writes artifacts with Lean's module writer.

For a freshly built legacy module, the driver also caches the traversal obtained by using it as a later file's first ordinary import. It checks the serialized direct-import header and file resolution first. This covers chains whose common dependency lies below the first explicit import. The cache stores mapped imports and a single most-recent post-import environment. Peak process memory also includes proof elaboration, runtime allocations and extensions.

Lean elaborators, macros and initializers execute in the compiler process. Use this tool with trusted inputs whose elaboration does not depend on unrelated files' process-global side effects. The ordinary per-file compiler remains available for an independent comparison.

## Reproducing the synthetic checks

The test suite creates its own arithmetic modules under a temporary directory and requires no Mathlib download. It compares each cached olean byte for byte with an independent stock compilation, checks visibility across sibling branches and a transitive import, reuses private declaration names, and imports the results into a fresh stock compiler for an axiom audit. Negative controls exercise an ill-typed theorem, a forward import and an unsupported module header. [Standalone tests](../../tests/test_import_prefix_cache.py)

Set `IMPORT_PREFIX_TEST_LEAN` to the pinned Lean executable before running the tests. Without it, the offline Python input tests run and the compiler integration cases are reported as skipped.

```sh
IMPORT_PREFIX_TEST_LEAN="$(command -v lean)" python -m unittest discover -s tests -p test_import_prefix_cache.py -v
```

```powershell
$env:IMPORT_PREFIX_TEST_LEAN = (Get-Command lean).Source
python -m unittest discover -s tests -p test_import_prefix_cache.py -v
```

## Provenance

The diagnostic collection, iteration over command snapshots and final artifact writing are **adapted** from Lean's frontend and language processor at the pinned compiler revision. The ordered-prefix cache, serialized-header check, CLI and synthetic tests were developed for this tool. The upstream source notices are reproduced below. The repository includes the Apache License, Version 2.0. [Frontend](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/Frontend.lean) · [Language processor](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Language/Lean.lean) · [Import-state API](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean) · [License](../../LICENSE)

```text
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich

Copyright (c) 2023 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
```

Model assistance was OpenAI GPT-6 in the Codex CLI 0.178.0 harness. The contribution is compiler tooling. Formal results in the tests are synthetic arithmetic examples.
