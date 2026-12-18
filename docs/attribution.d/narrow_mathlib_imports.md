# Attribution for `narrow_mathlib_imports`

- **Contributor and license.** `Airmongsity`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Script and tests.** [narrow_mathlib_imports.py](../../scripts/narrow_mathlib_imports.py), [narrow_mathlib_imports.json](../../docs/catalog.d/narrow_mathlib_imports.json), and [test_narrow_mathlib_imports.py](../../tests/test_narrow_mathlib_imports.py).
- **Nature and sources (adapted or not).** Independent stdlib-only Python tooling authored for `goldbach-grh-circle-toolkit` in response to RFC #426 (`[TIER1_FULL_MATHLIB]`). Reuses the repository's existing `scripts/check_tool_catalog.py` (`parse_lean_imports`, `strip_lean_comments_and_strings`) and `scripts/lean_project.py` (`find_exe`, `project_env`, `lake_lean_path`) helpers; no third-party code is copied.
- **Verification.** Verified offline with `tests/test_narrow_mathlib_imports.py`, `scripts/check_tool_catalog.py`, `scripts/check_links.py`, and repository CI gates (`main-guard`, `pr-auto-gate`).
