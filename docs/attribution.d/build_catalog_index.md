# Attribution Shard: `build_catalog_index`

- **Component Paths**: [`scripts/build_catalog_index.py`](../../scripts/build_catalog_index.py), [`tests/test_build_catalog_index.py`](../../tests/test_build_catalog_index.py), [`docs/catalog.d/build_catalog_index.json`](../catalog.d/build_catalog_index.json)
- **License**: `Apache-2.0`
- **Model / Harness**: `Model: Gemini 4 Carbon / harness: Antigravity`
- **Provenance & Scope**: Original deterministic Python 3.10+ stdlib CLI unifying `docs/tool_catalog.json`, `docs/catalog.d/*.json`, `docs/literature/index.d/*.json`, and `docs/attempts/` (`*.md` + `index.d/*.md`) on demand into 8 canonical battlespace categories with import-prefix scope, catalogued local closure weights, and an unverified attempt-notes summary table. Reuses `scripts/tool_catalog.py`, `scripts/check_tool_catalog.py`, and `scripts/distill_knowledge.py`.
- **Review Credits**: Thanks to `@JasperHuwww` for R2 review improvements on avoiding committed generated monoliths, preserving verbatim attempt statuses without naive keyword mislabelling, and reusing existing catalog/comment helpers ([PR #306](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/306)).
