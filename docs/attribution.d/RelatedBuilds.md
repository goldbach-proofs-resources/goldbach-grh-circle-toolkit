# Building dependencies for related results

The bounded scheduler in [ci_pr_gate.py](../../scripts/ci_pr_gate.py) and its
[offline regression tests](../../tests/test_related_builds.py) are original work
by Airmongsity with GPT-6 in Codex Desktop, under Apache-2.0. This extends the
[existing PR gate](CI_PR_GATE.md) and uses the existing confirmation generator
and parser in [lemma_index.py](../../scripts/lemma_index.py).

See the [related-results check](../tooling/RELATED_DUPLICATE_CHECK.md) for the
resource limits and how to select a single worker. The offline tests use mock
Lean processes to check ordering, bounded concurrency, shared dependencies,
error isolation and the confirmation output.
