# Lean dependencies in the PR gate

The [gate workflow](../../.github/workflows/pr-auto-gate.yml) stages the toolchain,
Lake configuration and manifest from the trusted base in a fresh runner directory.
When Lean changes, it runs `lake exe cache get` there before verification. Failure to
fetch the required dependencies stops the job. The same checks and Lean replay apply.

A [GitHub Actions cache created by a PR](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache)
is scoped to its merge ref. Archiving `~/.elan` and `.lake` after the gate adds work
that other PRs cannot reuse. The gate now relies on Mathlib's own cache. A rerun of
the same PR may need to download more data. Compare restore, hydration **and**
post-job save times together, including runs that previously hit the Actions cache.

Original workflow adjustment and [regression tests](../../tests/test_lean_dependency_setup.py)
by Airmongsity with GPT-6 in Codex Desktop, Apache-2.0. Extends the existing
[CI PR gate](CI_PR_GATE.md) by YiMing-N8S.
