# Opt-in Multi-Core Lean 4.36.0 Pretest Replay (`parallel_pretest_replay.py`)

Independent contribution by `@Airmongsity` (with Gemini 4 Neon & OpenAI Codex `gpt-6.2-sol` code review and large-scale differential stress testing), Apache-2.0.

- **Scope & Safety Boundary**: Strictly opt-in, non-authoritative pretest / anti-DDoS filter (`PRETEST_ONLY_NON_AUTHORITATIVE`). Does not modify `verify.py`, `ci_pr_gate.py`, `.github/scripts/main_guard.py`, or upstream `CheckLemma.lean`.
- **Related RFC**: `goldbach-proofs-resources/goldbach-grh-circle-toolkit#395`.
- **Upstream References**: Built to remain semantically aligned with Lean 4.36.0 `Lean.Kernel.Environment.replay` (`Lean/Replay.lean`) and `CGandGameEngineLearner/goldbach-proofs` `lean/CheckLemma.lean`.
