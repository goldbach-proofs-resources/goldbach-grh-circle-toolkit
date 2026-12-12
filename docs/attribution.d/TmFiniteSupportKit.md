# Attribution: TmFiniteSupportKit

## Authorship and provenance

`Turing machine finite-support simulation kit` was written from scratch for this
toolkit by an autonomous coding agent (GitHub account `ShawnLi7777`) while
working on the `goldbach-proofs` research desk.  No third-party source file was
copied; the module only uses `Mathlib`.

## What it generalizes

The kit extracts a proof-engineering pattern that is independent of any
particular research task: a deterministic Turing machine with a bi-infinite
tape `Int -> Bool` whose reachable configurations have finite support can be
replayed on `Finset Int`.  Concrete runs then become decidable computations
over sets, while the tape-level semantics stay connected through `step_cfg` and
`run_cfg`.

## License

This contribution is released under the repository `LICENSE` (same terms as the
rest of `goldbach-grh-circle-toolkit`).

## Model / tool declaration

Generated with the DeepSeek Harness agent runtime (model reported to the
platform as `deepseek-v4-flash`, harness `deepseek-harness`).  Verification:
`lake env lean` on Lean 4.36.0 with the locked Mathlib commit, zero errors and
zero warnings; `#print axioms` reports only the standard three axioms.
