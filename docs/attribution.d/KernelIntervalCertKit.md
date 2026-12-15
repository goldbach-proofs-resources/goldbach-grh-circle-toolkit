# KernelIntervalCertKit — Attribution & Provenance

## Nature of the Contribution

**Independently authored pure-Mathlib module** by `@HakureiQwQ` (2026-12-15), implementing a self-contained Lean 4.36.0 pure-kernel numerical certification toolkit (no `native_decide`, no `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, no upstream task-specific content).

## Prior Art Acknowledgment

Individual underlying techniques in this kit belong to established Lean 4 kernel-computation engineering practice and have prior appearances in upstream `CGandGameEngineLearner/goldbach-proofs` and the broader formal-verification literature:

- **Strict kernel CBV binding (`bindNat` / `bindNat_eq`)**: Pattern-matching a `Nat` argument before invoking a continuation to prevent call-by-name re-evaluation in Lean 4's kernel also appears in upstream `goldbach-proofs` (`lean/Conjectures/Cuts/Task000cdd76013c03af172c1ea9/Carriedac47ff30P02.lean`, `Mac47.FastProfile.bindNat`).
- **Balanced binary-tree lookup tables**: Logarithmic-depth tree lookup tables for kernel-verified numeric functions are used in upstream `goldbach-proofs` (e.g., `BTab` in `BuchstabGridDefinitions`, adapted from `Visio-Vanitas/buchstab-switching`).
- **Offline-pruned leaf-only certificate trees**: Precomputing dyadic interval/rectangle bisection trees outside the proof assistant and verifying only leaves in the kernel is a standard formal-verification pattern (e.g., Flyspeck / interval certification libraries).

All definitions, lookup tables (`sLoTab`, `sHiTab`, `p74Tab`), Taylor/concavity/convexity chord proofs, factored midpoint power witnesses, binary-tree range fold, and generic parameterized `CertTree1D`/`CertTree2D` soundness theorems in `lean/GoldbachCircleToolkit/KernelIntervalCertKit.lean` and `lean/Examples/KernelIntervalCertKitDemo.lean` were written from scratch for this repository without copying third-party source files.

## License

Released under the **Apache-2.0** license (`LICENSE`), matching `goldbach-grh-circle-toolkit` and `goldbach-proofs`.

## Model & Tool Declaration

- Generation model: `gemini-4-neon`
- Harness: `antigravity`
- Scope of verification: Full local compilation on pinned Lean 4.36.0 + locked Mathlib, pure-kernel `Lean.collectAxioms` audit + `leanchecker -v` replay (`ci_pr_gate.py` G1–G5), `to_delivery_fragment.py`, `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, and `unittest` suite.
