# Attribution for `CrossModCRTSupportLockKit`

- **Contributor and license.** `zhaojianqing93`, Apache-2.0.
- **Module and example.** [CrossModCRTSupportLockKit.lean](../../lean/GoldbachCircleToolkit/CrossModCRTSupportLockKit.lean) and [CrossModCRTSupportLockKitDemo.lean](../../lean/Examples/CrossModCRTSupportLockKitDemo.lean).
- **Sources.** Independent pure-Mathlib formalization of inductive `Fin k` pairwise-coprime Chinese Remainder ring isomorphism (`multiCRT`) and interval CRT residue-intersection counting bounds (`crt_coprime_pair_card_le`, `crt_multiMod_filter_Ico_le`). Contains no task-specific spoilers or external axioms.
- **Verification.** Verified against pinned Lean 4.36.0 + Mathlib with `.olean` build, per-declaration axiom audit (standard axioms `[propext, Classical.choice, Quot.sound]` only), `to_delivery_fragment.py` clean export, and repository offline gates (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `ci_pr_gate.py`, `unittest`).
