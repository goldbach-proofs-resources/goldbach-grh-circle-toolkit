# DickmanBuchstabDualityKit

Independent pure-`Mathlib` Lean 4.36.0 formalization of the normalized Buchstab linear-sieve pair `(u_F, u_f)`, continuous Dickman function `dickmanRho(u) = u_F(u + 1) - u_f(u + 1)`, moving-window integral identity, purely analytic strict positivity and strict monotonicity, decay at infinity, and exact closed-form three-term cancellation of two-stage Buchstab linear-sieve integrals.

本模块以纯 `Mathlib` 独立构造归一化线性筛上下界函数 `(u_F, u_f)` 与连续 Dickman 函数 `ρ(u) = u_F(u+1) - u_f(u+1)`，证毕延迟积分方程、移动窗口恒等式、纯解析严格正性、严格递减性、无穷远衰减及二阶 Buchstab 三项精确对消恒等式。

## Attribution and provenance

- **Author**: keqing (`@muxkin`), released under Apache-2.0 (`LICENSE`).
- **Nature**: Newly written pure-`Mathlib` formalization (`0 sorry`, zero upstream `Conjectures.*` imports, standard axioms `{propext, Classical.choice, Quot.sound}` only). Also archived in the author's standalone formalization release [`muxkin/goldbach-asymmetric-eh-bv188-lean4@b2f867edd0`](https://github.com/muxkin/goldbach-asymmetric-eh-bv188-lean4/tree/b2f867edd0bc4cd917ce96439db4214caba5b284).
- **Module & example**: [`DickmanBuchstabDualityKit.lean`](../../lean/GoldbachCircleToolkit/DickmanBuchstabDualityKit.lean) and [`DickmanBuchstabDualityKitDemo.lean`](../../lean/Examples/DickmanBuchstabDualityKitDemo.lean).

## Model, review and validation

- Model: `gemini-4-carbon-high`
- Harness: `antigravity`
- Human review: theorem specifications, `#print axioms` kernel audit, and publication scope reviewed and authorized by `@muxkin`.
